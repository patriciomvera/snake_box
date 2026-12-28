import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xe619c31843) (leaf 0x13666527e))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xcbd9031e)) (leaf 0x1b62ec4d81b))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x19222424809)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1025fd260)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xe65c5388)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x17e2ec5b8b3)) (leaf 0x19224444809)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x11862926c)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d239c718c7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x14167b284))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12589a)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xde19c27847)) (.fork (leaf 0x1021e43a859) (leaf 0x15687c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x10d613424)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x2023e47a8b9)) (.fork (leaf 0xde19c2782f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf4de2258)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xbcd722e2)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13b846)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 7 7 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 23 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 15 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 29 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 26 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 19 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x123816)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x7e0dc17827)) (.fork (leaf 0xea1942a835) (leaf 0x1528f4))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1328b4)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1da1b43584d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x109147) (leaf 0xed5d3254)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11a804)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x139842)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c64869)) (.fork (leaf 0x1d21e434865) (leaf 0x146685508))) (.fork (.fork (leaf 0x10a13f) (leaf 0xe05b9370)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3345688d)) (.fork (leaf 0x1021fc3d877) (leaf 0x63e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x13583a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x73066)) (.fork (leaf 0x1e61dc39853) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xfbdf03de)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xc4581300)) (leaf 0x10d197)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x12f65727a)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(prev h 13 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(finish h)⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 10 1 0 (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xea1a432825) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x122814)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x13e25c0f817)) (.fork (leaf 0xea1cc32835) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x131832)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xe21b43582d) (leaf 0x14785e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xe95cb252)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3cc6b8d3)) (leaf 0x19623c45883)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x11c63126e)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xe21a433829) (leaf 0x143856))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xdd5b324a)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xd219c32863)) (.fork (leaf 0xfe1ec3986b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x110619268)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf8dea25a)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xc0d7a2f2)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13c8c8)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 16 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 69 [71, 65, 101] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 12 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 27 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 20 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(prev h 4 6 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ce19c31827) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x124818)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x720dc1a833)) (.fork (leaf 0xee1cc33837) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x10ae0e264)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xe21bc3384f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd212422809) (leaf 0xf0dda256)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xb7d68236)) (leaf 0x16228448889)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13a8c4)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023c4778e9)) (.fork (leaf 0xf61b43584b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc611421803) (leaf 0xe3dc024e)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x17e2dc578a7)) (leaf 0x20220430841)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11562326a)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e61cc31833) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xff5f725e)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xc7d8830e)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13365f4bc)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 25 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 18 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 2 2 (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 64 [48, 32, 128] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 28 7 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 22 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 6 6 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b634c4d85b)) (.fork (leaf 0xd219431845) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xcdd94242)) (leaf 0x340380600a113c2704c020))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0xfa1d439865) (leaf 0x150870))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1035ff260)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e634c59873)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe7dc8250)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235c6a8d3)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11a62d26e)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce38c638a7)) (.fork (leaf 0xd219c32849) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xdc5b124a)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15787e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x10e615428)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1021c436869) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12d8aa)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x11d88a)) (leaf 0x3282d04e09812a24842014)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12964b276)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 8 4 (by decide))⟩,(low h 80 [79, 78, 76, 96, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 23 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 26 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 74 [73, 76, 78, 66, 90, 10] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 34 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c237c6b89f)) (.fork (leaf 0xee1a433847) (leaf 0x141852))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xd55a3246)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xda1ac1682b)) (.fork (leaf 0xf21dc39837) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x109e0c264)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23dc798d7)) (.fork (leaf 0xda1942682d) (leaf 0x149862))) (.fork (.fork (leaf 0xb212423809) (leaf 0xeedd63aa)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb5d64234)) (leaf 0x11318f)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12263d272)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e23bc738af)) (.fork (leaf 0x107169) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xe2dbe24e)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee35c5b897)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0xea15422815) (leaf 0x11462126a)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x610a212422843084)) (.fork (leaf 0xf61cc29833) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x12f82e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc658523e)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13165b27a)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 10 5 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 1 5 (by decide))⟩,(bitC h 6 1 3 (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 14 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 28 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 6 3 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xd1d9c244)) (leaf 0x3483905a0a814a28842024))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x7a0d416825)) (.fork (leaf 0xf21d432835) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x105e04406)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1da1b435865) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xeb5cf252)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xb1d5c2b6)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x11e635270)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xe21a432829) (leaf 0x145683504))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xdf5b724c)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023c440871)) (.fork (leaf 0x10317b) (leaf 0x2b9))) (.fork (.fork (leaf 0xea15429815) (leaf 0x11161b268)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x5602c)) (.fork (leaf 0x1e61d439853) (leaf 0x14c868))) (.fork (.fork (leaf 0xba14426845) (leaf 0xfadee25c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xc2d7e23c)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x12d653278)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 9 5 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 24 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 0 4 (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 27 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 21 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 5 3 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 35 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xd8daa248)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x20230440841)) (.fork (leaf 0x1021e43b875) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc214426811) (leaf 0x10c611266)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1de1bc35867) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12c828)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb9d6c236)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x125e44274)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xf61bc3582b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x128820)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x17e2ec578ab)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x116e2626c)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x18620c21803)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1005f93f0)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xc9d8c240)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xe619431823) (leaf 0x1346614c0)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 11 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 26 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 2 6 (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 33 5 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 29 3 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 22 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 7 3 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 37 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be36c6585b)) (.fork (leaf 0xe61ac31843) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x121892)) (leaf 0x1be27c4b81f))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xba1340e80d)) (.fork (leaf 0xf21d439855) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x102dfe260)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e638c69873)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x14685c))) (.fork (.fork (leaf 0xca15422843) (leaf 0xe75c7250)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee39c6b8c7)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13783e)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de39c71867)) (.fork (leaf 0xe21a433865) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xdbdb024a)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xda1ac2684b)) (.fork (leaf 0x1021e434839) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe615429813) (leaf 0x10de14426)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x110a1f)) (.fork (leaf 0x1021c437869) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xf5de4258)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xbdd742e6)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x128649276)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 23 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 26 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 19 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 34 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xde1a433827) (leaf 0x13be70280))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xd45a1246)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xee19c1b827)) (.fork (leaf 0x1ea1d432835) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc214427849) (leaf 0x10960b264)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3545a875)) (.fork (leaf 0xe21b43282d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xee5d5254)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb4d62234)) (leaf 0x31c3384f09011e2284300e)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x12163b272)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d21a432829) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x12789e)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3545a895)) (leaf 0x1021fc3d83f)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x113e2026a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x79072)) (.fork (leaf 0xf61cc31853) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xfcdf225c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x11f80e)) (leaf 0x114197)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13065927a)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 10 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 1 3 (by decide))⟩,(low h 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 63 [64, 61, 31] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 28 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 21 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 6 0 (by decide))⟩,(bitC h 10 1 3 (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xda19422825) (leaf 0x1408d0))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd0d9a244)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x13e26c0f81b)) (.fork (leaf 0xea1cc2a835) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x105603262)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xda1ac3284d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xea5cd252)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xb0d5a2b2)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1388c0)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21a433829) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12689c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xea1cc32863)) (.fork (leaf 0xf61cc3585b) (leaf 0x2b5))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x110e1a268)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x7)) (.fork (leaf 0xf61d439853) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12e82c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x11e80c)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x10aa13) (leaf 0x12c651278)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 24 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(prev h 0 2 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 27 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 35 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x116a2b)) (.fork (leaf 0x1ce19c23827) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd7da8248)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xee1cc1b833)) (.fork (leaf 0xfe1dc33837) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc214426849) (leaf 0x133836)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xde1ac3384f) (leaf 0x14a864))) (.fork (.fork (leaf 0xd214424809) (leaf 0xf1ddc256)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xb8d6a236)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x125643274)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xf61bc35863) (leaf 0x14585a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xe45c124e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1622bc568ab)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13683c)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x12620c09803)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xffdf825e)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x120810)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x133e604be)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 18 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 2 4 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 33 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 22 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xca18c22825) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xced96242)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xba1540e815)) (.fork (leaf 0xfa1d439835) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x103e00260)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xe21b435865) (leaf 0x15069928c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x129822)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc6a8d3)) (leaf 0x19623445883)) (.fork (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x11b62f26e)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1d21a433865) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xdcdb224a)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xf61cc2d853)) (.fork (leaf 0xfa1ec3985b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x109153) (leaf 0x1348b8)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1021c434851) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf7de825a)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xbfd782ee)) (leaf 0x115195)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12a64d276)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 8 6 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 23 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 69 [70, 65, 101] (by decide))⟩,⟨⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 12 6 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(pinD h 27 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 20 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 4 4 (by decide))⟩,(bitC h 9 1 4 (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 34 7 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ce1a433827) (leaf 0x13d673282))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xd5da4346)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1622b41882d)) (.fork (leaf 0xfe1dc39867) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10a60d264)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xe21bc35867) (leaf 0x159eac292))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12b8a6)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb6d66234)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12363f272)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de39c5786f)) (.fork (leaf 0xde1b43582b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xe35bf24e)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be36c4f89b)) (leaf 0x2022043c841)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x114e2226a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x640a813024043084)) (.fork (leaf 0x1e61ec39833) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xfedf625e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xc758723e)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xce19431823) (leaf 0x132e5e27c)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 10 6 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 25 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 1 7 (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 14 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 64 [60, 32, 128] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 28 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 22 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 6 5 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x390360680ca18822024) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xd259d338)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x15a29416825)) (.fork (leaf 0xfa1d432835) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x106e06262)) (leaf 0x10e1bd)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfa1b43582d) (leaf 0x148860))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x12a8a4)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb2d5e2ba)) (leaf 0x19a2b44888d)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x11f637270)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e23a473869)) (.fork (leaf 0xf21a432849) (leaf 0x145e84506))) (.fork (.fork (leaf 0x10413f) (leaf 0xdfdb824c)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023f44087d)) (.fork (leaf 0x1021f43d83d) (leaf 0x2bd))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x111e1c268)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x6a054)) (.fork (leaf 0x1e61ec3b873) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xfb5ef3dc)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xc357f2fc)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x13d84a)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 9 6 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 24 6 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 0 6 (by decide))⟩,(up h 70 [72, 86, 102] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(inc h 13 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 27 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 21 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 5 4 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e639c718a3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1428d4))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xd9dac248)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xda19426845)) (.fork (leaf 0x1021e43b859) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xb615429843) (leaf 0x10ce12422)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee35c5b877)) (.fork (leaf 0xde1ac2782f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf3de0258)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0xbbd702de)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x126e46274)) (leaf 0x1ea3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3cc69873)) (.fork (leaf 0xf61ac2582b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xe5dc4250)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x17a2ec5a8b3)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11762744c)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1322240c809)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1308b0)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xcad8e240)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x134e624c2)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 26 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 19 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(prev h 3 3 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 33 7 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 29 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 7 5 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 37 7 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be36c6589b)) (.fork (leaf 0xe619c31823) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x121812)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x7a0b40e80d)) (.fork (leaf 0xf21d439865) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1025fd3f8)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x14d693524))) (.fork (.fork (leaf 0xca13422843) (leaf 0xe6dc6250)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ba354668c5)) (leaf 0x15226444809)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x118e2a26c)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de39c718c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xdb5af24a)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xa213c2684b)) (.fork (leaf 0x1021e434859) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe615429843) (leaf 0x10de14266)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x10ea1b)) (.fork (leaf 0x108a0f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf55e3258)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xbd5732e4)) (leaf 0x1aa25449815)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x13b8c6)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 23 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 26 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(conC h 6 (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 19 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 3 6 (by decide))⟩,(up h 74 [73, 106, 10] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x123896)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xde19c17827)) (.fork (leaf 0x1ea1d432855) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x108e0a264)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xe21b43284d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x10c147) (leaf 0xeddd4254)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb4561234)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1398c2)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239c54869)) (.fork (leaf 0x1d21a432849) (leaf 0x144858))) (.fork (.fork (leaf 0x10ca17) (leaf 0xe0dba24c)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x17e2bc4f88f)) (leaf 0x1021fc3d85f)) (.fork (.fork (leaf 0xea1742a845) (leaf 0x11361f26a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x7506a)) (.fork (leaf 0x1e61dc39833) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xfc5f13e0)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xc4d82302)) (leaf 0x110197)) (.fork (.fork (leaf 0x10218428821) (leaf 0x12fe5827a)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 1 2 (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 13 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 63 [64, 61, 47] (by decide))⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 28 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 10 1 1 (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xd219422825) (leaf 0x140850))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x122894)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ea1d439865) (leaf 0x151872))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1318b2)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfa1b435865) (leaf 0x1478de))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xe9dcc252)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3cc738e3)) (leaf 0x1962ac45883)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x138840)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21a433849) (leaf 0x144e82286))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xdd5b3364)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xda1ac32863)) (.fork (leaf 0xfe1ec3585b) (leaf 0x2b3))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x110619430)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x85)) (.fork (leaf 0xee1d439853) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xf95eb25a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xc157b2f4)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x12be50278)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 69 [65, 85, 101] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 12 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 27 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 20 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(prev h 4 7 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 35 3 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ce1dc33847) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x124898)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x10ae0e41a)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfe1bc35867) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf15db256)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xb8569236)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x124e42274)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2023c4768b1)) (.fork (leaf 0xf61b43582b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xe3dc037e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1de39c578a7)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x115623444)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x11620c05803)) (.fork (leaf 0x1e61cc29833) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xff5f73ec)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xc8589310)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xd619431823) (leaf 0x133e6027c)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 25 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 18 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 33 3 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 28 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 22 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(prev h 6 7 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b632c4d85b)) (.fork (leaf 0xea19431845) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xce595242)) (leaf 0x1101a1))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x7a0d40e815)) (.fork (leaf 0xfa1d439855) (leaf 0x1508f0))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1035ff3fc)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xca13424845) (leaf 0xe7dc838e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6a8d3)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x11ae2e26e)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce38c63867)) (.fork (leaf 0xd219c32829) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xdc5b1360)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xea1cc2a853)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x134838)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1021c436851) (leaf 0x160eba296))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf75e725a)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xbf57723a)) (leaf 0x10e195)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x129e4c276)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 15 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 23 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 20 3 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 4 3 (by decide))⟩,(bitC h 9 1 0 (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 34 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ce1a433847) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xd5da4246)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xde1ac1782b)) (.fork (leaf 0xf21dc33837) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xc214427811) (leaf 0x109e0c416)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xfa1b42682d) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12b826)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xb6565234)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x122e3e272)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fe3bc738af)) (.fork (leaf 0xf61bc3686b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe2dbe37a)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x17e2ec4f89b)) (leaf 0x2022043c861)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x114621440)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x2402803004003004)) (.fork (leaf 0x1e61ec39853) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xfe5f525e)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xc6d8623e)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13e8cc)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 10 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 25 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 1 6 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 14 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 64 [60, 48, 128] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 28 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 22 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 6 4 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xd1d9c336)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xda19416825)) (.fork (leaf 0xf21d42a835) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x106605262)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfa1b43584d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x12a824)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0xb255d2b8)) (leaf 0x19a2344580d)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x11ee36270)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1d21c434865) (leaf 0x145e84286))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xdf5b736c)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023e440879)) (.fork (leaf 0x104a07) (leaf 0x2bb))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x11161b434)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x5b036)) (.fork (leaf 0xf61dc39853) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xda14426845) (leaf 0xfb5ef25c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xc357f23c)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12de54278)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 9 5 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 24 5 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(prev h 0 5 (by decide))⟩,(up h 70 [69, 102, 6] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(prev h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(conC h 1 (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 27 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 21 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(inc h 5 4 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 35 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e639c718c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x142854))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xd95ab248)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xba15426845)) (.fork (leaf 0x1021e43b869) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe214426811) (leaf 0x10ce12266)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee39c6b877)) (.fork (leaf 0xfe1bc3584f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12c8a8)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xba56d236)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x126645274)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3cc71873)) (.fork (leaf 0xf61ac3182b) (leaf 0x14c691520))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1288a0)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1722dc5a8b3)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11762726c)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x12222408809)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x130830)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xca58d240)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x134e6227c)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 26 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 2 7 (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 33 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 29 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 7 4 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 37 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be36c4d85b)) (.fork (leaf 0xe61ac31823) (leaf 0x13766727e))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xcd593242)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0xf21d439835) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x102dfe3fa)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e638c59873)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1468dc))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xe75c738c)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba36c668cb)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1378be)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee39c71867)) (.fork (leaf 0xf21a433865) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xdbdb035e)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xde1ac2784b)) (.fork (leaf 0x1021e42c839) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x10e615266)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1021c437851) (leaf 0x14b866))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12d82a)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x11d80a)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x128e4a276)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 8 3 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 23 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 26 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 34 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ce1bc34867) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xd4da2246)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x620bc1682b)) (.fork (leaf 0xf21dc39867) (leaf 0x153876))) (.fork (.fork (leaf 0xe214427849) (leaf 0x10960b414)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23dc798e7)) (.fork (leaf 0xfa1b43282d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee5d53a8)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb5563234)) (leaf 0x10d18f)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x121e3c272)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x148689288))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xe25bd24e)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be35c4f897)) (leaf 0x1021fc3783f)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x113e2043e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x2102202402803004)) (.fork (leaf 0x1e61ec39863) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xda17426845) (leaf 0xfcdf23e2)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x11f88e)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x130e5a27a)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 10 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 25 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 1 4 (by decide))⟩,(bitC h 6 1 0 (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 14 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 63 [64, 55, 31] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 28 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 21 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xd159b244)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x14227c1081f)) (.fork (leaf 0xf21d432855) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x105e04262)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1f23d4798d5)) (.fork (leaf 0xda1ac3282d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xeadce252)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0xb155b2b4)) (leaf 0x19a2444688b)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x11de34270)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xe21a432849) (leaf 0x145683286))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xdedb624c)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xf61cc35863)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x2b7))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x110e1a432)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x87)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12e8ac)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x11e88c)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x12ce52278)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 24 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(prev h 0 3 (by decide))⟩,(up h 70 [69, 72, 102] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 13 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 27 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 35 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023846f8d9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xd85a9248)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee1dc33837) (leaf 0x15587a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1338b6)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xde1ac3382f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf25dd256)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb956b236)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x125643484)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee3d479873)) (.fork (leaf 0xf61bc3584b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xe45c1380)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x17a2ec568ab)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1368bc)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x14620c11803)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xffdf83ee)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x120890)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13466127c)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 11 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 18 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 2 5 (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 33 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 14 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 22 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 37 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xea1a432845) (leaf 0x13866927e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xcf597242)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x7e0dc0f817)) (.fork (leaf 0xea1cc32855) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x103e003fe)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xe21b43584d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1298a2)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6b8d3)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0x108159) (leaf 0x11be3026e)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xe21a433849) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xdcdb2362)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x20238440861)) (.fork (leaf 0xfa1ec3585b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xb215429845) (leaf 0x10fe18268)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1021c434831) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf85e925a)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xc05792f0)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x13c848)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 8 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 23 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(bitC h 43 0 3 (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 12 6 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 27 3 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 20 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x13de74282))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xd65a5348)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1622bc1882f)) (.fork (leaf 0xfe1dc39837) (leaf 0x154878))) (.fork (.fork (leaf 0xe214427811) (leaf 0x10a60d418)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xe21bc3584f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf05d9256)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x11b806)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13a844)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x114a27)) (.fork (leaf 0xda1ac3182b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xa611421803) (leaf 0xe35bf37c)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x17a2d4568a5)) (leaf 0x20220438841)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x114e22442)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e61cc31853) (leaf 0x168eca592))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xfedf63ea)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc758730c)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13365f27c)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 10 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 25 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 14 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 64 [56, 32, 128] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 28 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 22 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 6 5 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xd2d9e33a)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xea1941a825)) (.fork (leaf 0xfa1d42a835) (leaf 0x152874))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x107607262)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xda1ac2682d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xecdd2254)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb355f2bc)) (leaf 0x15e2444788b)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11fe38270)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23a473869)) (.fork (leaf 0xf21a432829) (leaf 0x146685286))) (.fork (.fork (leaf 0x10813f) (leaf 0xe05b924c)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023fc4087f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x2bf))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x111e1c436)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x72064)) (.fork (leaf 0x1e61dc39863) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xfbdf025c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xc3d802fe)) (leaf 0x32c2d84f09812e24843016)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x13d8ca)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 9 7 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 24 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 0 7 (by decide))⟩,(up h 71 [72, 69, 87] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(inc h 13 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 27 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 21 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(prev h 5 5 (by decide))⟩,(low h 75 [76, 73, 79, 67, 91, 11] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de3a4738e3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x12581a)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xea1942a845)) (.fork (leaf 0x1021e43a869) (leaf 0x185703604))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10d613266)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1de1bc3584f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf45e1258)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0xbc5712e0)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x126e4648a)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xca12422843) (leaf 0xe65c5250)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3cc5a8b3)) (leaf 0x13224444809)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x117e2826c)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x15222414809)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x101dfc260)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xcb58f240)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13f8ce)) (leaf 0x1ba36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 26 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 19 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(prev h 3 4 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 33 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 29 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 23 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 7 6 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x98e6a0811b1a85058e6a480091a9505860ad8a4f02c609840988a2a82b70584131808902b5098e1308a28811328440448a1282d72b1c0b58ac70c8a2b220b5c8d9159205ac471412597862f04092829d11c1098651080931445097e08680e4842b085446d413b91c612d409d425d89f623920eec19b01ca01240ee425b8caa236212cc04f061909460e081c3019501fe17e802d11be108420c807f04a109560d4803b01a9094603280e481bb06a4072803b01b9093646f83f10831092e224844b01c9092620384050195090e3c1878501cd08fe16988e28477066c17b40c98fbe03243ea420d8436084a02fc20d0422017c11cc21d01c908d638a83bb010e034a0f6c1e9121607b2119c8e3090e251c24042318ed6038a117c7ab0ed6203a0fdc1fb11b908b63f987ef01cd08ae0fb888a84532c0458b4221969608845a642278a3207b2111c8e30905045668481151a15032605b80c8842f336466d886110c6039a105c25301f903de48780f6841330dc6264111993a044464f42039a56080a103c94b09f9081625e8310822f045c69a4203822e34ca0dfc63b0c5206fa100c4bd062507fe338867511e107f666c844d19b507ee68f85231a41045e69781171a6107e635786ad01c507de3d387a501c507d63ae88e083e3236432989750ca1078e20e893f083d032606480e683c31cac37f41dd862a250418841398272237a049c09311b5076e27c88e483af0afc15c80ca83a7237c20c842100ca112407241af858e06ba0e8c8d90b3a19cc32d41bf82161a8430a8610837b1f744c287da837320ec41e80e2836f22bc47241b1868e0d2406541af8586032a0d6c629107a18420d5c66d12e6199a0d4c101020603920d3c341067a032a0d2c3450686032a0cdc31b064203920cccd511ac104860908bac832f04845d5419582422ea20c8c121174d063e0908ba481c30384562418d81c22b0a0c3c0e1158106160708abe8307038455e410f821e2ada0c0c10f156905fe0878ab282fb043c558417b821e2aba08ec11d153105e608e8a9682ef047454a4175823a2a4a0b9c11d1521058e0a98a3a82c3054c51c415f82a628da0aec1531469056e0538a18827f04fc5044159827e281a0a4c14913f505560a489f8825327ac0aa812913b9055e0aa89d882a3234c3a7414f91ae177a09ec29111bd04ee15e8488825719bc30b8658824b2f043ae8bc282432e840008ba2823f061c32d402d85ea00b417e411d951a042c547410f95562ab431888db029e2382074ca9b123a2a72070cab9021e2aea054c0e114c9002e0058a7514ca03a4005813102a629d40548a2b147629340058a7714aa297a074ca3f122a2902054ca6514422444511400b82ae02a40a98a3d026228bc0a88a1f027e283c074811f02420494095811d0016357c6ae899e8017002c4d6411d823a26ea095c13b1389049609589d2824304944f1411f823e27ca074c13d140102a60a98131014e04fc0a48a5114a628fc5208a3b145628b45108a1b141227ec07481290242276c4ee89d7139602a44e440e993d603a44f2415794aa298a0aac155138e03bc4e441558242272a0a9ca31021a28ca098c0a702a22872053c15302aa04c4094812113da27bc4f389db13ba275c4e580a7139105560a489fc82a704fc505415182a2052409e89fe82a304fc506414993ea000c4fb413f940603c4502413d823e04c44f8411f824a047c4f04125825604944e8412b827604ac4e1413b827604f46ae8d5b133904f600589aa827704744dc4131823e04a44ef411f824a047c4e74125825604944e0412b825604c46ad8d59133504c600589a8825704744db4129823e04844e6411f824a047c4df4125824a04a46ac8d57133104a600589a6824b04744da4121823e26f409081251aaa354c4ca41258016268a090c11d1361047e08f81211aae35544cb41218016269208fc9b3023b23544d7400b91a22682004c00912be002a08dc00912ba002a08bc00912b6002a08ac00912b2002a088c009129e002a003c0091272002a002c0051202001a087c00511fe001a086c00511fa001a001c00511f6001a000c00111f2000a085c00111ee000a078c00111ea000a077c00111e6000a073c8d711a623b2072c8d511a223aa071c8d311ae23a2065c8d111aa239a064c767000d03163b2800681871d7c00340c18e8a000a05ec741000502ee39e8002817318dc00340b78bd6001a055c5ab000d02a62c58002814f162400140a5800615f400040a3800615ec00040a1800615dc000409f800615d4000409d800615cc000409b8a8a002204cc5430011025e2668008812b0f84004408d856e001203fc2b5000901de159800480e70ac40024071855a0012037c2a9000901b6153800480d709cc000406984d20022033c15f000901960ad800480c70564002406182aa001202fc1530009017608f800080b702ac00240598152001202bc0a70009012e0528004808f02840024045813e0012021c09d000900ce04c8004805f018c002402d80c20012015c05d000900a60178000804f00b4000402580560002011c029000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x237a1b6c03702de0b72176c08711b903061de88dc817b02f406082ec86d718f438687028277238c1f3813a86cf0af415b43318106035a197cc4118b10cb66208c52865730646174327824a300a192cbef180509ae5f78c0884cf09ac133432396a22d92136cb5116d5060e0c18b3a84d32c9459d418f964a2d020bdc17b162d05f656d8af282b32b6c5764125824a05640be818f176d04960928bf082b3098c0ac832f16f9098e12a832d16cd095612a832b16a509560c183271679060e0c18325164d060e0bd8323163105ee0b58183160505ae0b5817b15dd05ae0b9816b15b9056e0b2817102b623620ebc01b003202cc12a4031801e0034077804f03ae00c20aac8c50bc504a60948a6902aa09b45404173825205cc1318a6a83f709a40fd4115822a0cc21b2c26906610d8666b8ce686bb3354673435b99ae33921acccd519c90d5e6598cc486ab32cc6614353990206521a8cc6118e50d3e62f8c72869b317c638434b986e313a1a0cc0f18490cf66088c268677061c5fd412196e2048219ccb7302410cde5a38b5c866b2d245af418d963e2cc2005c00b161d06060058b0c825306040948a468303290c52d41639a72058a0bccd391a7904fe09f8af682af04fc57a400b827e002c57c414982ae2b7a09fc33502f206340c08149027e2a9a19ac15715c50cce0ab8ae082c734ec0b141179a5a045a0fdcd1d03f50cc668d81fa850f346414342739a2e0a1a08accf3022909a6678811484c333bc130426599da09820cbcceb032d06566478194832332340c84111991604441328c96822304446514187977a061a0c2cbbb030905fe5dc817e84cf2ed40be4125831e099c1348bb3024a2f12134c26917a5099e1338be082432e0c0904175970205d20aecb7f02b909ae5bd8158831f0cbc0c7826b16f209cc5c4426b84d62e5a197cb63065b2d3c195cb39064f2c8c192cb1506472bfc0c1caeb02f705ac56c417394fe05520b5c26d02d6060c0bd8a9f14fa05ca0b5c16b159509b653382639486295a044c9d7011106664ea808882c706640b182631a8d058e0b18d4e8333066413682631a8909b60b18d4c822b04546838cf519f9045608a8d1084c309846828cf519f5098608a8d0e832f065c6818cf519f1065e08a8d0c832b06541328c9a832b044465341918322099464c4191822232920c3c187032204945e6419184d22f6a0c3c26717d106160c28187024a2f2a0c3c26917b106161338be682ff05fc0c28125179106161348bd682ff099c5f2417d82fa05fc0928bc682ff09a45ea417d84ce2f8a090c12102fa09cc5c8417d84d62e7a0bac19702ea09cc5c7417584d62e720aec19502ba09cc5c6415d84d62e6a0acc19102b209cc5c5415984d62e620abc157030e0524551817e82af05ac567415582aa06140be8175154105560b58acc81130574130808902b205540ab826c86330fd446f420d99fe12fc680416191ba32141de8c86828f148446e405f80be236a091c10b02da051c09140f18e56058203ac0f1015e024403a414191b60504106412b825623620d6c10b035903de07b80fa83c7078c46f41bf907a06fa056c10d01590c3e27a88e4861713fc4724307886e2382003c0070e750c1632d88d886030dc446e42fb80021d1a178c85911c10bbe42988e085db213c47042eb90ae238208dc11b0abd053e049814e84f3000413c42e98832237a173c10b02450b961b788dc85c70dcc46e42e186f2237216fc0f100e90b76077803085b7108446f42d9882e237a16bc41d11bd0b5620f88de85a7110447042c5887e2382160c43d11c106260c488d8857f120447142b7890a238a15ac10b0c21083e10788da8423084446d42138426236a159c48911c50ac632b88d8855f196446c42ad8ca62362155c89111c9002600488ce8553222c47242a791262392152c88f11c90a8e44688e482ef13dc472415f801215a20a4c17702922a0c53d810914f105260af8a5514b2052451f80b5148108b6631822d18c90a8637e89790e01062e0c588d8853f0b2c16880ca853720344c38812852b2bec33b8afc85230fcc06542898166041c06a426d84da27a20fdc1fb1a490a1e0fd8d2282bf057c537408981122852130c261144909fe0f5891f03dd09ee6098323182909de30380f484eb0bd403882f684e72e1c3978b8484e32d6c59f8b3684df034c48980d082c317ec37d415b8e1a1bf20a9c2fd120a0be2098c1b10a01047646f889f11ba0a3c20c410f91be0a3c290841881b7036c48280d681d3237c147850f083103861c288dc81bf237c1f78418817f10ec47040a981de1652053cc1306663052005c0e904de0384087813f155204740b0815b0016029c0988153151229e45458a3f14aa02a451f8a79017e2842054ca19145a02a451f8a7901be2882054ca3b145228e45278a5f015229c20adc15b1492295452e416194aa058452f8a7300162a2a137c16b15a503a65738ae504de2b540748ad684df04fc5528181031a05e60b58ad0827f05e4137815f14e604fc0b08a6084df2a1c0af8a6d14ca2a1453d891714f1057e09f8a5514b905260948a44827f04a40ad8a4a8253057c1378271027e0524136812884e3022450b426f84c2289a136c9e500aa279a135cb93000e2e52134cbcf000a2f42133cbdd047e2f7a132cc93105e32420fdc8df03f5)) (q (ReplayFast.packedGroup 6 0x28fc05a8a4086532cac59f8328859f237c167444f8d361a7407141e9826a07a2226c69f0541111e0ae8b5516d1111646f83e901d1110e09682e880970c0402582e082bb0e7c0ae4125873e04920bac39f02e90ce61cf833882430e7c0904327873e0c9a220c8e50f3e0aa221fc8df026a112c16a41e78a42079a18cc31911c510f657d869115f90ca61108b54860b143408d40a7982630540538328845f08bc356840e855f0c144b082ae81cf1c2c38988f0800b001407343338d3e0cca030c8e1021212d403082d28877037c21cc06505b510a61a188dc843f0204214410982122382100c19b0401086610f821911dd083e0478042828b236c10d8145041d0c5e18b89090625090e6098243182910de260805306190aae1c9850f05550e7e5bb824716e904fe1cf813f086a2bc209fc13f161110d657d8afd125e2ba2219c93103c90bae25f84b505d510c614182f4885f05a401a4415877600fc1374033808e015c01980ac87bf1e7c416880c86af018c0724335866a2d0c59b4355816a1bf20cac19506ad05fe0ca835482bb05740bf415782ae2c221cfc13f16150d5e1ef8356830f0f7c6604185830a0e7c0c38bfc880306145fc4191830a2fda08fcc7f03210106020811e87d714dc46d43a9803e0ea21e2c41511c50dce46e852106e504662988118832709040c94035816200d21b6c3eb07890d9e1b388e2858f0b1c1b643c388020f0a204c4650811054609e815082fb08340be40f9811e03e2153c8af054d0ffe1fe83ff019509261248278885b31f40c840d9806e03621fbc3f707f2032a1c5c3cd074d05860b08354834705ac0bd822903462ba207ec38b11b9010e07c890901f900ce019804303d5036e04080da8857017406543e198d204461f08c790221017e00f80170dfe1cbc02f808f11b5015e025805b03d5011e023805703d50ef633983bc8853007c00e801704720ea21c5cc6307163192213c01f003a044a118c76d046102fe470844b028a02fa212c07701c9108663183bf18c9107e59f8b5482e729540b943a983520ea211cc21b0471034601f824101a10f0e1a1828105720f0a20ec03705e9106e2fd841a84eb033406782750351106e3cf882d05350be61e9879f05350a7612381e083eb0a740fa42f785f224ec17b41bb837206ea20cc0af0162032a204c44d08c6238407288610811105e1ef8cbe845f08bc407876d03f1105625e8366858b238425b82c4881f17fc2fe80e281eb03cc48980f4881b17fc20642f1897e12d447088af05e10b8e46e82e1121a0b8a206c0a1013a1032102c05304090bbe47082f112e60bba024c04901ed062e46c818a881b1c341bc86fc831700fc0c5423b857a08ea205c127043607b2204c00301cd0fd646f828f00fd0bee3ac82fa8427180408183f4841f236c109890f041d101612081e6880704bc17443f580760eec06c43ed87760e3a15bc645056d0f9634f870d05410f8e01d80e48723038c0dc87590ed60bea0ddc8af1129046647281190f3e0a920dacafb15fa06d40dd80e4871f0a3c17a406383ce018c0f54107820a041c4774353811a0392199c72b071d05ce062817284cf03dc1e581fb81820f4c1c8881483c317ec0f04199833207ea0b0c16106a5065e0cc819682230584088420d841a0cca092c39f04cd0226106839f01120494604417f873e05fa12ac20d011209545b54185873e061219dc39f0675055e1068156829308340a4413f841a04fa193c089041a0e7c1934183841a02240c14263841a022413143c78112083412a8b6482f70834044817a82d70834044816a82e708340448172825308340448128831b002c0c6436583320d9208ac199022909860cc826084cb06641324357878e0d5a1aac3c706a906460b08190832b0584641819487c30f1c65743df878e32c21eec22116b10f6e02780ca87b3036448180d68313236401f824103110f5e46e80870a420b921eac089041a05ac14a8228879f0c7418f88ee8797035448580d88773238c0b282b68757020410e81ee832704dc0c943618a420eaa0c9c03f03250c1e13d8c1c85bb066466983b906c204541328181822e09cc1018306801708340c083cb15d20f2416e800a8797055c00543c983462b521e3c8e319520c64655420d953604e454e4199841a238a044c08900820662183cd3f02c50b760a4813e821312d418340c594f6042453c4035809e00d2061c0c501861f7a01ac03505b90f1614283c3853209e21dfc08d07160392194c32901c904ae46c866f0c2e04ac4b08304877b19bc07343b999c2338c0fe8cc719990eae04383aa8253295409443b797e6301a069cafb0d162bf2015c0d70056034a0d1cafb03462bf205fc8e1017e250416243b1997633321d5c13703cd0b3e09b82d485930b3c16480ca8753023c0564119915e14dc47040b78fbe02dc3ea411394f629e4089811901c90ad615a80e2874b316c636439f975e04f45d8439b92de096a1ccc0e101c90e5e5948b3e8727149446f438f8e1a18f438343758a1e0dd21c6c64b0df50e2637d89770e010e16324864701c50e0632582be86ff059c06543798c86190407140a98b3202a21b7c36f0a1e0a921bbc3e711bd0dd61b782a285230fc414841a1839e0734065418991b204dc0c489270315067e0cf81a101c90dce043830086e30a3c17a436f8a46) (q (ReplayFast.packedGroup 6 0xc5e00f8021057a066c14b84b5062d08c6471847e8153148446e409d813a08c40544107838a07b2081c103020d000e116800301f9101e0dc844086df0e641b741b1880e06c2096c0cb052204b2126c8df050a0932070c28d01c20b921f4c8e50a1e0fa422e442f91c214c41f480be88270a441fa43eb838e0faa154c8af045625fc154441182220cee19d8c6a87d713c415443b98aaa0b341cf4361838e1a7c1b040a98c8602a21cfc33f092d0d861208360839f07340e7829e83470e7c0d188d887330fac45d88e086f3088446d415782ae2bec09f814915ae2b544968afc856b0af4249417b813e0ad202dc17b00b50d4e0bd84a08147028c241430f8772238a004c86b0011081e4728207061d0cb644988e480eb0d1403a41ad8c8e06b2079c72f01e50b461f984528527070c14942a785a210ba07ec0fd18c508ae15388e48143028405288e5115e08aa08fc11f18d630f4196428185022372151c2a311c90cc645787de85a70de4227418199ba344c0c042c191c20b4c49282c081fb319407e839885c72374147837285030a041804133882604cc20882e300960d4a124c1010661085610a88da80fb0924065407580fa01d2132cc5d06a205841ac8365022e09cc1328ce119a2105c21684a384aa31ba21cc8e1087203920d6c6ad03590dae34f836a8943016c1e0424b91ba13ac26b83bb010e237c147830082872384072824b0285127e129820e893b237c147843a893703940cd8297062d0e463cf8390892b0a7c24a44438886237a03fc04b00fd00e601c826e877312dc1dc42b58c520ad222ec45d11c9126612381c70df90dee147837a80b705cc1068af108e6016a095c8d90c7a04aa24bc3af07150f1e59b83c680f701ec202449191be0f9c12582ce836b06d414a88d881e7024c30180f2875b0eb41c7444191ca22bc220445f810e090420a445d8a62076a21cc24b052e0b4a20cc4810065046e2a782450235101609b8404862304bc0f641c988720ba203cc0790195026e22f809b013211740d4849101c901e60e4841900f101b6188806d06190c16104834c833f152c182419d82ca067c0ce4495885e032a242c17309090ac633982b089270f3c17e4033847200cc07244538382114a248c0810159123e10d821d047512364778219047a07aa244c82d0bf60a6a0b6c16f02d90b1667482648287050c1624033810200ca243c1f50625113e386844f0df9107e594841f078112160be829508e5120e0dc82fa841f04041074481843612020b6c16d0195120609a81ec83df08f40f7447f87de0aca151c2a513260a8a07cc10101f111f637e896b0e0511ee5aa817481ab00fc1d980d480af015c0724243897e238a0b5ca5502d5062e61082e682c72364120818a814f029c08682428237147408d4117822e058a0aecb3702b911e61bf82be871702cc1c543858802302a03ac1cf00e90ad61c282b488ef04a40ac434b98420ea219dcc5106590ce6085840e830b0ce40c24121824206120bcc1210675045e08b817885cf0b9c1a5445585ce312a1d4c2e71891055e0ab8476827f04fc23b417596de05d2185cb0706150cce1e9805306210ca62fd833285f30f3417c40b1803a0ea2018c0b100610c8e22a88de808304e4020405b8652236a02cc05b00b1049619181248207117422f81a88093040c024429380f601d2045c29304f101e60458078878f0f1c09243b5876a3362004c8b700110ca659b832884ab314462b415d84aa0572232c19b01ca0a4c18a42298452063a191c18304420c8a231cc1f08f1097e23d8124842f336466d821708ca118c12f42dd885a105c16e4187830e334223dc28706450f565f58bff04f60f52204c863081111d65b6817488e72c1418541cb983a11e20e4c1c90396032a1dac3b519b511c61148b2a850f08a41344203850e080a228cbf5180d100e60e847918890c1e183847887832da40ae42df84522cac59f407980f20b7a131c26302490ed6231846501c9013602680b1058d00c601b8030860b09141e083048657237c2888402864f0c9c13d832a84db09b446f411b876a046a1eac32506550026396800885af023c072426185ae237a0c0c26103010c1e5ff8bf5180e0c1a139c2730405068e238845103450b7623a82dc873f11c422883d4865711cc195408988e211441cf808884ab11442388254869711cc1a5420988e60822193c45108e20c9a0c1c45108e2060a131c45108e2098a1e3c45108e20f1a0bdc45108e205ea094c451025108a62388228831b11c40c6400b88e2002c58f8b32822f11d408b420388ea080a23cc473186511de2388b1c861711c458d42e788e630d20bbc8e5061624d40bb412d825a0b9a136c1370a220ba20c0c475022a06020f3c26d02b9019e09781e680b3023403380e4805f0164017842488eb11d44708d27117634a223acd2707d634a2239cc290f4630aa138cb4504e10dd628788e507260dd44c982a488e32c440e38b1287bb236c59b8b4307b9071e0e388da85af0b6c48f82d688df08e413f446d882e334220ec3bb083911ae1dd845688d3237c14780de86ff05a41bf44678646049211dc0e5007608ea230c8df051e143c16d445b851e0bf222bc03b05fd0eae09b83aa88ab0fbc28882ce875709041d5416b88a22994062816a88a704bc0914215847208520b9c17308a3) (ReplayFast.packedGroup 6 0x237461e83ad188a31d462e84a306a205fc1ea811081c303841dd88dc81c32394325823303c2236c0e380ef03f21a7c46f8023004a009c3d5876b04ce038401488dd010e148422e807103520a341eb806f062903863b587ab07a607ec17688dd0a4211740d480b701c222bc3ac87de816f238425a80b68467008c013816911b208d446e411199d232dc46f833b065e04446378cbb05b9059e18c83e70825042e08385fd0df9004e4718013001e059c085420b803e007400b82470e1a00ca0bcc427036904ae5f98178824b031452a8a6516c2236414a8ad5024a2cda067c8d90e1a04aa066c0cf019a0bfa0f4c8db05ae08520c7c20b031d029610d81e880f7029403d415d95d20572115ccc904c9068e0d1820b97fe301a024c3cd009102be0488053035202bc10542278bf60f7a05dc31b0175089646f813704c20b6418c83e7072608ac470421d838e1cbc37d414b829611cc185843502b10866020844c842308a42238173041b08840de41f188e60f240944151850e0f240a8410987fa0a6408441df91ca073c1f441db853e096406541d3849e08940478210837f14c40e281da837b2cd414341bb91c611e20dcc8ef0432089a0d6c8db166e088459f847a831b2d8446c8ad5052a052416180c8825304a4239830b086a11da0aec0c115e20c2c2248ad708ed030e0c680c2819305740b8833507ba03220d1cc23075106466118454831f308c173418388020cf20bec401181905ee0c8833c82f30644606417596ae05d20b9cb570781055e0ab8b2e8017055c005413f827e2cb20b8c13f165d057609f800a82ab068c0c74151834609a20a7c1a31655052e0b9817c827b05cc1064129825205f2098c2bd03a5016e02d8182824305c4381411d889e2392085c49311c5041e20388e481c3038446e40fb80b6057204fc2bb0715027604f809c81ef0c641f540e78f021dfc15640c3866a030a064c4750241030e12e8120818304a410640bd91ba069c17140b996c205e405c813f02e6083205dc28b02a502e659b88db0016088419b40b791c20f9c14b40a58726144419640a3855e2362020c8df0bf60102027c64b046501060a588e3009e028c45780410bfa17fc3cf81b911ba143c05280e303f205ec09c8468814b1d6417d8803016d0106125813b0176236431e85ff0bfa06e43cf88db009e238c1f7824b029622bc06180e7014a00043ac82fb07220bbc40180bd0172032433980c10dea23741f6804101d103060dc81bb0556030402e80cb04862372073c1b907de092c07181f902f618a40df82ab0272041c16a821d08120bac15940c391c60fbc12582328183047416a8107043a102205dc5ff0bfa238c1f7824b029622bc05d837f046502ee0dc800101c607e40bd82ab0272093446e40a38bfe08fc14f80a30671013e457879f0176013c2fe85ff037204f447183ef01ee039c457879f0186238c125814b016a03ec00087590ed6125405b88dd11b20ef4164863d102a1ddc06040fb91c617f42ff81b9027a0fbc457840f03f205ec155813905d103de1988759081e07e40bd82ab02720ba2060c8d9027a03043bc824904b5039e09e88e307de0caa06cc1c5090102ee413882b009e17f42ff81b911c60fbc125814b0efa0af43bd80bb00021d6446e850f08c211a409c8231057e0bc41bf885f10ba236407381f08177238c2fe85ff037204f4457840f03f20aac06f81390359013e2fe85ff03721e7c09e88e307de092c0a588af016a0af40a98321063602ec1e980f70556107406f843b027206a406c80010eb21f6404980fb009e0c24065805d091503660d6840e817702ec09e88e3057a054c190879f029603043fe82f5006e036409e83ef11ba143c1ab40d9866207d43ac840f02160e3a05dc13d11c60af40a9831b06420fbc125879f0bfe17f40a588af016a053c20e81c70d3e07e446d80bb0a2208e420c8481102a041c0ef827507160ecc09784e101b204c20a7c8af0f3e030c2fe85ff037204f41f78331037a1d640fc82ab02a210ec3a880e502aa04340a740f7838e1a7c0fc88db0002144411c84190902041c13a812f07b603da20ec1b9027a0fbc15588dd07760d5a1c7c0cb085201f21abc8dd087611841c783bf05c9092646e850f048e1c34043824901c20c0401584f306ad0aae15588dc84870a3c20e414b8296237205ec23f081e02f41218230829701d446d412d86fe052c09644a180e60ba20fbc72f0711001e38b8006814702940fb80a2840f081c472433b987a0cbc19d44638f5223920edc51503b6092c1fd8500864b118c5ff832487170ecc1c5428185022372171c8dd07760b8a249c2910465074e46f828f07ce07240e9819b08d5081e1fd820689072ffc13d834085030eec140444995d20a54161425d87ba11d20edc25d12ae076a1cfc3190732137c196429791c20a5c22482c0867b0cf45ff8c0a85930b241cf447f80a612f4186415982e60562161caf108e509e6161827888bb14842404071805e06a403882e484c72c841108262886f0eec46e42a98552239213ec299086d081e4728531040d022e13e808a82bf12ec297815e8503237404385150501079e47286ad0881060e0c1822103cd0a8e1c9851105450dc61dd803f06e1114e46e8517070e0b92227c1b905510e0615e838088271104470438f91be0e3c01b80830825)))) (q (q (ReplayFast.packedGroup 6 0x22c084817700c20da41b181a903e60d7c03f80b1093200e407240bf88a203bc115822918ae10b41f0819680e30fa40ef836d0341010e47084b507f614c4395872f079a02cc02180f9017e237a024c8dd11be07ec46c88db00922394471820d00bb239434f840d020e17f41f2404991c601c402e84d50a96154427484db11be0fbc15e88dd068a0eec24e810308b60554024405d80e2238c11b88df07de0af40f888dd01d201740d241bf91c233240fe81be80e301c446d41bf86b211b40ce81be8217061c0854197832a061c1ae819d0412045a085c1b50762065c66e810b022d08de0118030837f06d41128116813f155404f41038776040a03fc0b507b101c647188dd07760af40df807f11ca237c043807080ff237434f879f11be0a3c0b3837500fd06fe46e823711ca06fc470423791ba083446c81fb11bd083634f88e10f3e0ddc25a82bd077618f4386836b06520d54397820f11be04c4147802d041908d6470813b11bd08ae228827b080507c60f888e2845309ec07d4211834e125a106c36f017d054e15e8283041a0c0c0a9420d88520a0c13c410391be143c1fa824307ed01b659b88db020601b20ffc8d90b3a19cc1cd81fe817f02fc21c41ff83fe2362104c1bd044907fe2ce82b08207057457488d915aa0a5423b82de80e701cc08141f5853212520f8c3ef057d06f60e58cb7076105ce23681b48017055c005417183b6055a08ec17100da06f40b940fb823a03ea004c82b0011078e0fe8cc7076103ee61e8402811303ec1e38bf50111076e0ae80c103e1072e67182c4822b338408a41b599c20b120becbf502f90676674822a833333a411a419799d206620c5c18b04990606104824c82f3062c1a6417588e209c20b6c325188d05960e58c4682b7091c37e411182222362090c121091d053e090823a827b30f41978410823b095412740839642236c59b82210106119a039c8df05d20b54039845901c9001609e8b21027e2b540a583dd1652236408e847b000a109c0a740ad85320ae41894085810a08dc1c380ac82a32c8456a814f088e0de208ecb2104520472014c1a70051050e24387d482430af4145831b05f9011e02380e4807b0c8401e411183fe07d4478403d807a044208ec47b041a05d206dcce101b5038e0ab83dc81b7096c0c040bb864211aa051c3cb01b60f8a041c28702f20542025c37d070623ba024c8dd051e0eec0da40458a1e0dea021c0b30091009646f802511c6059c1f781da804b009446c88e302ca12f41b3402591be011434f802502ce238a012c025008a1a7c38688e304ba12f41b34025808a1a7c3cf870d11ba237c012804b06ea238c46f816711be0af405d84bd11ba0a3c1dd81c907ea0adc0d48083032e010a025c8e111be2374012828f0776011434f879f0e1a238c0b384b711b6094c15e8297054200b4101813106de050a012c045004a237c34f88e3097a059c206804b02b60d9a025c79f0bfa012a012c8e311be011434f8167097a236c46e836711be1c3434f8167097a014c470863d04a6065c1078297029a06742068703054217f4051816d015e112c330802503c5028e00080e30c2a1984051404b80820472022c8e511be238c1f788dd0a1e12f402283bb093a0af40258345068605b41b3404591be2394471804507de0f12022c8e30c961c340b288dd11be239446d807502da0a141f7850f05d204e40518001008a1a6c34e840f0cc60842022c6610241010e172804500861cbc381425f86ba096c0fe8cc684b332ec12c425d8c8a11f212dc41706b5096620b8cd2849f3174637424d98b60d3a124cc5b18dd002e0058334846b344c1b242339a2609ca115cd1506c9045668a8114844b345413941d387a61cbc13b418f864608920b3c3ef02cd05560e988da82130424470414f829e055204ec5ff0139053e0a5814e8253299456a812914aa063a108c09d05a5080e2fd80b5041d06d60cd83cf0106114a092c49f01c9034e09288de800b034c21e8005036907ee01f83bb051e0dc44a182f283e32bc40f841f590ca096a0edc69f11c906b623881ac834730f41a54191839606420cbc0b50df9063e036814f167d05be1c280ee819b2fcc0b7404b91ba0a3c066845b005a012c212417188e208a20b7c17d034505a647183ff061d04961fc84428217080c6748196819b2374147850f05c101c646e828f0a1e0c02014c52106f5009e46d8b370442097a011c00d11ba009c0118029010e0eec1e5826f11be143c1f7849d051e01c406640f38a221062077c27b06950386110841e80db088422340258272028a007c12511b500360b48ad5029223640b7844902e20a545b08ae9004e00940148011001e03bc006864b11ca08cc0f08a6511b60f74064847501c21c0c37e8a55024a1cbc062835303062fd40be818f17fe0c1c1078c070322042c3cf88e1096a07ec40383cd0092076c079806d01ca07d43ea839911be059c05f41fb95aa236414a8c7511c2299452a80c506a60c1c68988df196e07f461e8c4519d208aa088c28f05fd03865b0816911b205bc56a8149089205c4472823307ba11d4064869f15d2192c0f08a6508ee0a542388b210422060c46d8221166e0a1c2338bf502fa063c011802901c22fac13583250322239446d869f04422d8459b81e114ca11dc14a8b21050e119c65b88df1a26) (q (ReplayFast.packedGroup 6 0x342010c8df051e237200fc00d0061000e00180c111bd000e47180ab00e60094590805317fe013415e84bd11ba30f404388df196e0f5c168852101b6314405f8057003e02ec0d38ad518ea052409f8021038e0944049809700be2d840358261021e0724207847f077e10840ea81a914aa028c1e980610296011403f8beb00860f740618a6502d6212c420830508ea05bc1db8083198e336c0b0800280430af405d8239097a094c029802501b2117401c823d004206a4072808504060104244806e80830fb415a80c70081030614788dc80df018407a404187a203fa010c0bf0081007e15e8021003e01bc10040ab86e6237a001c003015502fe00181b68137000c04d401b8006006a03ac00300e90036001800c814f000c053409f8006027a02bc00300ad02de00181068127000c049405f8006017a03fc00300fd026600180be812f000c2204079800601e2038c00300e101860018060812b000c05b40738006118a02cc00300e501260018048808b03ac076830c8047008c172403782f604ac069400798ae10b40ca83e1000d008e02c8422802309ec07d4007830e0d740de80068007237446f88e307de000c0438011021e0eec1478261025e0af405d8023046e238a011c1a5008a023406088da8023004446f88e307de1444485823d048a237417183bb021e0a3c2308345025e0b9406581af0132008c01b82ff012a025c477855103e1002665b88df04b2097c004800681170a5404540d398a2034a06dc137048210cc20240d9810e0a3c05d846e81ab062446f40d38316068a03eccb711be238466481fd00f9033e61e8c510301032656a81588187236c59b80e08037018400d40c1838a03ca055cbeb07aa05b462b8249085a11b406d813d07610286165827c80fb0d640b980068023004400a807c80bb000c02e4007800e02ac0cc4083804a020a02bc05703cd017e02f80a0817f0dac47240b787ca2392014c3b3010e00a204dc025024e048c2058393013502c60618482800f001c08b405180a20b1a003c233000e0892055c0070339029e11388e4813f0d84472409b873e2392049c0f711c901fe19888e480f308bc472407188362392030c2f911c9017e41d88e480af20f44724007800e238a027c06300ad006e24d801700360772003c00711b500be199802f03a501060298093011e066c1998142800f237c1f7824b009e237c003828f11b9001e46f819f0496027c3cf807f11c2010402f829b07a6001c288800301b207141f782db00c20c8418e831f0336023c040809b091901865b0809f00062c8402f841b14ca030409f88df07de09b456a83dd08ea1e7c03f88e100820a6c5ff80c511b229540a8838504f6030c1a081c50a22314406f813900c20eec46e4061857a0f4c06c8c75044232dc663820505fe2ba401d8295001e03f459b8089007a018419383a502c205942168c5708da0f841ae810b076a085c10581d080bf237c1f7824b070208dc03f88e100820af4288800301b2071421b814f02420eac03888d900be1384118815300f1027e04f833f11b9022e2428ae916c2056408e405f8416017a03fc24b0276237a039c1f911c901c60e08310806b071c0a2401391b6004c1ca8035016600fc08083ca806b00fc009854f0742154c1ca808b11ca1e7c05982410526237c01a8073038e1a7c06a8289020a06a403881b308b2064c1bf8283031d01ce46f88e50f3e059c46f8137048202cc06a81d700fe0a8c03982ce80ff238403f4013854e0b3446f801304222372045c555059a02cc1d983cd074e0a9c1a38349036206ea03fc8df028e124203dc017003a007c019403591be02dc03f803500f501fe46f807f0a42237203fc8df026e1284167407b91be0c641f7829111ca070c457879f055201ea01ac2cd004600d203ec8dd034a0a0203ac27f03ca0e4c0e382a480e304dc08d81b880931e7c472404397d609ec05c83408073021c122851f03d500260da81e30395000e46d88e311ba117c001400784ae057a001c8dd000630f4024802511b218f401c870d0e062ba40c68b6115aa052414a82c301c611d41dc80c5166e07840948183001e033c00480070d3e31d403a8c5100fa01fc663403d88a200f2003c8d9045a01c40e886730d6206ac05580068007012446c863d00721c34381869f0772237c6288b37019e03145b088e1199210bc0fe800303c204a40128ae9031a2d8446c8ad502920a5416180e308ea060c31e870d03c2003c0be8c7517fe114401e8cb7008500e601c88dc80db2ffc0b7403998a200e201ec27b032100e661e8039054e237c28783ef07760af414780e908c200f406981a5026500e603a8039077231d4012872b14ca03045b0815d01922ba4071847500da060c02489790e421cb406788d90e1a01c410c800f00fa331c03fc4b511be0fbc11b8445078610ac1b3407d82fa0c145ff80be80e323646318c65045a1fb43f881ff0b3a219c088406184f605e2021c3a5085a11b40da8225022e04541ac816104f6062a01cc8dd00ea237c628842f196e010c470802512f2012401c824b046900e603082a7007201c41a184e9025a0692030cc7516c22ba43958a6502ba038c23a80c10192033c036800f0006029c0c1817d02f205840df842d074a06445ff8450807301d415388e107f614c410381cd039e06840d281f500fa) (ReplayFast.packedGroup 5 0x1e46e88d90482021c20a400591ba17ec395800511b204dc04f838d02c5001631e829d0bf60254002872b11ba14840438071014e08fc21b828f005a116c1eb8077009e071c1c440058bf623744718013075e2364002828f11b900161eb8373000a0e741d083a311c6004c46c863d053a17ec04a83af0236148404381eb00ce069c0068223097612bc00380d700d2012a003c8e3002623642fd80950056035c0028063008d001639581c70711000e46d800511c62374043800311c212dc02482bd000e005c00c803b04260c8400d82f6800f014c4708317029a12dc0128087009a094c0e3800703d208e41fe80a105320424056803907a20b04295806503de0f3a001c8dd0776000a003c14d04a6071c0f48215006a024404d80ca800b035400a814d11c62374002801d0012238c46e8005003a00540a680b50bfe17f40288253016e001c084825102810026003800f03ee04240a0804d04a1001e4718119072604c2002c8dd010e002400280b50bf6084c09240058012044c47188dd077630f415e827b002a12dc012822118a201245ff800511ba0eec043803b0c7a056c137400581ca03f40868b610712007c53280af093e01340008053011e087c0598169199200bc63a829b15aa29540b58beb02a2001405c8037076e033407d8403000d007e31e80f0802b2384007c8df0152238c46e828f02ce07241dd80008013238c00488df05160f5c0b3808d04c100261dd88dc8003008447188df00460fc4007800911be009c48f813911c6015c0118001081e008401888d900ba012415e8059002a000446c863d057a01ec105829d0dfe1cbc10780b3018e10c40738078802b066c22b82bd029e018404e805508c9003e130800911be009c48f88e300ae008c000840f004200c446c805d0c7a0af40ad807b03360bfc01d8033011a0f5a004c0270006238c02b80230002103c46f83f1002a00840188ad502922ba446c82950586055c02e8b2107ba314431e801f04f608840628bff038e087424c81d901e22d84045826f196e098452a800f14ca02c423a8b37070a00ec1938089007a034c07e81650022315c0bf811f00120f8446e8c75005202cc046820f01b9009e47188df00460fc401080a905d1008e010803111b2017447188df003e0af41288027025e0fcc011402791c6237c00f80270179008e46e80870a4202ec01181ec804f31d461e800315d200840188ad50292236414a82c30016055c02e8b2107ba088459b839708f606142418c5111c60af446e80bb01fa0c1465b816117fe2d84064808b004e05bc11583a518ae10b41f080088063238c15e803f05fe0c6c0cd81a90102))) (q (ReplayFast.packedGroup 2 0x6b40c28b37018a30f452a805b03060004002800711ba1484471805d012a026447080b50e5e083c09840019642098c03680cf00020014532800315d203140048ad5000e0a5452a805b196e088461e8bff08a208ac008817f001a2d84193400d98a2315c08f807c800323741dd80008013237412080870829) (q (ReplayFast.packedGroup 1 0xc05f805700ba029403a81c70932017c207400391ba148400088e311c20f9c21f400180062ba40028a6503b6002c0b88007052a002456a847702ea) (ReplayFast.packedGroup 0 0x46f88db0092001c31e88dd0a42021c00081350436)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000410089040000840800010000000000010000040a00004200000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000410089040000840800010000000000010000040a00004200000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000410089040000840800010000000000010000040a00004200000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 53, 58, 77, 79, 86, 108, 156, 175, 182, 187, 206, 212, 215, 219, 228, 234, 250] 0x4000410089040000840800010000000000010000040a00004200000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 54 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j17.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j18.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j15.mp hpred)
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc217c2c821) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e23bc58871)) (.fork (leaf 0x19a2744888d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea35469895)) (.fork (leaf 0x106a0b) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x5a09406805)) (.fork (leaf 0x1161a7) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1a232462889)) (.fork (leaf 0xda1ac2682d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023f47a87d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x106605408))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x1622b454891) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x20230458841)) (.fork (leaf 0xde19c31847) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xe210418829) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e27c4b817) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e21c436851) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd20e414825) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x117183) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xba56d2d8)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 52] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(bitC h 0 1 5 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 2 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x1fe3045f89f)) (.fork (leaf 0x1c61ac33863) (leaf 0x121892))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1a62cc4a893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfe1f43d83b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd212423845) (leaf 0xc216410819)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0880f) (leaf 0x1b63346584b)) (.fork (leaf 0xfe1c43782f) (leaf 0x12781e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1822844e821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1021fc30841) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xb4561234)) (.fork (leaf 0x16e2d459833) (leaf 0x18c711620)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1ca33462885)) (.fork (leaf 0x1d21c434849) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x17626c4981b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x130830))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1021fc3886f)) (.fork (leaf 0x1da2b45282d) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1d432855) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x70060)) (.fork (leaf 0x16e2a453887) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1922a444887) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xbed7623a)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 15, 71] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 4 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x380400610bc16028020) (leaf 0x120890))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x19e23c4580f) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf21d434839) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x109145) (leaf 0x15e23c1780f)) (.fork (leaf 0x1d22a453889) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xfa1b43282d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4d88f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1d2394648a9)) (.fork (leaf 0x1021fc3e871) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xb155b2b4)) (.fork (leaf 0x1e230458891) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xf21c434865) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x2023e4748d9)) (.fork (leaf 0x13a26c4988b) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x116a2b)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x1aa34c2a853)) (.fork (leaf 0x15a2ac5282d) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1be33c6588f)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x54028)) (.fork (leaf 0x10f1a5) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x18e23c44887) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xbc571238)) (leaf 0x1ee2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 60 [58, 52, 28] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 88 [96, 72, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 19 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 3 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09404805) (leaf 0x1822fc588a1)) (.fork (leaf 0xea19431845) (leaf 0x122894))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a25449885) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x10317b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xe21a418829)) (.fork (leaf 0x1762b45588b) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da374668cb)) (.fork (leaf 0xe21bc34851) (leaf 0x128820))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1c62cc51883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1d638c658ab)) (.fork (leaf 0x1021e438861) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11b886)) (.fork (leaf 0x16a2cc52895) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae32463847)) (.fork (leaf 0xde1ac3182b) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x2702e03c0400720d81a028) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1d239c718a7)) (.fork (leaf 0xfe1ec3785f) (leaf 0x131832))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1d232454889)) (.fork (leaf 0x17e2bc5388f) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1e43b837) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x18220420839) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x115189) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xc1d7c23c)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 66] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 2 1 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 20, 60, 92] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 5 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xc21742c821) (leaf 0xc758730c))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e23a458871)) (.fork (leaf 0x19a2b446885) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xb20e40c815) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xf21dc34839) (leaf 0xf35df258))) (.fork (.fork (leaf 0xca15422805) (leaf 0x11e22c0780b)) (.fork (leaf 0x15229c52829) (leaf 0x153ea053e))))) (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1b234464849)) (.fork (leaf 0xfa1c43684d) (leaf 0x12689c))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23c4748e5)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x10760740c))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x119802)) (.fork (leaf 0x1822c456831) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x400608be1782c050040)) (.fork (leaf 0xf21c434867) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023e47a8e9)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe37c6b85f)) (.fork (leaf 0xfa1ec2e83d) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xe21a428849)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e220438831) (leaf 0x129822))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023e460881)) (.fork (leaf 0x16a2b452885) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x3105208c11021441004) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0xbb56f238)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 28, 44] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 60 [59, 52, 28] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 100 [104, 108, 36] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 62 [61, 46, 30] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(inc h 3 2 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05402803) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xea1a432863) (leaf 0xce595242))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1a62cc4d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f636c698cb)) (.fork (leaf 0x1f61f43d83b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1422741081d)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1b632c4584b)) (.fork (leaf 0x10716f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1021f438861) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xb5d642c6)) (.fork (leaf 0x1762dc598a3) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1ce33c648c7)) (.fork (leaf 0x107169) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1ea394718a5)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x15229444885)) (.fork (leaf 0x17e2c45788f) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e234464851)) (.fork (leaf 0x10a175) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x2702e03c04005006)) (.fork (leaf 0x15229c43827) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1922a444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xc0d7a2f2)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 34] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 101 [109, 69, 37] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 1 5 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d45a875)) (.fork (leaf 0x1a22c44888f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1f22043c859) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x13a2540e815)) (.fork (leaf 0x1622a452829) (leaf 0x1576a754c))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d633c668cb)) (.fork (leaf 0x1de1c43786b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1be27c4d88f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1021fc3c861) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb355f2bc)) (.fork (leaf 0x1161b1) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x19a32462845)) (.fork (leaf 0xd219424829) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b62744d88b) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d639c71863)) (.fork (leaf 0x1fa1f43685d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1021fc3085f)) (.fork (leaf 0x1622b45282d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x12a824))) (.fork (.fork (leaf 0x10413f) (leaf 0x43)) (.fork (leaf 0x15229c51827) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x14e25c47887) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xbdd742e6)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 7 (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1822fc50841)) (.fork (leaf 0xee1a433863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1aa2d44a885) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba3546689d)) (.fork (leaf 0x10c17b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xfa1b41e82d)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e21c437851) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x16a29451885) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14622c42883) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb85692d0)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1ce35c63847)) (.fork (leaf 0xe21b43584d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10b139) (leaf 0x110a1f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfe1dc3785f) (leaf 0x105603404))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1822c4578ad) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x10a20c02803)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e23bc768b1)) (.fork (leaf 0x19626c4788b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xc3d8023c)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 2 3 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 5 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1021842f821) (leaf 0xc6585308))) (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23b458871)) (.fork (leaf 0x19a27446885) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xb20e40c817) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf21dc3a869) (leaf 0x12c828))) (.fork (.fork (leaf 0xca13422805) (leaf 0x11e21c07807)) (.fork (leaf 0x15229c52889) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1b232462849)) (.fork (leaf 0xe21b43284d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d47687d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023fc788ef)) (.fork (leaf 0x1822c456891) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xee19c31827) (leaf 0x123816))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023e47b879)) (.fork (leaf 0x16e25c43817) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1fa1f43d875) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x19231c24847)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e21c434851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f4788c1)) (.fork (leaf 0x1ca2a452885) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20e418829) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3105209411822042804) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11c888)) (leaf 0x17e2dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 28, 44] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 100 [98, 108, 36] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 52] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03402803) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1c61ac31823) (leaf 0xcd593242))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1a62cc4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1d63346584b)) (.fork (leaf 0x1de1c43784f) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1021f43c861) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xb4d622c2)) (.fork (leaf 0x1762d459893) (leaf 0x158900)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x19a31442845)) (.fork (leaf 0x104169) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1422744d895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1da394718a5)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x1021fc3e87b)) (.fork (leaf 0x1622bc5588f) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1a233464851)) (.fork (leaf 0x103175) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1821041f839) (leaf 0xf3)) (.fork (leaf 0x16e2a453827) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1e23bc7386f)) (.fork (leaf 0x15222442809) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xbfd7823a)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 10] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 1 3 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 4 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1822fc5d83f)) (.fork (leaf 0x380400610bc1702c020) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1a224447889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee35c69897)) (.fork (leaf 0x1f21e43a859) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1a624c29813)) (.fork (leaf 0x1622a452889) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b42682d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023fc6f87f)) (.fork (leaf 0x17e2844f88f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1021fc3e841) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb255d2b8)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21a432829) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x13a26c4981b) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d639471863)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1b634c2d853)) (.fork (leaf 0x1622b45288d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1de33c6388f)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xeadce252))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x5d03a)) (.fork (leaf 0x16e2a4538a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14e23c43883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xbcd722e2)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 127 [128, 111, 63] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x1822fc58841)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x13a25442815) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x10617b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x10614b) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1762b45582b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x1da3446688d)) (.fork (leaf 0x1e21c437869) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1021c430841) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xb7d68236)) (.fork (leaf 0x1ea2d459895) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1ce32463847)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x105139) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1ba2844e895) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1de39c718a7)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x104e02262))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x2023c4608b1)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1b634c49853)) (.fork (leaf 0x1ee1fc3b867) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1201c02803)) (.fork (leaf 0x16e29c43827) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1101ef)) (.fork (leaf 0x13623c45883) (leaf 0x1378be))) (.fork (.fork (leaf 0x10915f) (leaf 0xc2d7e23c)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 64 [56, 48, 32] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc216428821) (leaf 0xc8589310))) (.fork (.fork (leaf 0xda0f416825) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x11e22c4380f) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1f21e43b859) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x12223c0880f)) (.fork (leaf 0x1d22c4548a7) (leaf 0x1546a1540))))) (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x1da1f43886d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023fc7d87f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1f23a4728c9)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x108609264))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb0559232)) (.fork (leaf 0x1e2304588a9) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x400608be1782e058040)) (.fork (leaf 0xe21a433829) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x2023e47a879)) (.fork (leaf 0x17627c4e89b) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1622b4558a5) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de3446788f)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x4c018)) (.fork (leaf 0x1ca2d452885) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1e23b4668ad)) (.fork (leaf 0x12e23c44887) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbbd70238)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 3 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x1171bf)) (.fork (leaf 0xd219431825) (leaf 0xcf597242))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d80a) (leaf 0x1f636c6989b)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x720dc14827)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21bc36851) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1c629c51883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63ac718cb)) (.fork (leaf 0x2022043e871) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb6d662ca)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf61bc35863) (leaf 0x12581a))) (.fork (.fork (leaf 0xf21041c819) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x19a31446885)) (.fork (leaf 0x15e2ac5388f) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1b635469853)) (.fork (leaf 0xfe1e43b867) (leaf 0x12b826))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x16e29c51887) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x3102a04c09011221842008) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x11e80c)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [14, 15, 5, 29, 45, 77] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 1 7 (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [32, 12, 60] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1822fc5b83f)) (.fork (leaf 0x1c61ac32863) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a625c4a893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f236464859)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x16e25c1b817)) (.fork (leaf 0x1d22a452829) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1d636c668cb)) (.fork (leaf 0x1de1c437867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x1822844f89d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1f23a454869)) (.fork (leaf 0x1021fc38861) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc216424819) (leaf 0x11a884)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1ca354668c5)) (.fork (leaf 0xf21c434829) (leaf 0x124818))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1762744d81b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d638c51863)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1ce38c33863)) (.fork (leaf 0x1da2c45682d) (leaf 0x16fed85ae))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1e43a855) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x10ca17) (leaf 0x64048)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1181ed)) (.fork (leaf 0x15222443885) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 35 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x202304588a1)) (.fork (leaf 0xd219c31827) (leaf 0xd259d244))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x16e25c49817) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa3746685d)) (.fork (leaf 0x1fa2043e87b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1762ac5188b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x19a3144684d)) (.fork (leaf 0xe21b434851) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x15a2a452885) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0xd20e414827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3043085109211421841802) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xb956b2d4)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x19231c62889)) (.fork (leaf 0xfa1b43584d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1a2334648c5)) (.fork (leaf 0x1e2304588af) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1b235469895)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x11221404805)) (.fork (leaf 0x1101a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e23bc748b1)) (.fork (leaf 0x13a23445885) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0xc458123c)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 52] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 5 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc217c28821) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e23b4748b1)) (.fork (leaf 0x15a27446885) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x720840c817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x108177) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x9a11406805)) (.fork (leaf 0x1622a4538a5) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b232462889)) (.fork (leaf 0xfa1c436865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2023f47687d)) (.fork (leaf 0x1ba2744681d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023e4788e9)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x20230450841)) (.fork (leaf 0xde19c31827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1ec3a83d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xa213424845)) (.fork (leaf 0x1762ac4582b) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21a428831) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x2023f47c8c1)) (.fork (leaf 0x16a2a452825) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0x1e23b4728cd)) (.fork (leaf 0x18a29442805) (leaf 0x110619268))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x11c808)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 28] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 62 [61, 58, 30] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 66 [82, 98, 2] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1c619c31823) (leaf 0xccd92242))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1a626c4b893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1be36c698cb)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x1921a424845) (leaf 0xf21641c819)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1d63346588b)) (.fork (leaf 0x1de1fc3886f) (leaf 0x12789e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1c629c528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1021f43c871) (leaf 0x133836))) (.fork (.fork (leaf 0xf216424819) (leaf 0xb45612c0)) (.fork (leaf 0x1762d4598a3) (leaf 0x158880)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1ca33462845)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1da394718c5)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe218428811) (leaf 0x1021f43c875)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233464891)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x73)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1922a444885) (leaf 0x115623444))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 100] (by decide)),(cycle h [12, 28, 44, 60] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x380400610bc17028020) (leaf 0xc958b240))) (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x14224447889) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1f21e43a869) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x19e23c2780f)) (.fork (leaf 0x1d22a453829) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x360680c918c31044048)) (.fork (leaf 0xda1942682d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc778bf)) (.fork (leaf 0x14227c4b88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1021fc3e861) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1e230458831) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21a432849) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x103133) (leaf 0x2023e46c879)) (.fork (leaf 0x1762744d893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ce39471863)) (.fork (leaf 0xfa1d42e83d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1da2b45582d) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de33c6588f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x5b036)) (.fork (leaf 0x15e2a4538a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da394668ad)) (.fork (leaf 0x12e23c43883) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 88 [96, 120, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 62 [58, 46, 30] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x2023045f8b1)) (.fork (leaf 0xea19431825) (leaf 0xd0599244))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2744a885) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x104a07) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x10314b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3346588d)) (.fork (leaf 0xe21bc34831) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021e430841) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb7567236)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce32463887)) (.fork (leaf 0xf61ac3182b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x104139) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1422744a88d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee3bc738e3)) (.fork (leaf 0xfe1ec3783f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae34c49853)) (.fork (leaf 0xfe1dc33837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x18210418821) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1ce2dc53887) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x15623c4688b) (leaf 0x13783e))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xc257d23c)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 1 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(inc h 5 2 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xc217428821) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e234458871)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0xb20e410819) (leaf 0x1b235c69897)) (.fork (leaf 0x1f21e43b869) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xda1341680d)) (.fork (leaf 0x1622a453889) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xfa1c43682d) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x132834))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x119882)) (.fork (leaf 0x1822c454891) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x400608be1782e050040)) (.fork (leaf 0xe21a433849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x2023e47a8d9)) (.fork (leaf 0x114197) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fe37c6785f)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x19a32c2684b)) (.fork (leaf 0x10f1ab) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1be3446788f)) (.fork (leaf 0x1e21c428831) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x42004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x1fa3c47686d)) (.fork (leaf 0x3105209411822042882) (leaf 0x13583a))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xbb56f2dc)) (leaf 0x1ee2dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 40, 16] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 28, 44] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 3 2 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xd219431845) (leaf 0xced96242))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1a62cc49883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1c628c31823)) (.fork (leaf 0x1762bc568ab) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1da344668cb)) (.fork (leaf 0x108a0f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c62cc538a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1021f438841) (leaf 0x10c611420))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xb65652c8)) (.fork (leaf 0x1762dc59833) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x19e32463847)) (.fork (leaf 0x10a169) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820e414819) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1422744d81d) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1ca38c628a5)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x19231444885)) (.fork (leaf 0x1de2c45788f) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x1ae35469853)) (.fork (leaf 0x10c175) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1821041e839) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1ce2a453827) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3103204c09011221842008) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xc157b2f4)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 1 6 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 12] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x1c619c32863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x340580a012223044010) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1f21e434839) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0x720dc0c817)) (.fork (leaf 0x15229444829) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1c437867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1f23a464869)) (.fork (leaf 0x1021fc3c841) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x11a804)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x19231442845)) (.fork (leaf 0xf21c434849) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce38c51863)) (.fork (leaf 0x1fa1f42e83d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ca38c32863)) (.fork (leaf 0x1622b44682d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1e43a865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10b13f) (leaf 0xc3)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x10f1ed)) (.fork (leaf 0x18e29c47887) (leaf 0x114621440))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x11d80a)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(cycle h [11, 12, 27, 28] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x2023045f841)) (.fork (leaf 0xd219c31847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x16e25c49887) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021f43d875) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x820fc1c837)) (.fork (leaf 0x1762bc5582b) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1da3346288d)) (.fork (leaf 0x1e21c437831) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14621441803) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb8d6a2d2)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1b2324638c5)) (.fork (leaf 0xe21b43582d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1422744681d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2023fc608bf)) (.fork (leaf 0x1822c4578a9) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0xf15db256))) (.fork (.fork (leaf 0xca15424845) (leaf 0x9211404805)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1e23bc76871)) (.fork (leaf 0x1962ac4788b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xc3d802fe)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 2 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc21742c851) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e23a4688b1)) (.fork (leaf 0x13a2344280d) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x720840c815) (leaf 0x1b235c698c7)) (.fork (leaf 0xf21dc3a839) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x720a40c809)) (.fork (leaf 0x1d22a4538a5) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1b234464889)) (.fork (leaf 0xe21b43282d) (leaf 0x12681c))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1d239c648a9)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x107607262))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1e2304588ad) (leaf 0x181efc5f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x400608be1702c050040)) (.fork (leaf 0xce18c23827) (leaf 0x123896))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23dc6c879)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xc216428849)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e21c434831) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023e4788c1)) (.fork (leaf 0x15229442825) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x3105209411821441004) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xbad6e238)) (leaf 0x1ee2fc5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 28] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [4, 12, 20, 28] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 82 [84, 66, 18] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 3 1 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05402803) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xda1a432863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1a626c49883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1be36c6989b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x19a32c4584b)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1c62cc528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1021f43c841) (leaf 0x10be10266))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb55632c4)) (.fork (leaf 0x1762d459833) (leaf 0x18ff182b0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1ae33c648c7)) (.fork (leaf 0x105169) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x720dc14819) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1422744d88d) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1ea394718c5)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc5388f) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e234466851)) (.fork (leaf 0x108175) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x7f07e)) (.fork (leaf 0x1ce2a453887) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1922a448889) (leaf 0x11662526c))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xc057923a)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 18] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 1 4 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 12] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 4 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622844888f) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1f21e43a839) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x420740c815)) (.fork (leaf 0x1d22c4548a5) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1c43786b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1021fc3c871) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1101b1) (leaf 0x188f0a612)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x19a32462885)) (.fork (leaf 0xf21a432849) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1762744d88b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ca38c51863)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x1021f43085d)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x60040)) (.fork (leaf 0x15229c51887) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3345686d)) (.fork (leaf 0x18e23c43883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xbd5732e4)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 0 6 (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a0940a805) (leaf 0x2023045f8a1)) (.fork (leaf 0xde1a433863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1181f7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x10817b) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe21b41882d)) (.fork (leaf 0x1d62b45582b) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1da374668c5)) (.fork (leaf 0xe21bc28831) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14621c42883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb8569236)) (.fork (leaf 0x1ea2d452895) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x19231c43847)) (.fork (leaf 0xfa1c43686b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x108139) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1422744a81d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1ee39c718c7)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x105603262))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1622bc568a9) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x2a04c02803)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x114a27)) (.fork (leaf 0x15623c45883) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc357f2fc)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 66] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x380400610b816028020) (leaf 0x120810))) (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x15e23c4580f) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1be35c69897)) (.fork (leaf 0x1f21e43b839) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x107145) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1622a453829) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xe21b42682d) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1021fc3e879) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1822c454831) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219c24829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1f23d46c879)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1151df)) (.fork (leaf 0xfa1d43685d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1021c430851)) (.fork (leaf 0x1622b45582d) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x19e32c6388f)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x4e01c)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14e23c44887) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xbbd702de)) (leaf 0x1ee2dc59897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 60 [59, 28, 124] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x118a2f)) (.fork (leaf 0xea1b432863) (leaf 0x122814))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23dc5b877)) (.fork (leaf 0x16a2744a893) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x15229c14827)) (.fork (leaf 0x15a2ac5182b) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1da334658c5)) (.fork (leaf 0xe21bc36831) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1c62ac51883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1021f430841) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11b806)) (.fork (leaf 0x1141b3) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1ae32463887)) (.fork (leaf 0xde1ac3184b) (leaf 0x12589a))) (.fork (.fork (leaf 0xf20e414819) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ba2744d895) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x16a2944a885)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1aa34c49853)) (.fork (leaf 0xfe1e43b857) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x790da1ac35061092)) (.fork (leaf 0x16e29c51827) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x113189) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x11e88c)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 1 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [20, 12, 60] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x1fe3045f8af)) (.fork (leaf 0x1c619431823) (leaf 0x121812))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1a626c4a893) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba36c698cb)) (.fork (leaf 0xfe1f43d85b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x109147) (leaf 0x820e410819)) (.fork (leaf 0x1d22c454829) (leaf 0x15a6ad558))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1c43784f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1822844e891) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1021fc38841) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xb3d60234)) (.fork (leaf 0x16e2d459893) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1aa33462885)) (.fork (leaf 0xe21a424829) (leaf 0x124898))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1b62744d81b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1d2394718a5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xc214424811) (leaf 0x1d638c35863)) (.fork (leaf 0x15a2944682d) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ea1f43c875) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x6604c)) (.fork (leaf 0x15e2a453827) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x19222443885) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xbe57523a)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [12, 16, 28, 32] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(prev h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1822c450841)) (.fork (leaf 0xee1bc33863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x1762ac5182b) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21b428831) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x2023fc788c1)) (.fork (leaf 0x16a2a452885) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x720c414825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x110a1f) (leaf 0x10f617268))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xb9d6c2d6)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43582d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x13a2544681d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x106605262))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1822c4568a9) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea354698c5)) (.fork (leaf 0x105177) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca12422805) (leaf 0x3a05406805)) (.fork (leaf 0x1131a7) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e23bc688b1)) (.fork (leaf 0x19a2744688b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xc4581300)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 28] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4d4102c667159d004e0fc8013802632ba0fccca103f3073c6514013802607e60fb81f9803a07e664e81f9993e07e664381f9991207e60fc82059872081662b820583fa081663f820198da08065938c6e83fb317c63441f9991207e664381f9985e07e658c8c30803b07dc00ec01d187d07de0fb81f983fe30a20fbc1f703f307ec60c41f7826e07de0fc8c08802703fc009413781fe04de0fb8bf681ff03fc09bc1c517c503fe07f8137805604de0f98137979a04de5e78137978604de5e28137976a04de5d08137973604de57e8b9c8027004c09bc1f7026f07e409bc01d026f07fc09bc1fb026f321409bcc5f026f31a409bcc83026f31bc09bcc6d026f2fdc09bcc09026f306409bcc29026f30fc09bcc57026f30e409bcc3b026f30bc09bcc31026f309c09bcc17026f301c09bcbf5026f2fb409bcbef026f04dc0fec66d159d007600e81fd83fe30aa00ec01d03fb07ec60d401d83f2007600e8c0a83f307dc0fcc20117f507de0fb81f9838a2f920fbc0ff03ef07f45e940ff805603fe0fc8bb680572ebc015c1c31761004e009802b98be31aa009c02b00270804009c01d002707fc009c1fb00270714009c1f900273164009cc5b00273114009cc47002707dc009cbe500272fec009cc0b0027306c009cc2b002730f4009cc3f002730bc009cc2900273064009cc0900272fdc009cbe30027004c07fcbb701ff2f3407fcbc301ff03fc5664013975e004e0098bb083ef07f40fbc1f903ef2f440fbcbd303ef2f140fbcbb703ef028c5d8402b83ee00ae0ff802b83f600ae00e802b840200ae0e2802b83fa00ae0fc802b83e600ae620802b988600ae617802b985600ae60d802b981600ae5fc802b97f600ae5f6802b97ca00ae5e8802b97a600ae5e1802b977200ae015820597362e82100c1c5040308045f341c597b607160e28bdc83ef07fc0fbc1f7185907fe60f81ff800630820fbc1fb03ef07dc60e41fb981e07ee0e48c1083ef00740fbc1f718190076105801d840200765fe801d97fe00765f6801d97ce00765ed801d803a2f720fbc1f703f7082c60041f783f607de0fb8bea83f707fc0fdc1fb17b107fe10281ff83fe2f02102c20d040b08145d6420d9f6e08367da8b98841707dc105c20117d107de0fd81f783ee2f5a0fdc1ff03f707ec5df41ff840a07fe0ff8baa840b3ed4102cfb3172d08060fb820183fa2f520fbc1fb03ef07dc5de41fb83fe07ee0fd8ba883ff3ecc0ffcfb1172907f60fb81fd83f22eea0fbc1fb03ef07dc5d341fb9f6207ee7d78b9283f307dc0fcc1f3174907de7d781f79f5a2e420f9cfad03e73eac5c741ef83de3dba0f8cf6d03df2b8c7b5400b801638a20f6c00b1c4d07ae0058e2483d3002c71141e7801638820f2ce1f00172b6470e40098012002e5af800a83c700240f1cb5d0015001e004800796b6002a002c005000f2d5400341db800a076e5a9800683b300140eccb51000d075600481d59656002a001c00500072c5400340018002000e589800283a700040e9cb110005073e00081cf961e000a0e4c00103932c3400141c5800207165848002838700040e1cb050005070657281c195b62bca0dfcae3037f2b6457841bd95b606f65728aee836b2b640dacae315d906ce4d8800a835f26bc00541ad935a002a0d0c9ab0015067e4d4800a8333269400541839346002a0bfc9a1001505f64cf800a82f725e4005417992ea002a0bbc973001505d64b8800a82e725a4005417192c2002a0b7c00b02df2574004416d801605b64ad800882c3002c0b0c9590011057e005815f92ae00220adc00b02b725540044159801605664a9800882a724b400341519256001a0a7c929000d053649380068297249400341499246001a0a3c921000d051648a80068287243c00341419216001a09fc909000d04ee4828006827323ec003413191f2001a097c8f7000d04b6003812d91ea0012095c007025723c40024123800e048e4778004823b001c08ec8ed00090466003811991d6001208bc8d7000504564698002822723440014111919e000a086c8cd0005042e4658002820f1dcc00140fb8ee2000a07cc76b000503ae358800a81bb1aac00540db8d52002a069c6a700150346351800a819b1a6400140c98d26000a063c691000503163158006818718a400340c18c4a001a05fc623000d02f631080068177187400340b98c32000a05ac617000502ce30a80028163184c00140af8bf2000a056c5f5000502ae2ec80028153175c00140a78baa000a052c5d30005028e2e68002814311cc004409f88e2002204ec46d0011026e2238008812f11040044091887a0022047c43b0011022e21b8008810f10b4004408588520022041c00901071094005408180120206211800a80ff002403fc421001501f6004807d883a002a03dc00900f7106c00540798762001203bc3a9000901d61d3800480db0e1c002406b870a0012030c3830009016e1ba800480ab001402ac36f000d014e002805386ce001a028c34b0001013e1a48000809b08b4000404b82e60022024c16f0011011e0a78000808b031c00240418182001201fc0bf000900ee05d8004806f000401bc0ad000500c600080318156000a017c001005f02a4001402580020096051800280470004011c09f0005008603f8000803b01f4000401580aa0002009c0530001) (q (ReplayFast.packedGroup 6 0xeee12487c0877322641dcc8a315d50ede40e8ad2824b04941dbc12903690ece409884a876306ec0df43af8d1e2b3a196c4db065b0bfc19643ad819e0eb606b81b4875726541d5c2d114b90ea648e8396874f288410a43a58d762b421d1c78707471e341d1c79307472b441d1c187042d0e6e573839b957a0e6e512839b90362aca1cbc99314a90e562478216872305b41c8c159071f0e1c5734325864a2b721c5cacf07171a2c1c5cb730d1d0e264f1838993be07021c3c9e9070f27b40e043858c9a0e1632b8aea85cb1b54172438381aa1f021c0cacb070318141c0c8570b890dfe2b28b4c86fb27941bec9e10381062e0c5837d8d862b421bdc23906f7122c1bdc5ab09990de60c3837983160de656583778c661ee21bac33b15c10ba656982e985d21f7a1b9ca190f710dc631983718d7e1f021b7c91d06df0e9456e436d95a20db636d836d8eee1c9a01ec03d15950d661ac8ed486d70d64769435586aa3cca1b4c3551e690d9e1ac8ed686cb0d6476c435b86aa3cda1accecf06b3076c76843559e5e0d560f18f3086a70d041a9c1bd069f1e7c3e0431d8e660c72198c3311dd90d361988eea86970cc4777434986623bc21a3c007086905a60b4810e868b2b3c1a2c65f068b24cc3444343902621321a0c62f068318dc0de432b927e0cae1e88ade86532b74194c32906572d24195433f901a213219ec39d15b90cee1cc833b872606d219ccad706732af419ac81b1099084656182108667247408741b18dca06c60d88ad286633b9c198c0051dd10cb622b8434864724cc191c939037908de11b83238f1e2b42190c11715d50c7e5588ae6863b1cb40e043118f361efa186ca59061b2e1c52a430b8f361efa171cae705c72ab4171c14b15650b7615a82dd857a0b7617182dd82b60b7657382dd956e0b7650982dd95a60b7651282dd85ba2b32184c605117d0c1648d8305923206f2034c069060b1794565407583fa01d6036807580ea06d2171c2bd05c70ad4171c2e3060b09b4566430395c20c0e1ae8303899a156217ec0bb03790bbe56982ef8fbe0bbe3ec82ef8f3e0bae0a181bc85c70b8c175cae705d72adc175ca1305d72b4c175ca2505d7296c175ca5d05d70bbc175c23905d70bac17ecad105fb09ac56642eb95ce0bae55b82eb95a60bae51282eb95660bae5bf82eb95ba0bae4ce82eb85d60bf657082fd93be0bf64f482fd86ba133a17dcad305f71e7417dc6ef0fbd0bbe56982ef944a0bbe50982ef956e0bbe53082ef85ba2b32175c2c305d726140e042e985860b9637181c085bb09ac16ec26d05bb2b4416eca5d05bb0b0c16dc98505b7263c0e042d9856a0b66164822c85af122c16bc23509990b561358ad685a70d9457042d1944e2b9a0b4c16915c10b3e1e382cf87860b3e56782cf8c162b7a166c6cb059b1adc0e041918322085a165c21f058f075c163c1df037d0b0e56982c38daa0b0e3ce87de857f211456b42bb865a2b72159cfa71f7100060008ea88563000475342ad80023a92155c0011d450a9e0008ea083a7074c6af42a583a63572151c1d31ab50a7e0e98d58852f074c6ab429383a63552009c01319d503f607e8cd4852303f4669428981fa334213dc0fd199d09e607e8ccc83f307e4656427783f232aa13ac1f9195109ce0fc8ca684e307e4652401d803a326a130c01d193104d609a8c7c84bb04d463d41338266314212dc133189d036606c8c3484b3036461941ff83fe309212bc1ff184507ee0fd8c1484ab07ec60940ff81fe301204cc09917e5094e04c8bf0838b07145f04251838a2f7a015c02b1769093e0158bb283e707cc5d1424d83e62e82125cfab171909065728a34847f2b6c2de423395c6138a117cad9061508b64268ad68087010c565422b88b6089a114c6bb0f71089e1ae82278916089e11c84cc844b0594566421594262972109c98f14b908465098a54841f1b64107c6eb0381083656e820d85ee08361a9832484171264105c49d037d000674e800180023a7a0e9cd5103a7074c6a941fd88222b8200ec135003b320400ec01d03f907de62281f7988e04de07a813781ee04de5698137836a04de323813783b206f209ac133026b04dc09a401d826e007600e8c5682670364099c133186d04de099813783ee30ea06ccc2f01b330c406ac0d501b32b3c06cc63501b32b3406cc0d91595035606a8acc826b314c09acc5f18cd04ce099813583fe309a099c133026b07ec60b413381fe04ce09b8c0681ff026407fc0ff17e902665f6809997de025604c8095959e02563038095812a2b2a009c0fd0027004c66b40fd999203f60ea8cca8027004c07ec01d01fb07dc07eccc501fb32c407ecc5f01fb04cc07ecc6901fb315407ecc5701fb311407ecc3901fb30bc07ec0fd159904ce0fc8133802604ce07f8133826e04ce0fd813383ee04ce0ff8133998a04ce62f8133998e04ce6568133840a04ce64c813398fe04ce09a813397ea04ce60381338266082e60b820b984e30ea102ccb3040b32c4102cc87040b2ca4644413381fe04ce09b813383f604ce0ff8133996604ce658813398fe04ce640813398da04ce637813398ce04ce6298133826a04ce5fa8133980e04ce60b8133984e04ce61b8133985e04ce6188133826608163328ace826b31bc09acc6d026b32cc09accb1026b2fb409acbef026b) (ReplayFast.packedGroup 6 0x3c7c2164349869211e2198c33108f90af615e83ca854b0a9425b434986ca0d22198c35906950af615e8330854b0a941a6436586ca3b921acc3591dc50af615e8ee0854b0a9476f436588620d921acc42f06cd0af615e8358854b0a941b544319d821202217cebf09090af675e842e854b3aec25c41e59c0e0792151c49708d90a7e24c8490852f126c2494293898212f213cc4c3057909c625d82719b9e12fa12ccda70989074e0e9846e84af0a942564255854612ba129c29f09b1094614b84dc849f10c4127cd3b052507fe65a827881ff322c13840d981fe03620fdc1fb04b103fe07f81fe83f7093c12b40ff81fe07ea127c255049f300c127c253049f2f1c128424b849e092e1258b9e85830b04568432d800e0cb21e8c99307a10ece1d98ad688c7100423142278b5e089a115c5a70455081629482048a47213456b40cb8006032a02bc1c300ad098e1318ad28a43212c56b451f909e2b5a28ec84915ad0c9e1938adc8a372ab4573451795562b9a28ac68b159d07360e68ad08a271f6456945118fc22b4a287c7df15a514363438ace8a17231c56f4509800a24ba283c8c115bd141600489b2826f039409b450383c625f20e7c88f15b905560e78154871b076c1c64501918a2b7a27fc89515b913f6003896c8483171c56541c985a2090205bc1c9016d13ee3938ad089f31c8c56844f78e522b4227ac72115a113ce3928ad089e31a2456744ef8d0a2b3a276c68d159d043e0878acc807300e456541a18392186a06dc1a101b513ae10d84eb842e13ae0ef84eb83ae13ae04381be89cb16a4272c357099901c60388acc89c72854271c98914b9138645f8ade81e72644079c9870381038e07180f381e606d221dc1d912050ebe4f883af93de2baa06dc17901b5051e568814785ca1c9a097c685025f0ebc097c12f028f051c21d44df95c20f0a015c02b179110c62188d6489bb10c46b344d9886235a2269cdbd1b81133e6de8dc2898b36f46df44c39bca37a2260cde51bd512fe6f28de6857b0af46fc44bd857a37ea25dc2bd1bed10be2178ec8897310bc76343cb87963be225bc3cb1ded10b62168f28896b10b4795442b88563cf2259c42b1e7d10a62148f46896310a47a44415882a3dd2212c4251ef9109e2138f8c895f10c46b544ad886235b2251cdbd1b8912866de8dc6893f36f46e4449b9bca37b224ccde51bdd125e6f28df089270af46fe4491857a37fa242c42f1d9512062178ecc88fb0f2c77d447987963bf223ac42d1e5911ce2158f4088e310a47a5446f886235ba236c2bd1c0111ae2138f8e803b00746734467882a3dda232c4251efd004e0098d0288c31e1c230c789099911662dc84598b6e2baa223cab7088d115e35f8aca889f2b9c227c13b089f04fc558444d8d9a113635c81c087430e84570444784da111e132844795a6111e5128214888b2b44222c723088b034439043a187422b32221cad108872654220c78d0e4110fe5128a5c887b28945734433927610ca21dc0c3037910e634284398d1210e60a68340886f265421bc99d099910d603081b48867271c54542c18e420b0639482c1930a036e06d81c084c30994569424d8f3a1f02102c2d1156907e63cd87c083e7194c0f9c65b0379071636081c58d6a0e22080c2c1020320a456940fd85ca1f7a04ccc5f18c9004e009801d81fa0076566801d83e60076099801d81b200760ff801d83f6007607f801d813200760e2801d805600765e4801d9786007600e810199820406658810184b604060808c4483e707cc0fcc13503f3317c63241f3803a07ce66181f384ee07ce66081f3840a3252015c02b03e707cc0fcc24b03f32e2c0fccb8903f309340fccb9b03f32be45ce401d83f2007600e826184ba0986637826198da09861308433990e10ce5938c8888633584218c2371ac50af621882bd95ae0af66fa82bd857a37ca218cdf508630edc6f9442f9d8610be0ec8ec487972b841e5c42f07972b3c1e5cef5079510be77a832a885b3c94216c0071e4d10ae79d842b88023ce2214cf43085300247a244279f16109e2948f88884b3de4212c2d11ef50f3e56883cf93320f3a211c5e308471afc3904421944a2b9a20fce2b083f216471640ed9c8603b672280ed90ee03b64358aea81cf039c076c0ed15d1107635d872085eb19cc17ac67507a901ae569806b80da01ae035826282d72b5c0b5c16b05e9106e3ee8ad288330bd456b4417800a06f2124c7a10493092456944159ee2105650c8f72877b099c566419b8f360ef20cbc19b032f065c5744413833a104e0d581be882312440df440f84721036245821e87df0fbc573408b89a2022e04584cc880b33b4202c6e519dd100e3708aea87830f0410f440188c210064cd8adc87ff2b7c1ffc8c307ff2df446043fd8b8a2b2a1f8c2b507e30af41f8cae707e32b4c1f7ca2507bd0fae4ca8ad087d328ec1ef42bb864e0aee57d82ba87cb071404c43df95662b9a18cce2b0633219471643139c860c4e722831386260c6618c8ae887af0f5c1ea43d984320f6659b822084772ad45734237847608de11b8ad687af2b7c1ebcb6d11910f564618ade87a3266c1e8c99907a30b5c56843b785920eda1e7cad1079f1af41e7c5e30e410f3626883cd899a0f3604e83cd811606fa1e0cb0104350dde35f8376877b2b4c1dec80d0fbd))) (q (q (ReplayFast.packedGroup 6 0x1b6c20140bb8176106a2c8cad30b2328b42c8c1430a250e1636d83858dc20e122c7c20b073516363a2858d8e7e070215dc2bb15b905ce27a8173888a05ca276cacf09db17fc276c4ed0b1b19442c6c65903790bce17982be85af16a416bc45f05af0d7416b458b9786162e0388bc48b1335c42c4c2491ae5161e24585858b5216161ae808a8b073d642c1c20b1ead160673985819ce216062b9858191362baa1becf5906fb0df47ab457f90422b9a0d2ccef034b0694676457d965a07322bdc1b1076115e60ea83868aef26642bbc559086d15d650a8575931e295208dcc6f0237046c63645739ce615ce4538e708ae32b9c2b8cac70ae328942b8c39b0ae327f452e417382e60e22068c0d301a3034428742eb817e0baa2b7c0dd0a2515b6512841a8a8b02542a2456b8f1a2b422b4c5470459159e50a8567931a159e42a84fc8ac7236c57543e993fa0fa2120c86504811586224856188a206fa2afc9b70381157677f855d80423c022adcf590ab70e1c7ab455986ba2b72010c9490041155e7ac855793ce3d5a2aac2ff068d01160228555807e098a1f6ca2107db260c52b4021928a06f2007c021001f003c57443e787ce0fb61f68ae88a9f39cc2a7c8a11ce114b672a852d9ca214b6295852c8a9b25fc2a6ca2114b915261ae854988be1332296ce690a5b3994296ce7f0a5b39ec296c4ad0a5b128c296ceb50a5b3acc296c52d0a9312ec2a4cf170965151e40d8ae68a0b0ee428245458ebe085a2a1c81f15cd14fe573853f87120f7a29ecad30a7b144c29eca2515cd14ee285853b8306138224fc60115d50a9e1538eae88db397c73c44659cbe39d2218ce311c8d09e67188e4c83cb09e40f2427184e207921b5cd8f08d909661b58258885f363c12c425184a235da127c24f1aed10566858d2484e709cc69543e59a1634aa0ffccdf19e507ee66f8cf883cf07ec0ff40ff893e03fe07f81e783ce09e613c83cb88ca0dae218836b885e0946128827b882a09ce1f280d9879603661b580d984f603660998272805700ac06c425b8056096a04cc02b013114ce0158532893f00ac24f40ff805603fa0f3c02b03cd09e6015827888cb00ac2324431805610c2217c02b085d09460158250882b00ac20a43e580560f921e5c02b07950dae015836a84f700ac13d4273805609ca1b2c02b06c904ce01581328a7320bc51b4537905e277229ac951129d12ae4fb85ee895329e436843f794f2276a1fac3f707e911a62558468861f12ac25441958956065209ac4ab061d026604c81348a67026463b425b84b614ca1b2c36518e5036606c8c728a67036463c413381b204ca25bc4b71f2d11ae2358f948a6312dc7ca41ef9ec207ba297cf5f03dd12d67b084b4897b3d7c25a435586aa3d52259c4b31ea90d261a484bc896312c425e452d86923c2a000ce85000112be74284ae8a573a0c25744dd9cb239b226cce571cd9134e72c8e6e8017002c720449b801638fa23ec49b1c7d0a8e23e82a288f311e4151449388fa124a267c479092513166c38d9e8987361c6d041d39a6a074a216cd3703a50d9e69b842c8027004c68e42778026346a12ec25d04ed04d609a836686cb0d9463140d981b2318a260cf991f3d092e5cd824a897f2e74125435997360d6225ccb9d06b10d361a68f5286970d2c7a84331866212e225ec3311e1912ee1988f06857b0af478244b9857a3c22152c2a51e05036606c8c4a8133036404c436581b20d92235cf8708d512de7c2846a884f3e0c21341ef9ed207ba25acf6703dd07c67b281f086ab3c741aa44b39e360d521a4ceb9069112c675b834880033a6c00044af9d320002158ce97056112b674a82b0855b3a4c15644a39d220ab2155ce8f0555128674682aa854f3a2c153449f893e392207fc0ff1c65127e07f8e2e8017386c005449b9c32002a0f6ce1703d9126670a81ec83d7384c0f544979c2207aa0f4ce0d03d1079e24b81e683cb38240f340ff81fe079224bc0ff1c150a8e6f182a289273784151429f9bbe0a7a248cddd053d0a5e6ed8296890b376414b42939bae0a4a240cdd5052509e6240827884e3374413c40ff81fe09c2240c0ff1ba511f66dd849e88f336e424f44759b6e1282239cdb5094111c66d984a288df36c4251446d9b5e133a233cdad099d119623284d284b336a426940ff81fe0962232cdab01ff03fc6c644319b2203fe07f8d74885f03fc6bc41d39a9a074a216cd4f03a5095e6a582568857352412b42559a8e0952214cd4504a9094e6a18252884b35041294251884a0942127cd3d04a103fe07f824e884b34fc07fc0ff1a45105669380ff81fe34221f2cd0d01ff03fc67843cb99ea03fe07f8cdc86d703fc6704291997e0a421b4ccbd05210a2665d828884f70da413d41ff996e09ea07fc0ff03fd0da607f8cb884ef325c13b4367992a09da13acc9104e909ce1b3827283f7323413940ff83f603fa1b3cc8f03f707ec638413383f631d204cc1330131096e12d809883f731840fdc1fb18910d960fd8c4c805700ac1f242b39f460aca1adcfa50565092e5c4824a86b32e2c12541ef83de11920f8c1f1084907be0f7846683e307c420a435586aa11c21a6c34d09610d2e1a5842886ab0d54239434d869a12ca1a5c34b08550d561ac835a869b0d341b4434b86960d521accf2308e90d3679084b48697) (ReplayFast.packedGroup 6 0x1a4e0c38aca883f0be420fc41f15bd11862ac8ae086c33ab41b0c3611d55090e266824388c2090e1218ad68d23266452a468f95322b9a346c81b0a410bf6049821c828b051417ec2fd0a211a2e1d0868b873e2952344ce5b0d13181c21846879d6612ca2b7cad30adf28942b7c56f07b517462e88ad28d0b1004342c45d14ad1a0e158868389661a0e759868189461a0615686818be639da33fc35d03f919f659a876287930f8c1e4456d81ba07021edc56d15a50f261ed83c980420f2600181b486930f241a4c3c706930f0c1a4cacf06932b7c1a4c6050a750c2656f830990ae0c2201fc03f036905162878145828a1442152c349054b3c44152cf63054b2b9c152c4c1054b0a94298412598de04966368124825331bc094c12918d919ee78a8679869a3d6a00dcacb003712fc00dc01b097119de622867781ca311a338c2890cb119ae6e687f88cd33484334c7351a3d12ce75a84b3869212ce25d84b28cc7198c722466784ca199e2c98ad28cc721d47214661870e08ea183c6c9060f18cc3dc42f9860e0be617c8aca89673c5c259465f99de197e2d08cec8cbb0e1c28b46279e2e17c625a85f19e2a0d32201cadf0807100c2f8c5ef0be317fc1ff45ef8db617be37085ef87720b922f4c9910bd3286c27e458b913a1422085c10b0a2d0f2e2bd8cec854b0a941e5c3cb0b173c5c2c5c4bd0b1712d42c5c34d0b173d642c5cf150b172a442c5cf010579139617284f28823206c569439588fe1042024c3950093086c024c0490c29122624484e48a5b2b34296c39d0a5b019c087445d8efe117622e8ad0879717bc1e5c5e90c4d01ce03985f0866317a4198c5ef0a590a962f78330852317bc15240ff8b1603fe03980fe84f7162c13dc0730795074e03981d38b1609ea06cc58b01b301cc06c409981320a42009c01303a510b6009842c86cf004c1b3402b80e600aa12dc07304b50d960398364826701cc099427380e609ce2c5827283f7162c0fd436981320da2299c0730a6512c62f784b0869317bc1a443558bd20d520ffc58b03fd12ce2f484b2869b17a41a6434b8bd20d2a25dc5ef09750af62f782bc84b3162c12cc07304b1079603981e58b160792128c07304a3162c12846598b16338a32bc58b19c9007600e8d008cab007467f444395a2110e35f84428ca71e6c1b846158c2a1332038c47700e314942b2406980d201c60388ad08ca32b9c328c81b0ca32b4c16c464f95a6193e51282c28c9b01a4326c06509f1190e470864391ca133231fca2515cd18f644f863d912e2baa31dcae70c77289428d46398d76064231ac26b159918b604a862d8c16085a315c065159918a6180862990b22b722aace730aab2294738418988a615520c0c181031306240df427790a610ea12ec4a104bb0aac100c5f308c9004e00e801384ee004e68380139a0a004e009820199da08065978cee813301cc04cc09904033224100cc870403080412e45f39d0e17ce2f98e888bdf3b6c2f7c3a11db917a67a785e9891a3d3200ec01d0b1733642c5c18b19b501ce5e2807380e6162e56e858b8b1617a656885e98bd22f0a039cbc500e72b34039c0731785004e67f801284bb14cc12e42f985f217be2f78adc8c4f0cc4313c3550c4f3c4478b46258a52159217bce2b05ef0c04716403985ee00e2311c20f09f518865128ae6813f022c04fc09f09a1116e22d861f86ba133230ec4d10c3b2d2426a461b8b42143a30cca5d0c332dfc52d42ef9456295a0a5c14b05df2a5c177ca9f05dd185e04584ea8bab2b442eac5d509f51856045861589a21856228809e8b8b35ec2e24139868204e61a9813982721ee2306c60d15a1184e25e86119eb218462bc8f568c1f03840da460d8d76175a2bcc579041518260fa8d388c0f3914303cb451c850c1e7158307860e38b2301c6b50f8117ee63785fb824231b22fcca1306ed17c629985f198de17c663685f18cbe17c22fbcc6f0bef197463645f59af6364a2e3ccef0b8f171c67640f5988a03d607a8c468be3317c2f8c25b0be317c462245f39ce617ce5a58e708be3317c2f8cacd0be3096c2f8c5330be3311c2f8cc6d0be304a409b45ef9c5617be42d8e2c8bdb2b7c2f6cacb0bdb219411745db99de176e1078cec8bb3055457443179c8a0c5e18b8e428baf2b442ebc1470baf0b942eacb7109ed16ee7258e60826f18f409b435986b216ee2dd824a813f027c0df45d38d82174e35a81c088af2b4422bc06908af019c22bc45709e91746512850e8b9f31142e7c63d188d170e32f85c2878b0cac1e2c93d078b2b3c1e2cae1078b0f1456f45cd944a29722e4c5830979171e10785c7801215ea2e2cd930b8b38d42e2c4670b8b12040f445c3824a170e32a85c383b606f22dfc97f0b7f28ac52e45bd81ee06d21b7c36f0b7b0e742dec5b514ad16e609282988b6f0b942dbca2b0a1d16d64cc8adc8203040457344178c8e105e20b81b48b431bdc2d045b3836e015a29ccad10a730b942ce41c9905a072629c81c885d7053417545a79dfe169e78085a787b6169e1f181b48b431bbc0e0459f8cbe167e32a81bc8b3b2b442cec4fb0b3b2da427c40c18a260306060850e8b3712f429845998c9e166632c8aea85f338ac17cc2f91c59165e690859783c2347a2cacb1f083115664cc85588b271e742c9c6b50f7d02ee05e80ba8807)) (q (ReplayFast.packedGroup 6 0x100e1e384038656031e2f480c795be031e28680c791b6031e4df80c7818e100a234cabd15cd118e52c8620879b0b4c1e6c6cd079b0dec1e6c6d1079b09b41e6c26b079b19741e6c377079b08a41e6c0d5079b18dc020420b89a2082e2b2820b8c4a082e1e6820b8a2e082e0038386808316bc020c3bf0083137c020cadf00831e74020c7a100831e7c020c79b008308e4020c48b0083022c020c4d100832b9c020ca25008308e4020cacb00830594020c1fd00832af4020cab700830084020c41900830404020c4630083145c020c3870083001c020c9d3008313f4020c5670083082c020c86300832b74020c1850083019c020c52d008300f4020c04100e9118e29484638c4a118e0428463858e118e1198463852a118e2738463807e118e23484638a5a118a32ec1650cbb16bc32ec2d30cbb07f432ec6d10cbb1e7432ec79f0cbb286432eca130cbb285c32eca150cbb1ed432eca390cbb17a432ec8430cbb08e432ec48b0cbb2b9c32ec4190cbb189432ec4d10cbb008432ec1010cb91b4e43685028da32b3c1e346cd85a61b3620086cd932a0dea363c4fb0d8f03743e046c3942a13f22c8c78d10a103062c880c1818206f235ec2650d7b28b456946b791c21ade56f86b787862b82358c06915991aae4c986ab932a1aae56e86ab80de2b42350ce4b0d43128c350ce671cf5188e3118ad0887f2aec21f443d856a10f621e8ad28d2b170c14a438180d20e06032838189fe0e0656583818d920e0232cc9d30acd195e2d485768ca30574328c165057d18ae3168ade8bbf2b841da440d846e10363bf840c80f32b841e3406d8916187201fc079007f01b401f456394ba158e3e984fa85e70574179c23705e510ee573843b8a5210ee569843b8a8e10ee512843b873610ee327843b94ba10ee4f482da8357038c0d5c43b0355104e5128413957a296a164c2c908272b4c209c82915cd0e9603283a5874a0fa2004c00908250b9e1738563846e158e328822c89ff18cc27fc62b1595073e5168a5681632b74058c8570163073c058c4ff016302c42b1c5df0ac519563bf822c893f17fc24f464795ce191e18f8647970a145a1e9c17d07a705fc28b432b86560f4e1e98ace801300242d0413d812a04f230dc61b15a504f6195813d827a13ba2f4c32b0bd30b3c2f4c3c709dd17964e685d187862b7a2dace5d0b6b181c72d457d90ca2b2a0aec15d159915160d983fe896b2b4c25ac647083506ae0da81ab81c606ae07b83da834706ac0d1c1a30ba1129e080841888af1ab456e443b81ca0f6a1f4c06507d3019c1f4c34d07d316d4568434d80ca0d3603484f486970d2c1f441ef869a07ba216c34d09690fa61a68f5c803b007468c4369803a345a1b0c6551a2d026604c865682cf0da432b4137988a04de623813781ea04de09b8ad282bb05740b3cacf02cf1a840b3c16715ad0d661da8ae0861f29241f4412f825e2b3a144c695159d08be037845683ef1b042f441d98afa2b420cac18b0a89064e1ac8aca809b2b7c026c939009b01340c9cadd0327214c0c9c91b010f18dc043ca1708750136043804d809a064e5708193873a2b32043c5ab15ad0136358804d9f0201360ec804d823a0136091804d9c0a013656b804d855201360c5804d9d0e0136159804d959a013662f804d84d6013658f804d84ca0136568804d9a0a0136658804d95a601366d1804d9b1601361b4804d880a0136039804d8b12013631b804d8d56013650b804d8cae013632a804d83f201367c8804d95c20136114804d99f6013668b804d9b9a0136356804d9a720136689804d885a01362cb804d9a660136696804d898a0136215804d88520136267804d9b0601366bf804d9b3601366cb804d88e60136237804d89220136242804d8932013624b804d8016013671e804d95ce0136186804d944a0136098804d860a013652e804d9c5a013672e804d9576013671b804d89ba0136113804d9caa013611c804d891601361b0804d86ba0136043804d88960136734804d8c3a013620c804d876a01360fe804d878e0136275804d895e013602681938572064e6438193812a064e580819384ea064e1fe81939596064e14481938bca064e32c819399ee064e68781939a52064e21281939af6064e6c9819388ce064e240819383d2064e71a81939ca2064e73281939d02064e25681939d6a064e0c98195846606562b28195879a06561418195809606566368195849606561b2819583ce06560ff8195882a06561278195885e0656138819584f2065673081959cfa065625181959d66065615281959d620656250819588da065607f81958cee07da0c9c05103272b9c0c9c4e7032713a40c9c195032704d40c9c30f03270fd40c9c193045f08bc253c083094f0ca4253c4a70d6f018435bca9107e51ace124829a8d632b5c358c26d15991a1e25186868d5f14942b246ad88021ab64ca82268abf270c2af46ab83161aae31b86ab943a1ee2344ce610d13398c344c6891cb91aa67c086a994261aa67c885308d4f0ed4353c3bf01c51a9656b86a58f1a1a9655f85228d472b5c351c78d0d472b1c291469b91c20c2209fc13f14b91a6656b8699957a0eca2e2cacb0b8b18cc2e2c5e3070116c621285b18b8a0cc222dc5b108b51a5e34b8ad68bd3273c2f4c8550bd11a5e3c682be8d2b18cc34ac60509dd) (ReplayFast.packedGroup 6 0x12040f5ce6903d707a40f5c4af03d72b340f5cc5f03d738d40f5c36503d739440f5c1e703d739940f5c1ff03d73a040f5c41503d712b40f5c24f03d73ad40f5c42f03d709c40f5c27903d739840f5ce7d03d7128c0f5ceb303d70a940f5ceb103d712840f5ce7703d711b40f5c54f03d704dc07f40198316006635d82ca80272b34009c23900270064009c4df0027004c56f409f8f3e1ef200ccacf00332b841e3401384d6004e568801386ee004e56580138cce004e2d880139332004e132801395a6004e5738013944a004e2238013861a004e52e80139232004e48d80139576004e57080138026006626f80198d7600663058019880600661a980198f7e00662b380199266006600c809f87fe027e270809f913a027e44183cc8027122c009c0130781021650c808594261592009c013010b021404fcadf013f2b8404fc3c7013f2b3c04fcacd011f2b2c047c26b011f118c568408587862b82009c013010b024c042c48f010b0d5c57040139a72004e2cb80138026021624580859ec602167c88085856602162d880859f02021620f808595be02167438085881602162008085959a02161358085963e0216132808595a2021668280859962021656980859b4602166c5808582ce021620280858b120216262808586d2021667d80859a62021668980858856021669680859b06021621480859b3602166bf808588e602166cb8085854602162378085853e021624d8085810a023e50c808f942a023e2b2808f8c4a023e195808f95ce023e260808f84fe023e145808f851e023e21d808f944a023e298808f8832023e570808f98da023e6e6808f9eae023e036808f89a2023e25e808f8a8e023e1cd808f957a023e1e3808f8a66023e242808f9cb6023e169808f87f6023e327808f94ae023e643808f9e22023e13a808f83da023e77f808f9232023e338808f9c76023e67b808f89ba023e687808f9a52023e212808f9af6023e6c9808f88ce023e240808f83d6023e71b808f820a023e257808f811e027e275809f812a027e04c809f85d2027e3da809f8f66027e097809f907e051a04cc17d013313941ea408f8166023e0f1808f811e02660e080999c8602662aa80999c9e026673f80999cca026625680999cf61a1a042cad3010b1004042c48b010b16c4042c099010b021457040998aca0266573809984fe026651280998832026655e8a5c810b2b4c042c401010b075c042c597010b122c042cf91010b16c4042c08501330b1c04cc09f0133112c04cc5c50133396c04ccf1101332b9c04cca250133297404ccabd0133106404cc27d01330f1c04ccc6d01330fec04ccacf0133321c04cc53301333bfc04cc2750131102e245840b89aa102e1bd840b83ae102e2cb840b9f22102e69c840b8b62102e570840b9e22102e30f840b9cb6102e20585d79432175e56685d784d6175e58f85d784ca175e56885d79a0a175e56985d79332175e2e285d7878e175e1fd85d7959e175e64385d79dfe175e03985d784ea175e57380998b62026648c80998b1202665698099880a02664cc80999b1602666d180999d0e026656f80999ec602667c08099883e0266512809994ba026655e8099818e026620c8099850202666e680998bae026604c86078a9e181e2aa8607860a181e3cf860785d2181e360860786821eea2ebc3610baf001c2c1443b963e10ee294843b84fe10ee21d84188b8b0c34573440b8916102e2d8840b8aca102e312840b8816171613f85c588321716566843b95ce10ee55e843b84d610ee132843b95a210ee569843b887617161cd85c5944a17162a385c5942a17164f485c58722171616181c08b6309b456644fd94f61892272c1ad09cb067c1ef448f8472123e245848f8c2e0dea024c0930091093635a824c86c33d641b0c55b06c32a3c1b0ca9305850126247804986ae012204cc0b3013302641b0ccfb06c3344c1b0cd2d06c310a41b0cd7f06c3365c1b0c46f06c312141b0ce0506c3125c1b0ce3706c30d84272cd3309cb10ac272cd8309cb366c272c36709cb1314272c47309cb0a8c272c49109cb126c272c1ed09cb38ec272c4dd09cb0acc272ccb109cb19c4272ccf709cb1304272cd0f09cb14c4272cd2909cb16c425e44a78782129e13f841888ef2b2c231c6bf0b89100e4df84038eba100e4e985d6879b2b441e6c0f309c90db612a820b8b2e34a2082ce55020b39a4082ce6b020b396c082c6071c9d03266cb846e818f20ec25340b9897602e615e80b99e2e19ea041c4770107120c0df407d810601f603e80b9898202e629880b98b0612f2059cead01670b4c755401985a6006636880198f3a00663d080198d9a0066136801984d6006613280198b5e00660b2801986da00661e68019820a00661d08019873200661ce80198212006656e801988c6006650c80199426006650b8019859e00663da80199472006623480198166006605c8019846e006620c8019820200665738019818e006627980198a2600660518019910200662f18019959600661958019878e00661e18019876a00662f480198a1a006656f80198676006606480198b860066175801991b6006657580198196006605780198032082e283820b891a082a063ca15018f0b94063c32b018f0f1c063c3c3018d02ce50a80b389ea02ce27d80b3828e02ce05984038786)))) (q (q (q (ReplayFast.packedGroup 6 0x39dc250c6810943128432cc40b0cb3118c05c46458b522b8219ac33515ad07a672a81e983d21916269865882fb05f4322c17f073519061f681c08ac71bd42b1c56315a5125e50987b8891f13742b4436d8922126213ac28d1b99012e299804b84ea012e025836d99ee0db60fd836d99da0db60f3836d84be0db2212c6f10901107e2aa833083ff00740ffc42b03ff10ec0ffcd9b03ff08ac0ffc47303ff0a8c0ffc47d03ff0f2c0ffc53303ff09d40ffc04b03ff33dc0ffcd1503ff34b40ffc42903ff11040ffcd9703ff11bc0ffc48503ff125c0ffc41f03ff39540ffc4d303ff343c0ffcd2903ff10940ffc4b303ff364c0ffc46703ff12040ffc1e903ff123c0ffce5103ff0cc40ffce6b03ff19c40ffc27103ff10bc0ffc24f03ff10540ffc1ff0c83079c320c02b0c833114320cc470c831904322c6450b011b7e01586de8d0f26ec343c9cf0381096603482598bc60c920c9c331032712f40c9cf59032712f40c9cf570327156c0c9c9e90327064c12cc5db04b30964343c1e50d0f0a4c343c1e90d0f123c343ce510d0f09e4343ce650d0f398434345f1857a17c20c4c18f03111be603486f48dbb079c36e41c9839220aa37bc4ad0def0ac437bc5f31cf500e603380388deb2b3437acb1b021d1bce13a804a85df260c17745f58bea07fa378c4670ddf34a4377c6171b25105e6228417988e105e07b84168ddb2b5c376c81b0a410fde1fb87968dd7289430c46e5946606f22e7c2490f7d105e6228417988e105e2e784178cee105a36fc1e70dbd15162a287628daf1b5c13846df84e21b760ff86d7803210ba368c5f70055128e251840a8d9b079c0ff46cb84d22b3232cc48f0cb3394432c46ad894a3d62350c63d07fd1a2614c8689848e06d2343ce7d0d0f39dc343c4a30d0f1284343c40b0d0f118c313c4bb0c4f0af4313468383d21a0e24786839ca219c233dc4b30cf7094c33dc597082919667358670802f1b2c32c40119596004625c8011897e00460088017802e2ba2338c2790ce3399c338c2a70ccf3a04333c0010549147e5bd851e84470b1c111465d8ab612f231ac4a108c51886242858d892e107a17bcd2105ef163468f40ed95ba03b672d80ed81da0bde73282f68c2f10942594607890a181e2408589892e16260f48589883e16222fac02b03cd175e0f4848e8b8b390c2e2c01519d9086e163821b843617160c283d884370b1c10dc1bf043711ec10d4589891e0cc22b4c3e50ad310942b4c4b30ad3364c2b4c4670ad30a5c2b4c4970ad3107c2b4c3310ad3123c2b4c1e9098b0a4c262c42f098b165c00cc415049d004e0098018854f004c344404b809619c207fc58901ff012c07fc01301fd09ee2c4827b809609ea0e9c04b03a5036602580d884e7012c13940b381660a9a0f3c04b03cd126e009849a8863004c21844b1816612c213cc01304f1096602582598b1209620f2c58903cb012c0f2447d802611f2128c04b04a31624128424f8b12093a115c22b098b162426244c38b12130e11584c2896716246bd448f802638d2231c0b31d61007600e8d30813b027467e4447803a34ca220c5891afd10ee2c48d82883f004c71b441d802638ea205c0b31d65100e0598eb48797027467d43c794321efa170ce6505c3392c170ce8105c10db6622802a86d3107456843678ad22b5a198c0b306633954198ce51066339ac198ce7f066312b4198c001066312cc198c33106cf3acc1b3c5b50d410c662208ad0860f0b8c0de42fd988a0bf658e8c4685f30f2c67742f79c960b8673082a581660a9212ec46d04b90a9673e868281fb03f4569422b803a08ae2cb822a803b027400ec01d054b33ec152c2a505c32b4c170c36905c3069468242a5813a0a9600e82a599f60a961b4827d880a341a009c41f00272b74009c2f90027004c56f422b9a620d9a0f5ca150f71059e0c5816785fa059e04981679666064204ec167009732cc025c15d1961010635d830a803302cc00cc5890033362c00ccd290033095400ccd7f0033365c00cc46f0033121400cc497003338dc00cc331003338d400cc1e90033120400cc4150033119c00cc2530be9002e0058ae080270c64009c2f71595002e11c800b8016004e55e8ae68017002c009c41900272c7c566400b8026002e56e800b8c6a002e568800b8d5a002e682800b8a96002e7c8800b85c2002e59d800b95a6002e6d1800b880a002e573800b9576002e115800b844e002e2c3800b86ba002e186800b88a6002e1d0800b89be002e1ac800b878e002e567800b990e002e142800b84fe002e141800b8032002e0058041860e01061148041959a01063df804181aa010631b8040801702cc005cadd0017161c005c2270017114c005ce5d00173734005cd8b00171624005ccb10017059c005c369001733ec005cd13001734cc005c597001734b4005c2570017360c005cd9b001711cc005c49100170d9c005c4c50017133c005ce0500171264005c00b009731b4025c533009709d4025c671009733dc025cd0f00970db4025cd7f0097365c025c46f00971214025c497009738f4025c4dd009734a4025ce8700972b7c025c61d00970274025c1bf009708ac025cf8100970acc025cd390097129c025c21f00971094025cacb0097012c0f5cd7b03d70c640f5c24b03d7364c0f5ce3703d7119c0f5ce5503d7) (ReplayFast.packedGroup 6 0x2ae28780ab81560f6a399c4050e673414170473198de1cc62cf8c6c8e5f096c397c6f30e5f33dc397cd0f0e5f34a42cb46ef852e1bbe23386ef8b2e1bba333ce530ccf392c333ce690ccd16260fd858984b61626379858999ee162668785899a5e162612b85899b361626239858984aa16266cb858988de162614f85898932162630b85899b2616262338589852e16260b18588843b2ccc10e472d9cce1cb6732872d8b6a392a36fc4a10a5d1b5e15482ca8da3024c1d146818d022b9a121c78704851a4e31686938c0a1a4a13bca1704ed0a9629982a58de60a961e582a59a5a0a9621482a599ee0a9668782a59a520a9630b82a59b320a9623782a588e20a966d182a59b2a0a9612782a581ea0a9233bc453058d040e62281038cee040e08180748a2302f4288c12d0a23048c288c5110da30514368c0bf0a1902f605e86d181861432341c1e1078110b66e6842d8b2e1b5a0e4c27103930a4c3414177857a05de78a8177885a05de0f781779ec605de2ab8678820f041c0bbc1770391176e56785db8b32176a230c68105c110de52a843788c210da170c25b05c31bcc170c3cb05c334b4170c42905c3365c170c46f05c31214170c58d05c333dc170cd0f05c334a4170c61705c3364c170c46705c31204170c5d705c33944170c01d05c3366c170c47305c31244170c49905c308ac170c49305c311f4170ce5505c3134c170c4b305c30004170c2e10da319c4368c1250dbd197e08e865f8a9e197e34083308c03170c63645e78916116a03fc45100ff01fc2b041638902058e26281639b9a058e36886cc82af058c0abc15715d1176e24f84f08363197c0d8c5db03632b4c0d8c1a515a106760ce81b183622b420d0c78b0343179c0d0c8e3034318040d042fd85fa00aa259ce550965147656b851d8d3a1476410851c8d371a6c56f472b84ca1cae0208ad2856711f4159456b95a215ae50a856b85b6051a208c269082310442b5c26f0ad715ac11647298efe1ca61a787298b6e1ca61338ad28e4f0fa437a435b87420d6e1cf835b873a0d6a384ca1714bd0c1e57383078f3a0c1e3cf830787120c1a0c0c181059517d650c87b88a3f147c15f45bb8a520fba283ca190e1108860ee8220854b17d420a41058ab6041625e8105820a0a9672882a59cca0a9674082a580020a9620f82a5854a141e33185ba86030ffc180c3010a0d1c960c587b88e471f246d146318f3e18c631887c0841f083c279472180c602da10dc18f04350c061808adc8be7119c2f9c36b0be736942f9c24f0be710142f946dd87421b761cf821086cb00741b2cd9b06cb11cc1b2c49106cb0f2c1b2cd2d06cb10a41b2cd9706cb11bc1b2c48506cb07b41b2c22b06cb133c1b2c49b06cb16341b2ce5506cb134c1b2c1e706cb343c1b2cd2906cb185c1b2cd9306cb119c1b2c48106cb175c1b2ce5106cb0cc41b2ce6b06cb19c41b2c55506cb09c41b2c65f0db9097e115825f899e097e23e825f8a66097e025825f8de6097e04e825f9a1e097e201825f9a5e097e6cd825f8852097e239825f9b2e097e248825f88de097e24c825f890a097e2c6825f9caa097e269825f86ca097e694825f8c2e097e6c9825f88ce097e240825f8bae097e728825f9cd6097e338825f84e2097e217825f849e097e20a825f8d9a097e06c825f99da097e12f8c44869f09bc56840bb81760d3a38ec7b30e3b1c0c28746038f46180a38dc77b0e351ae63ce86b98d721f02243c217090f121c2054185830a1c760c781be8e37203c11647178d6a1b1a38aceff0e2b0f9c780419b83362b4a18ccad106331afc18cc5e3063103a61338ad081bf037c074c0e903691c263cd87bc8e0b28b4382c79f03791bae11a8ad08a032164280431995a20c664cb83188d2301f40df45738b36130223dcadd08f7041423dc00108f7396c23dce5108f70cc423dce6508f715cc23dce8101d901fe03f847a8be30f2411d45bd903615ba2dbcabd0dd5123e563839685671264247407d80fa0aca260c4c1056512c61e481fc88f711ec165446390b213821adc69115b90ace159835b8b5a0d6a223cd2d04ad110667b809c88772b4c21dc1610b6d10ae4df842b93a60b921ebc4e507ad1076622841d988e107633b85bc854f1284153c1f1054f109c25b427984f20a9a155c78d057d080631a820184020aaa205c2c707b10a4631a82918be214c201cc039159502ce059829086ab12c41aa42ab8556118a12bc44704ad007600e842a8807111c215409d813a34521e5c09d1a2507ee1e58d1283cf079c0fd42b18562100a156c2ad081507b60f6841c84af095c21d442b885610ea12ac255088110a62148440801716b400546558caa2b5a1b9c18b06e51b3e0c586ce8e0308dc3ca46f7891a27620c4c4870311031e2d680c68467286411942e195ba0b8672e82e1862e0b82378cd930de3343c37841939caa064e73481939ca2064e73281939d02064e37b81938806064a340ceff0d030f2478044b39cd212ce0828e5c84a7094c259441f8ab6107e0e0841f883e12f2256c4ad0805126624c841c8ccf3984333465983e2196673e825d8d02097612e86588dff0b4c19245f38d9a10521b2cc5f06c90db61b6841c895f1aec3dc4001895e000600085f38be639fa122c24504c51bc66948616894309e4250c2a70943399c250ce7d0943)) (q (ReplayFast.packedGroup 6 0x284c178cae705e32b34178cac305e30994178cad305e32894178ca5d05e30bc417cc2f906072894181c2ed06072b0c181c5b706072974181cadd06071004181453b843a085a28fc0610651146e1df851b876a06d228cc73315a1140668785019a2214066838501880a1b3213dc23900d9072600e81c98a66072637981c9805607260f381c9813a072669681c9885207266ce81c981b2072668881c99a52072630b81c99b32072623a81c98922072624c81c98986072624981c988fa072620a81c9849e07266ca81c988e2072624281c98b1a072672a81c989a6072625981c985d607260e4827b81b209ee20a827b849e09ee217827b84f614062028da489fb2aec2a6414b8266052e366814b882a052e127814b885e052a0f2c18b03cb061c0f2c1e5159504fe09f8a54896b01e425ac5f9159d1226277832a890f28643de44838a5214fa0bac4f502eb13dc0bac1750ad9117656b845d80120ce2109ca15042511360e0844d889a07aa174ca1505d32b44174cad305d3051c174ca3b05d102fe20d80bf817e11761828a5687ef28141fbc17d07ef1c041fbc3f70ded0676676819d833a33ba0afc15f08bb05bc0d8416182b205860b081b088b339443964397872e11661778459942a07021edcabf07b50d0e1a18ad68237047408d444184ce2b3221dcacd087701a42f544118e5e16221f5c9f108b1041e55181068437086c24343db84da10421dcc68d15ad02ee05d8ad686df0e7c1b743a9873e2b321a1c00906850e060ac843a82d305a456642ad8b5a0ab20d0c69f03410d3e28f8ad6867f286427e411b8256046a19ec33f15ad0be613583ea84fb0f2c13ec27d0881034e3dc80d381a61ef208dc11b05f31cc456742ad8a320ab61d08a54817311b405cce7d0173080405cc2b101730ab405c41e99b9a07a62cb81e9803a07a66cd81e98a6607a637981e9879607a669681e9885207a66cb81e988ea07a624881e9893207a662f81e9959a07a626181e9892607a623e81e995a607a66d281e981ea07a617c81e988de07a601581e9890a07a617581e98d9a07a62c681e9890207a621681e885d7079c175c6f10be50b363508ade84430224110424388da090e15682438402189a00ccad30033369400cc0f5003310bc00cc0d90031079631981f883571aec1a741a387520cf20c6c7231b49052e138814b83ca052e2fb8dcc80132b34004c77f00132b44004c267001309ac004cad3001300240a5c0bb15cd027e48c809f860a027e1a0809e81772af43764009959a0022041ca230107246452b40098012020e3ab80838eaa020e03c8083959e020e34e80838e6e020e5738083907a020e41880838efe020e56880838ef2020e3c280838e52020e3d980838f6e020e50b8083810602ee56980bb87b602ee51280bb8a1e02ee05580bb89be02ee05d814b859a052e0bc814b8a36052e175814b8a1a0caa05dcadf01770ee405dc3ff0655020e3bf8083877a2b42004c00901071174041c73701072b9c041c77f01072b44041c083017716dc05dc3bd15a5020e3bf808395a2020e004808395ce020e41e8083810602ee1d080bb8d0a02ee51280bb877a2b4a041c831010701e4041cacf01070024041c45d01071cdc041cae7010720f4041c77f01072b44041c4df01072b7c041c60b01070e04041c0830177289405dc3bd15a5020e56f8083942e020e2008083959e020e570808395ce020e0ae808394ae020e48c8083877a020e56980838176020e1a980838646020e0028083802e020e286808381aa020e3da8083821e020e0d583be802f053400bc153063d002657080098c8a002600480178916005e1218406801301e4004cacf00132b84004c73700132b9c004c83100130574004c77f00132b44004c787001308dc004c73900131224004cadf00130e04004c009002f035400bc637002f1bd400bc10f002f2b4c00bc5b7002f289400bc7b7002f1ed400bc4b5002f0d4c00bc005002f06ac1df40098efe002656880098e6e00263c38009846e002657080098912002656f8009802e002641880098c8a002639c8009907a002600480839596020e36480838106052e1de8ad281072b9c041ca25010718c4041c6b90107122c041c48901072b7c041c85701072b9c041c64301071354041c38701070b8c041c30501070d2432040098efe002656880098e6e002603c8009959e00263c38009846e002657080098912002656f8009870200263058009802e002639c800990620026322800995ce002641e8009877a002656980098b6e00265128009943200260a58009831600263ab80098f6600260e680098a1e00260d180098c3600260048083833a020e041818d89ca0636321818d8a020d1a0a5c77f02972b4c0a5cae7029716dc0a5ca17029728640a5ca2502971e1c0a5c237029712240a5cadf0297182c0a5c017029720c40a5c645029720f40a5c7c102971e740a5c73b02972b4c0a5cadf02972b9c0a5cad1029706340a5c483029707340a5c643029713540a5c34702970e1c0a5c8590297146c0a5c3df0297052c29dc32b0a7714ec2d0473b89161cee154873b89aa1cee042873b8af216ea300c60118dd11661c3845993de116239cc77f0e7309bc56840bb81762b4a39bc7870e6f1dfc39bcad10e6f2b7439bc2d715c11cd62d485488a8b2b7c2a2c9bf0a89) (ReplayFast.packedGroup 6 0xd9630983648c5f184c36641e78c26079a316c6130de5064e30981928097184c02541ff8c2607fa047c08f0bed11de23b85f6893f127c2fb44ff89fe17da315c6950bed17e62fc85f6827b04f42fb404d809a17da184c3090bed0a2603c82888c1718b42fb46058ca617da039c0730bed170e2e185f68b3316642fb44ed80f213b21c2c3850bed03fe30980fe83a7184c0e940d98c260362139c61304e509463098250825f01e40974433886617da1bcc3790bed17fe1bb85f685eb0bd42fb41f383e617da2fec3770bed0dc61b885f6871701e41c5435386a617da1a0c3410bed0d1603c83448bd317f42fb45918bfe17da2b5c9390bed0c8e19185f68a1b01e4286454d926617da28ac60b0bed144649d85f689e318142fb44ef8c6e17da255c6730bed115e33a85f6889f1a7c2fb443b8d3a17da21cc62f0bed105631985f687df19b42fb43df8cde17da1c7c6650bed0c0e32d85f685e301e4278426d80f213ba130c5f704c3061c130c6331595094e03c8253887217da10ec617043b094c10ecd39043b19a420a4147812a051e0c58147843a065209cc079027317dc09cc32b02730f0c09cc62b0a19028e34985f681432b34050c087014309ac568408788ae021e2d580878916021e15780878142021e19f80878656021e5738087810e028e42080a3871e028e20080a38606028e051813994ae04e6512813995a604e61328acc814717dc051c07901472b9c051c84101471e2c051c77b014720fc051c44f014728f4051cacd01470f7c051c31f01470994051c11701472b4c051c71d014704e4051c0170147250c051c5150147137c051c7b501472b7c051c0ab0bb5028657380a1810e028642080a1871e028620080a18606028652e80a1959a02865128260813301e404cc5f701330cac04cc5e9013313bc04cc3c1013318b404cc0a10309021e22b8087810e0266428861a810f2b84043cacd010f210c043c265010f2b4c043c08701330dbc04cca2515cd021e22b80878b56021e57080878a9a021e566808784da021e1788087855e021e2458087877e021e312808784ca021e56980879086021e0ae8087871e021e2008087810e026604c80a385a6028e0fe80a395ce028e51280a394ba028e18f80a3942e0f2204cc5f701332b3404cc26501332b4c04cc6e301331b8404cc6db01331b5404cc457013316ac04ccae10133153404cc26d01330bc404cc3c301332b7c04cc2af0133122c04cc32b0133189404cc38f0133072c04cc84301331a7c04cc69d0133100404cc2ed01330264051c19501471b04051c5d3014717bc051c17d07a902662fb809995be026634e809995ce02661f78099944a026652e8099863e02662b58099822e026624f8098810f01e4043c5f7010f115c043cae1010f2b34043c3c3010f2b7c043c2af010f122c043c3bf010f0cac043c3b5010f0994043c38f010f072c043c147010f2b2c043c843010f1a7c043c69d010f0574043c401010f0bb4043c4fb010f14f4043c4f9010f1934043c195010f028c043c511010f0394043c1db010f03dc043c10f010f1924043c0d5010f192c043c50d010f12ac043c43b010f021c2c8c1bd0b23191400b40e5836a03961d680e581ca043a0a3c5f7028f2b340a3c591028f178c0a3cadd028f2da40a3c843028f15340a3c457028f16ac0a3c48b028f0e3c0a3c401028f0abc0a3c26d028f072c0a3c265028f0bc40a3c59d028f0ddc0a3c371028f2b4c0a3c565028f18940a3ca15028f19140a3c0dd028f051c318cae70c630fbc318c9e90c63120c13d4591871e164620085918396164635f84f48a9b16442a6cad30a9b1534318c8430c632b34318ca190c630e3c318c4010c6309b4318ca5d0c632894573459184ca2b322a6c4570a9b21442a6cabd15cd115e566845784ca115e5698546871f2b841c7c303071f0e3c22bcad308af0994566438f8c820e3e2d7838f871e115e157845785da115e245845788ae15362a6859184ca2b3222bc64108af115c2c8cacd0c61153650a854d810a15362a3854d8b22153626a854d8b7615362a68ae6839f24640e74641957a2b9a1c7cacd071f0e3c320c26515a50e3e421838f95c20e3e566838f90720e3e320838f8c8a0e3e2d7838f855e0e3e50a838f85da0e3e245838f810a0e3e132838f85860e3e241838f89aa0e3e1c785ba8c8b0994322cad30c8b2894573464190861906570864186061906566864188ae1906320864584ca2b4a320ca2515cd18fe1e18ade8c630994318cad30c7d0dee4ca837a88af186422bc45714b90dee2ac837a8c4f168c313c48b09a90d7e1378acc83470e7c0d1421980f2086628682198f82086604a8219859e08661478219831608620adc5f702b718cc0adc15b06bf056422640b7811a02de1af80b68c372af4573461380f2321a2fbcacf00f1108e2118ad082470ffc091456d95a215b635a856c8bd72b442f5c2db0c4516ce56b85b3801208b22d0c24904c50e9600483a4881716cc2054589871228320f5c6c103d507a60f486128adb037427d454d8c9e0e1a1ebcadf07af157c1ebc3d7038114fe1368acc860709b4566430195c20f0a148c1df0781048e1ea812386021bfa08cc2910981021e08c80878246021e191808790a6021e48d80868417082c12a42f988520be612a82f99a720be63348d2885e3))) (q (q (ReplayFast.packedGroup 6 0xb63c6802d88b600b656e802d88ee00b61e0802d83ae00b630a802d8ac200b6169802d8c4e00b62c7802d800e00b603d802d831e00b61a3802d843600b6305802d806600b642c802d805a03de36580f78a1603de0b480f78bde03de29e80f781ee0392024c2a90093024c024c48d00932b84024ca190093136c024c5fd0093164c024cacb00930f04024c2c70093078c024c0490223157c31f404981260126088804989b6012624680498552012650c80498bfa0126565804987820126163804983c601260eb80498142012670180499a72012662f8049959a012603f804995c201262d2804986b201261df8049883a01267c880499ec6012622d8049809205f6224817d8b0605f672d817d95be05f6743817d8c4e05f604b817d95ce05f6260817d813e05f6721817d866a05f66d1817d8ef605f60b8817d8bea05f60be85d282e337340b8cd8b02e3165c0b8c01d02e3366c0b8c25b02e318b40b8c27d02e334b40b8c42902e3365c0b8c47502e312440b8c49902e3394c0b8ce6902e311bc0b8c48502e316340b8ce4f02e339940b8ce8102e312b40b8c40502e33c440b8cae102e3113c0b8c4ef02e30d7c0b8c60102e31a040b8cd0502e300ac0b8c1ff02e30bac0b8c62f02e312f40b8c16302e310b40b8c46b02e3175c0b8c27902e310c432c411181420446088817195a605c65708171867a05c611b8171891a05c60d081718f1a05c622d817195ba05c60b8817f833605fe5128ae682e320340b8c79b02e31c3c0b8c70302e31b540b8c70b02e30c440b8c7c102e305c40bfc38f02ff0f340bfc19902ff05fc40541a1959a06861378ad0822309a456640f384d22b3204fc2691599024e05080938012024e566809386ce024e1348ad280ff01fc049c093013f275404fc4df15bd024e154809380fe024e5668093950a024e049809f9596027e2fe809f84de2b42049cacd0127024c04fc26f15a1024e325809380fe024e24680939506024e56680939512024e5428093835a024e003809389b6024e0c78093865a024e10b809395ba024e04a80938126027e56f809f938e027e4dd809f8b46027e228809f8c4e027e321809f868e027e42c809f8a16027e180809f95a6027e2c9809f85ca027e343809f81e6027e1c8809f84de027e0d0809f9456027e52f809f8a06027e04f811190fe0446088833790e60cde0a88337913e0cde27c833785e20cde3bd833788762baa180c269159906b603f81ad8c9606b624681ad878206b60d6830189be2b7a0d6c07f035b2b340d6ca85035b26ec0d6c9cf035b0b1c0d6c1e3035b07040d6c593035b09a4569407f942601fa0d5c60b060101fe573807f866e01fe570807f8b4a01fe03f81ab8f7206ae1af81ab95a206ae22b81ab895606ae22781ab887606ae20a81ab959606ae56681ab8f7e06ae15481ab835606b605081ad8c9606b655c81ad951606b653081ad94c606b61a081ad84d206b656981ad8f3a06b640d81ad866a06b651981ad8d4a06b60d6835795be0d5e245835787820d5e22d835783ae0d5e0ef835795ba0d5e2b0835781e60d5e1ff835783ee0d5e31383578bde0d5e0e08357870e1b4a19bcacd066f2b0c19bc0a1066f2b9c19bc6ed066f09a456941ad8c9606b624a81ad8da20122040c18501030e5429d407f959a01fe0d5807f8c9601fe03f80818aa2020604081ad82ce06b656581ad8d7e06b61378ad08103192c040c1ab01032b0c040cacd01030aa4040c07f01032864040c4db01032d8c040c5510103062c040c2cb01032b84040c081035b078c0d6cadf035b10cc0d6c1ad066f174c19bca6115cd0206040833783c60cde0c58337843e0cde30a833786ae0cde56f833795ce0cde288833795160cde53083378ba60cde1378ad0835b09bc568407f88c601fe53f807f855201fe566807f831601fe0d5807f8c9601fe2d1807f891601fe29d807f828e01fe10f807f83ae01fe03f81ad87b606b630a81ad85a606b619b81ad87aa06b627081ad95be06b60d685e795c2179e22d85e795ba179e42c85e7868e179e16585e783c6179e2e985e784de2b421edcacd07b70f6c57344639586118e195846394262a2a180c463068d06ae18081ab83562b32180c00906030c042f3cadd0bcf2b342f3c4df0bcf2b7c2f3c5110bcf14542f3c5450bcf09bc2f3c0090bcf2b342f3cad10bcf17542f3c1f70bcf0b942f3c26915a50c0632583018602179e56285e78bce2b82180c64b06032b84180c5e706030024180c0a106030c04329cadf0ca71454329c67d0ca71d8c329c22d0ca70edc329ca130ca71efc329c4330ca71f94329c5290ca70aa4359464b95ce192e176864b846e192e55c864b866a192e566864b84d22b4a324c38709a119161f08ae88c8308dc320c2ed057d184e00881c886432b34190c3ad0643016437a40cd819a0c822fbcad70bef002415f44898b860a720f4c61303d1052e309814b829617da0f2c1e50bed0dde1bb85f68393184c0e4407980f2122228cc6130a311406309850085d7184c17546018c0217da04fc09f0bed006630980188b3f167c2fb40bd80f202f20d0c1a10bed147628e85f688c3184c23045db80f2176a31bc69b0bed10462fb84118c2610420b1c5f702c7184c0b142a58c260a92319c6130e5d0b8630982e08c631cc42fb45f38c2617ca12fc61304bd) (ReplayFast.packedGroup 6 0x1a401dc5dd00770e7401dc35d0077137401dc6f50077160401dc1fd0077004c01dc0d9007718bc01dc5c70077062401dc4530077092c01dc327007700ec21a402195ce008657080218d0200862d48021891600867888021880200864cc80218cae00862ac80219476008626b8021846a0086304802186de0086682802185c200860fe802182be00860108660815313c4054c6bf01531054054cf5901533d5c054c6110153156c054caa3015327a4054c3eb01530374054c36f01531104054c56d01531754054c17501531004054c55901532b74054c2590153062412040a586e2029619580a5882a029657080a58786029656f80a589e2029628680a58cd6029605e80a5876a029656680a5877e029620e80a59d0e02960bd80a58b52029624580a59ec602962fc80a59f2202962ff80a5942e029650a80a582fa02967c080a58142029670180a5889e029621d80a5846e029600480a5906202963bd80a58aee029669c80a5814a02a656e80a985ae02a630f80a98b0a02a622980a9815202b605380ad83aa1a42054ce5d0153362c054c22b0153317c054c25b015318b4054cd0501530f2c054c4030153366c054c493015311f4054c597015334b4054c4290153365c054c47501531244054c49901531374054cae101531a04054c37101533c44054c0a9015b02b4058c2e101631464058c5c715a502b66d280ad8f9a368a054cd8b0153317c054c25b015318b4054cd0501530f2c054c4030153366c054cd2d015310a4054cd97015311d4054c49101531264054cae101531a04054c6bf01533c44054c44f015310ec054ccef015313cc054c63301531774054c61701531604054cd93015311c4054c48501531634054c3310153175c054c481015317cc054c6010055029e7b180a795ce029e2ad8572814b0f0c052cadf014b13c4052c6bf014b1054052ca15014b178c052c477014b215c052c5cb014b03ac052caf9014b02b4052c17f014b029c052c0a5015302a4058c4f301630b5c058c267016302c40ccca3d0a2505fe1e1817f95be05fe42b817f865605fe575817f847e05fe46d817f8b8205fe184817f869205fe29b86f682f702840bdc6a302f70edc0bdc78d02f70dc40bdc24902f717fc0bdc61b02f710540bdca1702f72b840bdcacd02f70cac0bdc3c302f70efc0bdcb5702f72b7c0bdc4f102f714340bdc7e702f70aa40bdc5c302f70a640bdc29d02f714a40bdc54302f707840bdcae702f704340bdcae702f726540bdc78d02f710540bdc5ff02f7285c0bdca1502f70dc40bdcae102f7113c0bdc43b02f72b340bdc15d02f7110c0bdc31902f715b40bdc59d02f717740bdcadd02f70e240bdc39d02f70d740bdc1fd02f70f240bdc23b02f705ec0bfc44d02ff157c282417d84de05f6085817d86ee2b420b8c32b02e30f0c0b8c28915bd053e1f2821c828313bc13b4115814204563c6836681572894055c831015710ec055c77d01571e44055cadf015727fc055c389015716f4055c79d01570344055c141015702ac08ac7c1022b0d4c08ac63d05e9044e1de80d082232b34088c26715a10436133810d95a6043613583388217293401640f795ba03de22f820c81e7165456b409f959a027e11b809f85e6027e570809f86b6025e0b7809782da025e566809781a6025e2c980978bfa025e2e9809781aa025e56980978e4e2b2a049c4df15bd01fe03f809387aa024e08a80938226145a03fc10d02150126071804995a6151a016cacd005b00b4024c26915a500b6050802d805a01263768ae6805b122c016c049005b024c016c02d00ff2b8403fc0a100ff0f0c03fc0f700ff025c03fc0f300ff203403fc33d00ff16cc03fc78d00ff181403fcacb00ff203403fc79b00ff2b8403fc5a500ff01fc04fc2a9013f0f0404fc28f013f078404fc1d7013f159404fc615013f141c04fc3c7013f0b4c04fc4ef013f0e3c04fc2f5013f1c0c04fc80b013f053c0a2409781ee025e57080978786025e56f80978656025e04980978092025e01680978b4a025e050809780fe025e1548097812e027e2b2809f8c4a027e1b3809f8a4a027e004809f8f1a027e22d809f95ba027e23b809f8782027e0eb809f8c2a027e2b0809f85a6027e313809f8b1e027e0c781aa812f0aa404bc0f7012f2b3404bcae1012f0ed404bc3bf012f107404bc3c3012f3a1c04bcadf012f0cac04bc093012f012404bc02d012f169404bc0a1012f380c04bcc5f012f01fc04bcf91012f286404bc4db012f17f404bcacb012f2b9c04bc4c1012f206c04bc335012f16cc04bc6a5012f1dec04bcd39012f0f0404bcf63012f116c04bc1d7012f077c04bc2c7012f160c04bc561012f2b7404bce5b012f078c04bc627012f190c04bc097013f027c088ce430223368c088c1710223121c088c5f502231e7c088c1470223174c088c3ff02231384088c4e502232274088c8530dc903de02480f7814203de11b836681272b34049c26f15a10126566804984d22b4a016cacd005b00b4024c26915a500b6566802d805a01261378ad0805b0284016c02d009308dc1b3402d959a00b603f802d891a00b6570802d873e00b62d2802d82ba00b6154802d86b200b61df802d814200b6049802d889e00b621d802d809200b61e1802d8aca00b6312802d865600b656f802d86ce00b62a3802d8a4a)) (q (ReplayFast.packedGroup 6 0x2ae4fc80aa80d703bc3074029891600a601b8029805e00a60188029804600a609d8029804200a60088029959600a601680299f0200a6566802995c200a61ce802998be00a67888029889e00a621d802982ba00a605080299c0600a66c5802981e200a602f8029826200a6743802995be00a60e180298b5200a61ae8029865600a61df8029876a00a65738029898200a603a802982d200a606a8029819e00a61d6802983d600a62d38029862a00a60358029846e00a60e3802985ce00a62918029867200a66828029902600a640f802995a600a66d280299b9a00a62c080298b2e00a615480298052052e35d814b8a2a052e0fa814b895e052e1dd814b8a1a052e50b84888053096c014c62d005304cc014c1e700530274014cd0f005334bc014c2570053082c014cd9d005311cc014c49100531264014cd97005311bc014c48500531634014c4b3005339fc014c4ad005308ac014c4cf005311f4014c0250053008c014c02f005300c4014c3130053394c014c4d30053393c014cd3900530bac014c4810053175c014c331005300a40a5c32f0297131c0a5c45302973d8c0a5c6110297171c0a5c4bd0297052c153402985fe00a6014817d8066102a035c13b00d72b84035cacd00d70574035c3b500d70084035cacb00d7017c035c39d00d716a4035c35d00d70efc035c07500d705a4035c3ad00d70c54035c0d500d707f4035cae700d70284035c57700d705f4035c6a500d71e34035c3b700d7206c035c10d00d70aa4035c06b031b1aec0c6c639031b06340c7c033031f114c197406b95a601ae27d806b877601ae0dc806a831b085c0c6c2cb031b00cc0c6c44b065d05f60be82a880eb038403a417d827605f6570817d8b5205f61ae817d899a05f6229817d8b0e05f616b817d8aee05f6566817d873a05f60ae817d876a05f61df817d804205f6565817d83fa05f6573817d814205f602f817d82fe05f636b817d881a05f635d817d8caa05f622e817d89f605f61db817d809205f6569817d837205f60b4817d864205f606a817d877601aa09dc0a102770aa409dcae702772af409dc0bb02770d3c09dc641027704ec0bec0eb02fb05f40c6c40d031b2b840bfc48b02ff16a40bfc58702ff19dc30f417d865605f6050817d95ce05f655e817d8c8205f605d817d827605f6075817d891605f62fb817d855205f6098817d95be05f6144817d959605f61e0817d831e05f6163817d8b0a2b820bdc55d15cd03c662280f181e2311a0adc0a102b70ce4573413b95a204ee566813b84ce2b4a098c3c315c104461d6816881d72b1c15540dd827e037632b8ae0817f1a1c54540b18dce02c62f084f88153028429140a5958e029620a80a58042029656880a595c2029656680a58d7202960ad80a5814a02a64bf80a9815202c651d80b1865602c61e180b195ce02c608680b1903602c650383d681531054054c6b90153056c054c0a5015325fc054c1c101532b34054cac7015305f4054cae101531ef4054c79f015302a4058c8310163281c058c9fd01632b9c058c571016318ec058c413016329bc058c13b016306f4058c131069102a656380a9814202a619a8ae6814b2b1c052c0a1014b0294054c33515cd029600480a59a72029641880a5882a029635c80a582b6029656380a59b16029601080a59a0e029656680a582fa02967c080a595c2029619580a5878602961da80a5877e02965ab80a595be029674380a5883a02960da80a58b4e029627880a58a1a029605280a99b4602a601d80a995ba02a672e80a9862e02a605480b1815a02c621f8ae6815b0704056c555015b01cc056c62d015b0f2c056c403015b366c056c473015b076c056c37d015b0284056ce03015b317c056cf11015b284c056ca17015b3e44056c631015b07cc056c02b015b3734056c1e7015b165c056c491015b343c056cd2d015b0d94056c499015b34a4056c20b015b394c056c617015b365c056ce69015b364c056c46f015b39fc056c467015b1bbc056c4ad015b1204056c58d015b175c056c459015b392c056ce7b015b3984056c4a3015b39dc056c4bb015b18d4056cf17015b0af4056cf15015b19e4056c52f015b14c426040a9906202a656380a98b7e02a651580a9943202a650980a9855202a624180a989161592052c021022100ee20a803b95be00ee278803b8a1a00ee31b803b8d6e00ee42b803b936e00ee2af803b8a1600ee1cb803b945600ee0a8803b860a00ee05e80be80432b34010c17d00430284010ce030043317c010cae10043113c010c43b00430574010cd8b004317e4010c5ff00430dc4010ca150043285c010c41500432864010c61b00430924010c17b00433d8c010c48b004316a4010c32b00430f0c010c3b500430efc010cadf00433a1c010c68100431074010c4f100431434010c0bd004319ac010c0a5004308b4010c3b700430634010c7e70043165c010c2a900431804010c5c300431894010c29d00432b9c010c4c100430d9c010c54300431aa4010cad3004302a4010c4bd0043008401dc2670077362c01dcc5f0077107401dc25b007718b401dc02b0077079c01dc09d0077111c01dcd9b007711cc01dc4910077126401dcd2d007708ac01dc4cf007711f401dc6bf00773c4401dcae10077341401dc423007713d401dcd0f00772b7401dce5d0077) (ReplayFast.packedGroup 6 0x96c00ac62d002b341400ac3cb002b00dc00ac02f002b00c400ac023002b009c00acadd002b0c6400ac011002b04cc00ac1e7002b343c00acd2f002b095c00acd9b002b08ac00acda5002b11cc00ac2a3002b11f400acad3002b2b8400acacb002b035c00ac0cf002b169c00acf11002b264c00acf81002b396c00ac1c3002b005402bc1b900af390c02bccef00af175402bc4d900af18cc02bc62f00af1ad402bc6bb00af095402bc37d00af34e402bcd9700af185c02bc46f00af364c02bc29f00af1bbc02bc46700af126402bc58d00af058c02bc4b300af393c02bc5d700af399402bce4b00af3a0402bc66700af398402bce7d00af0ac402bc05700bb085402eca1300bb137c02ecae700bb2b7c02eca990865015e6d2805795c2015e2d380579f22015e26f80439d0e010e56f80439072010e70180439e22010e22780438876010e57380438982010e4098043903e010e2988043885a010e2c086de80772b3401dc03b0087099c021cad300872b1c021c0a100870ee4573403b8076010e06a80438052010e5638043959a010e02e8043804e010e56e80439326010e0ae80438666010e52b804384ce010e5698043944a2b9a01dc05f0077015c01dcae10077113c01dc43b00772b3401dc05d007701d401dc043007705a401dc09100770f0c01dc02900772b1c01dc02700772b7401dc0a500772b2c01dc6b90077056c01dc8310077264c01dc32b0075029656680a5819e029605280ab805202ae56380ab959a02ae07880ab804e02ae56e80ab932602ae0e780ab923602ae31880ab98be02ae01b80ab805e02ae01880ab804602ae00880ab81b202ae57080ab81ae02ae34080ab830e02ae74380ab95be02ae05080ab9c0602ae6c580ab84b602ae31680ab84fa02ae01580ab83ce02ae28080ab9a5e02ae12b80ab9b3602ae11580ab9b4602ae23980ab854602ae23e80ab9e2202ae22780ab887602ae72d80ab838602ae1da80ab875a02ae0ad80ab801202ae3be80ab8f1a02ae69c80ab8b0202ae68380ab885202ae1f280ab815602b66cb80ad8c2e02b60b680ad82b202b60b080ad8b7e02b633180ad88de02b66c980ad86fa02b626c80ad853e02b637780ad88ce02b620880ad893202b62c680ad898a02b625980ad9c9e02b62eb80ad9cfe02b673280ad9c9602b625680ad9cf602b673080ad894602b673b80ad897602b631a80ad9e2e02b615e80ad9e2a02b633c80ad83de02b635484c08157362c055c0290157009c055cadd0157264c055c0ab015b10fc57340ab805202ae56380ab804e02ae56e80ab932602ae0ad80ab8f1a02ae68380ab889e02ae0e180ab95be02ae21d80ab8efa02ae2c080ab801202ae69c80ab906202ae11b80ab95c202ae01b80ab805e02ae01880ab804602ae00880ab9d0e02ae0e780ab923602ae31880ab9b4602ae05080ab9c0602ae56680ab81e202ae7c080ab9cb602ae01280ab942a02ae51e80ab815602b60cb80ad834e02b600a80ad85f602b61ca80ad9c8602b605680b3855204e2055ca1501573c44055cda30157317c055c25b015718b4055c27d015700ac055c1e701571404055cd2f0157095c055cd9b015711cc055cd39015710a4055cd97015711bc055c29f01571264055c6ef01571634055c4b3015739fc055c4ad0157341c055c0d901570f94055c6170157364c055c46701571314055c5d701571164055ce7b0157128c055c4bb01573c5c055c22b01570a8c055c2b3015733b4055c0ab01673734059c42d0167165c059c0ff016709e4059c465016711b4059c20101670af4059c0b301a33c54068cf1301a30d2c068c1ef01a31aa426040ab83f202ae0cd80ab81a202ae37d80ab8d9e02ae25486fc812300a4048cac70123017c048c02701232b74048c9930123295c048ca2515cd010e0148043958e010e013804395ba010e4c98043839e010e566804380ba010e0e180438742010e1c980438212010e0d180438732010e1778043942e010e0ad80438656010e1e18043876a010e3be804395be010e0da804391c2010e0018043837a010e31e80438122010e5658043830e010e0068043808602ae01e80ab812a02ae314850a81232b7c048c6b90123157c31b407584ce2b3202fcacd00bf099c5694057958e015e0508057857e015e1548057827a015e570805782e2015e565805789160e8a014cacd005300a402bc5b100af09bc02bc0eb15a100a6566802984de00a656880298b6200a63518029906e00b2013cacd004f017c013c131004f04ec013c15d004f2b84013c39d004f05f4013c029004f062c013c2a9004f122c013c5a9004f0d74013c5df004f0efc013c075004f05a4013c0d5004f0dcc013c497004f1894013c0ab004f2b44013c021004f2b2c013c02700af00d402bc3ad00af0c5402bc05701230cbc048c091031b061403840ab95ce02ae01680ab95c202ae13380ab85ae02ae055810c82fb2af45734029959a00a65708029873a00a602f8029805a00a6014817d95a205f6133817d85ae05f6569817d8b5205f61ae817d846a05f622f817d839a05f60d4817d802a05f6193817d87a205f60e7817d95ce05f640d817d944a05f621f817d89c605f6287817d942e0c1a0a5c33f16ad02ae56980ab95ce02ae51280ab89c602ae41880ab8ae202ae18780ab873602ae50b80ab94ae))))) (q (q (q (ReplayFast.packedGroup 6 0x176201805d89860176509805d942e017650a805d9b1601767c8805d8c6201766cd805d8142017626f805d80560176701805d8a42017656f805d9d0e0176280805d8c5e017621d805d889e0176570805d9e220176697805d8b5201762d3805d80ba02ae21480ab9b2e02ae23a80ab854602ae23e80ab89b202ae05580af804202be12680af8ef602be00880af8ab602be2c080af84e602be29580af8c2e02be6c980af88e202be14f80af893202be72980af9cd202be73f80af895a02be05680af9a0a02be0e980af849e02be1b580af852e02be2c680af9c9e02be73280af9cf602be25180af897602be78b80af86aa02be25e80af8a621302056c48b015b08dc056c81b015b1c64056c1cb015b0d4c056c4d5015b0e1c17140ab8b6e02ae05080ab9c0602ae62f80ab84b602ae31680ab84fa02ae00480ab9a7202ae20180ab9b1602ae6cd80ab898602ae23a80ab854602ae23e80ab89b202ae56680ab903602ae78880ab942a02ae51280ab9ec602ae56880ab9a0e02ae13380ab8c6602ae6d180ab8c2e02ae03580ab88de02ae6c980ab8b1a02ae14f80ab88ce02ae0f680ab898a02ae2eb80ab898202ae35480ab820a02ae3ce80ab82261f02048ccef012333b4048c405012306a4568406b84b601ae316806b99ee01ae319806b9a1e01ae697806b8dde01ae12a80c88077391401dc31b1c85005e0168017802e00ee5128ae68053289457340178076005e013801795ba005e26f801795be005e57080178b52005e24580178142005e01480178386005e30c801780ba005e50c8017942a005e57380178672005e22e80179036005e1dc8017846e005e22780178552005e30580178c4a005e1958017876a005e1df80178272005e1cd8017863e005e0da8017802e01ae07c806b800601ae066806b860a01ae057806b94ae01ae1ff806b93320fda02ec02700bb2b7402ecacd00bb105402ecacb00bb016402ec0d500bb028402ec5a900bb2b9c02ec3b900bb057402ec3b500bb0efc02ec06b00bb05a402ec33300bb101c02ec3d114ad00ee013803b95ba00ee509803b8b6e2b9a014c02700532b74014c18b0053137c014cadf005300a401dca130077125c01dc5110077186401dc37900771efc01dc4ef007728ac01dc70500772b4401dc79d007707dc01dc6870077070401dca67151500a65738029891600a60508029804e00a656e802989be00a6154802995be00a65668029838600a619c802988ba00a65128029903600a62db8029877200a650a8029887600a6227802995c200a60a58029876a00a61958029877e00a60358029873600a618f802981f200a608b8029893e00a65758029805200ee23b803b86de00ee02c811080532b44014c3f700530984014c3ff005302bc2864015959a005600a802981de00a6070802995c2146a00ac029002b2b1c00acacd002b009c00acadd002b264c00ac03b002b2b4400ac78d002b02a400ac3b7002b017400ac01501230354048c0910157123c055ca5701571edc055c2d101570294055c5d501570284055cad3015706e4055c0eb0157098c055c16901572b84055cacd01570ed4055c33b048d029640d8ae681230ccc048c65115c1017601d805d959a0176013805d95ba017602c805d86322b2a00ac03b002b2b4400acac7002b1e3400ac01500bb028415f4015806e0056017801580620056011801580760056013801595ba005618c8015802200566c5801595a200560148015958e00563c68015815200561db80159a0a0056566801581e200564c980159cb60056570801580ae005656980159b4a005600a805d82d201760d1805d8732017636e805d86de017650b805d9f220176168805d8d020176573805d8aae017603a805d83720176676805d84c6017602f805d80ba0eea03acad100eb02a403acd0500eb33bc03ac5d500eb017c02ec6bb1a71015e5638114802b00dc00ac02f002b00c400ac023002b00ec00ac027002b2b7400ac319002b004400ac029002b2b4400ac1eb002b2b3400ac0f1002b396c00ac01500af2b1c02bcad100af1e3402bc0a900af0edc02bc05d00af285c02bc99300af015c03acf9100eb33b403acda500eb2b8403ac31900eb2b2c03acacd00eb035c03ac0cf00eb169c03ac1eb00eb362c03acd0500eb01d4048c2d10123295c048cae70123155c048c05f012334e4048c6bb01230da4048c6c70123221c048c389012328342f24075958e01d63c68075815201d61db807580ba01d650b8075932601d602b80759f2201d66c580759b4a01d6676807595c201d62d3807583d601d61318075849201d63e080758d6a01d635d807586fa01d669c805f9072017e701805f98be017e12d805f8c5a017e1e5805f8266017e0f3805f9a1e017e697805f84ae017e6cd805f88e6017e319805f84aa017e6cb805f88de017e14f805f8932017e377805f8b1a017e259805f8c2e017e6c9805f88ce017e0b1805f8bae017e22c805f9d02017e317805f9e22017e7c0805f95ce017e260805f8106017e409805f8a62017e318805f9b9a017e216805f8b2e017e0e4805f84f2017e07f805f817214ba02ec7bd00bb0eac2d04057842a015e509805785a2015e2d087bc802b00ec00acad1002b00a400acac7002b1e3400ac0a9002b20e400ace03002b362c00acc5f002b2b3400ac0f1002b) (q (ReplayFast.packedGroup 6 0xee62f803b959a00ee078803b84b600ee316803b9b1600ee015803b85d600ee240803b8bae00ee013803b806e00ee017803b804600ee018803b839200ee076803b802200ee20a803b86e200ee2f4812e804b2b84012c017004b2b4c012cacd004b099c012cad1004b0994012c00d004b1a64012c597004b3734012c269004b009c012cadd004b2664012c083004b1484012c821004b17dc012cd39004b0edc012cd05004b380c012cd8b004b03c4012cc5f004b0054012cf63004b00dc012c02f004b008c012c031004b0c34012ca57004b285c012c107004b18c4012cf59004b12f4012c1710c250036566800d802e0036569800d84ce0036568800d84d20036570800d80b200361ad800d801a009635484c0801b009c006ce5b001b005c006cad3001b2b34006c265001b380c006cd8b001b317c006c0f1001b096c006c62d001b099c006cd05001b0f2c006c037001b00bc006c031001b008c006cad1001b0084006c011001b04cc006c1e7001b343c006cd2f001b095c006cd9b001b08ac006cda5001b11cc006c2a3001b11f4006c03b001b2b84006c059001b0e64006c125001b0364006c3e5001b0954006cd97001b11bc006c29f001b1264006c4dd001b0054006cadd001b2664006c5a9001b122c006c35b001b285c006c681001b0dbc006c2d1001b09a4006c3a1001b15d4006cae7001b0fb4006c109001b2b2c006c083001b3c44006c44f001b10ec006c025001b039c006cf63001b0cac006c05d001b3734006c67b001b0aa4006c3c3001b1214006cd93001b0214006c3b5001b2b7c006ce87001b1634006c467001b1494006c33b001b1204006c247001b0034022c5d7008b032c022c41f008b0a0c022c045015f0a2c057c16f015f1ad4057c1b7015f188c057c1850819017672d805d95a60176566805d84ca0176701805d9b160176133805d9a0a01761e5805d83ce0176687805d9a5e017612b805d9b360176115805d9b4a0176239805d8546017623e805d87ca017612a805d9b2e0176237805d853e017624c805d89ba0176568805d98be0176409805d8686017638d805d83e6017617b805d8152017669c805d80320176175805d846e0176377805d852601762c6805d8bae0176259805d88b20176000805d9d02017602e80af868202be3da80af94e602ae40580ab85521a0a02ece5100bb180c02ec50d00bb156c02ec4bd00bb03b402ec3c300bb164456f4059959a016600b805995a60166133805995a2016601080599596016601d805995c201660ae805986420ed201dcae700772b8401dcacd00770e4c01dc15d0077005c01dcad30077099c01dc02700772b7401dcad10077266401dc2690077009401dc0310077008c01dc0370077039c01dc03b00b3284c02cc4b500b30e9c02ccacb00b3016402ec10f00bb035402ec49700bb034c02ec5d300bb2984029c4df00a72b7c029c3c5017d00ee02a803b95c200ee029803b8b4e00ee566803b872600ee01d805d83b60176788805d889e017621d805d82ba017662f805d81e2017612d805d8c5a017600b805d95a60176133805d9a0a01761e5805d804e017656e805d95a201764cc805d9b160176115805d84ca0176701805d84d201767c0805d804a0176018805d8046017601b805d81ce01766d2805d802a01767b1805d9cb601760e1805d805e01767c8805d8042017626f805d95960176008805d95be0176743805d80b20176099805d821e01760f3805d81aa0176687805d83d60176697805d84ae01766cd805d88e60176151805d88fa017626c805d80ba02ae41880ab902602ae40f80ab9b9a02ae2c080ab841602ae24880ab8a5602ae6cb80ab893202ae23780ab9ca602ae24280ab9cd202ae2c680ab9cfe02ae72780ab895a02ae73280ab9cf602ae25180ab897602ae78b80ab86aa02ae04880ab8ab602ae25e80ab8a621302048c71715a10176566805d84ca0176701805d9b16017662f805d84b60176316805d84ce0176682805d87960176099805d83ce0176687805d9a5e017612b805d9b360176115805d88e60176151805d88fa017626c805d95a201760f5805d9e220176227805d88760176134805d9f0201767b1805d8152017632a805d8ef6017669c805d8b020176214805d8a5601766cb805d88de017614f805d8dde017624c805d8b1a0176727805d89660176732805d9cfe017673d805d895a0176251805d8976017678b805d86aa017602e809181a602462ad8091897a024629884c080bb096c02ec62d00bb0f2c02ec13300bb079c02ecd0f00bb34bc02ec25700bb366c02ec22b00bb11cc02ec2a300bb11f402ec4d900bb14ac02ec42900bb365c02ec46f00bb1bbc02ec58d00bb393c02ece6500bb39ec02ec4a300bb0a7c02ec49900bb12cc02ece7f00bb12b402ec4bb00bb3c4402ecf1700bb0d5402eca1700bb18c402ec0d900bb0f9402ec61700bb364c02ec46700bb131402ec5d700bb392c02ece6100bb39dc02ec4c100bb18d402ec1770d51005e62f8017959a005e078801784b6005e3168017802a005e7b18017804e005e72d801795ba005e0e18017806e005e01780178046005e018801784fa005e00b805d83b60176029805d80aa017601d805d805a01767c0805d8122017667b805d95ce017640d805d8b6e0176512805d81520176004805d9a72) (ReplayFast.packedGroup 6 0x1d4064c023017f0d4405fc3dd03f901d66828075879601d622380759b3601d62398075892201d624c8075845601d6267807588fa01d672d807589ba01d656e80759a5a01d6743807595be01d60f380759a1e01d610580759a5201d66cb807588de01d624280758b1a01d623d80758bae01d6240807588ce01d617580759b2601d669c80758cf601d616780758d7601d631780758a8a01d62f58cec80270cac009cd8b002703d4009c25b002718b4009c3cb0027111c009cd9b002711cc009c49100271264009c22b0027133c009c47d00271374009cd2d00270e84009c39300270cec009c36f00270fe4009c14100270494009c0030027006c009caa300273bfc009c04b00270364009c1bd00273d64009cd0f0027153c009c013097901c61958071808a01c64cc807195ae01c611b807195ce01c61a78071959a01c601b807195a601c60ae807195c201c60598071959601c6133807181ea01c655e807185ce01c605480719b4a01c66c58071899601c62ab807191c201c60178071874201c619d807186de01c61fc807187da01c60a08071803601c6123807185a201c655180719dfe01c603a807184c601c650680718db2157a017cae1005f099c017cae7005f0054017c6f5005f07f4017c1eb005f0244017c3ad005f0f8c017c389005f08ec017ca0d005f28842af40119c06004611b801195ae0046022801195ce004605c80119b9a004602e80119b4a00466c580118b2e00461a7801198be00465698011959a004607a801184b600463168011806e00460ae801195c2004605980119596004613380119a0a00461e58011888e00466cd801188e600462488011893200466968011855200461e180119d0e004656f801184560046267801188fa004655e80118152004640f8011889e004621d80119f0200467c880118982004629880119e2200460008011873a004603380118dea004606a801181ae00461d68011819e00460f58011862e00462d380119ca600462698011847a0046118801180e200461ae8011831200460fe8011805e0046308801187ba00461f080118c6600460118011802202fe57480bf84aa02fe31780bf807202fe6cb80bf8cf602fe12880bf88de02fe6c980bf86d602fe21780bf890a02fe24080bf84e202fe2c680bf8bae02fe13c80bf886202fe25980bf9c9e02fe22c80bf9cfa02fe33880bf9d0202fe15880bf897a02fe29780bf894202fe7b180bf84ba02fe2aa80bf8b0202fe4ca80bf9cba02fe04880bf8162070205ccabd0173204c05440b3804202ce30d8640815f00840b8405d846e017619c8ae680b310ac3b1404595ae0116016861a807331bc01ccc6d024d00de57083b480630d6c375402f99de00be676802f833a0ec2013c101004f10f4013c2b501f900964cc802595ba00964c780258e1a009638380258e220096389802595c2009624580258cae00965668025804a009e1e18027876a009e1df802795be009e2158027937e009e569802782ea009e07180278f7e009e3e0802786e2009e524802781aa009e56580278ca214b2012c2cf004b080c012c207004b1d8c012c0db004b0b04012c1b3004b06bc012c32b004b0e74012c5a9004b0d74012c401004b0094013c26d004f1ee4013c15d004f285c013ca49004f28ec013c1fd004f0efc013c5f115cd009606a8025882a00965658025807200960338122804704cc011c02b004717ec00840018002008e55e8ae6802f099c682401581aa043a006cadf001b1834006c6bb001b14542a2400195ce000600b800195a60006566800184ca000600680018a420006013800195ba0006134800195c200067888001800200567808015954a005630c8015942e005634083be8003005c000cad300032b34000c26700032b44000c26500030034000c6990003165c000cdcd000309a4000c02700032b74000c9990003020c000c5f7000334e4000c52100033414000ce0300033e04000cd8b0003317c000c01500033d8c000ce5b000300dc000c02f0003008c000c03100030004012c025008b00ec022c5ff008b0044022c4c1008b12dc022c427008b07c4022c04500b3295402cc91b0c6101166d2804581e2011612d80458c5a01161e58045880601166cd804588e601162488045893201166968045885201166cb804588de011624280458b1a01162598045805601161758045890201162eb804588b20116740804580320116138804584f2011673e80458562011612e8045886201162e280fe80771aa426040259eb20096551802589820096354861880032b84000c0270003396c000c01700032b4c000cacd00030994000ce030003362c000cc5f000303c4000c25b000318b4000c26700033414000c3cb00030034000c5f7000334e4000c4030003366c000c22b00033694000c47300030a8c000c47d00032b44000c69900033734000c49100031264000c4dd0003165c000cd2d000310a4000cd97000311bc000c48500031634000c4b300030004012c269004b2b74012c999004b020c012c521004b2084012c2bf004b1e2c012c77b004b0054012cf63004b070c012c0250077246c01dc631007700ac01dc2eb0077120401dc5d70077116401dce5100773a0401dc03b008b12f4022cf59008b3d5c022c3af008b27bc022c3c3008b0cac022cadf008b176c022c34109d9))) (q (q (ReplayFast.packedGroup 6 0x3ac04fc5a9013f004404fcacd013f0e7404fcadd013f122c04fc477013f0aa404fc085013f101c04fc08b0131022602d8089875202261d0808995ae022652a809e80b7266402dcadd00b70e7456640458552086a01cc46f007311c401ccda30073364c01cc0f5007318cc30b403789a600de26e80378b6a394a018c2390025008e314857c802308d40084013846a004656b80118022004e55e8ae6802308c4008c01100271504009cad700272b44009c0b300272b2c009c23d0027004c011c08900470b9c011c23700470044011ca190047154c011cae7004702e4011c1dd00470a6c011c5cf0047062c011c6bb07b1004e56b8013846e004e009802381722b9a009c01100271504009cad7002708dc009c03700270114009c031002702fc009cad300272b44009c0b300272b2c009c2f300270324009c2bf002702a4009c2e700270044009ca1900272974009c13f00270aa4009cae100270f0c009cadf0027004c011c32b00471acc011cae70047121c011c7bf00472a64011caa500472884011c38f00470d04011c58b0ba5004e01b8013808a004e0188013817e004e569801395a2004e56b8013846e004e05980139596004e17980138192004e15f80138876004e054801385ce004e00880139432004e52e8013827e004e08380138552004e57080138026008e1e1802395be008e74380239f22008e7ac80239c06008e6e680239b4a008e6c580239a0a008e566802381ea008e62f802384b6008e31680238796008e2cb8023888e008e6cd802388e6008e24880238932008e1158023899e008e23e80239a5a008e00080238e2a008e22780239e22008e7c080238c12008e21480239b2e008e2378023890a008e2c680239caa008e26980238656008e02d80238072008e015802385d6008e24080238bae008e01180cf95ce033e0fe80cf903e033e1ae80cf8996033e26080cf88f6033e7b1859a80472b44011c0c900472974011ca5500472b34011cae100470f9c011cae700472a64011ca2100470334011c3ad004706d4011c0190047008c067c003019f091c067cadd019f174c067c305019f16e42c540cd95c20336038864481932b84064c40101931564064c999019307f4064c2bb01932b74064c061003100e6637803998da00e601c80c9824a032609080c980e22ba205fc237017f0ce45734031802200c650c803195ae00c601880bf957a2b9a04fcabd15cd0176242805d852e01766e6805d88ce01760a78d9280ab15ac0a04031959a00c60188ae080472b34011c3e90ac50066566801980ce00661d686f48023004400ccad7003308d400ccad10033284c00ccac30033027c00cc0130033261400cc2db0033014c00cca6115cd004e56b8013808a004e11a801395a2004e50980139586004e04f8013802600660298019874e2b9a009c04500272b5c009cac300270854009c237002702a434740118022004e11a8ad080232b5c008c23700232b84008cae700232af4008c0a900230044009cadd00272664009c3bf0027004c00ccf0100331a0400ccaa50033246c38440139c06004e11b801395ae004e022801395ce004e05c80139b9a004e02e80139b4a004e6c580138b2e004e1a7801398be004e5698013959a004e07a801384b6004e316801395c2004e05980139596004e13380139a0a004e1e58013888e004e6cd801388e6004e24880138932004e6968013802600661d280199a72006621480199b2e00662378019890a00662c68019896600661f480198d820066008801995ba00664cc801980d2006622280198ab600661df80198786006656f8019957a006605480199f0200667c880198982006629880199e220066011801980aa006600d8019824a00660998019803202fe06c80bf839202fe17580bf852602fe13880bf897a02fe2eb80bf84f202fe7b180bf88b202fe72880bf9cfa02fe47080bf838a02fe74080bf856202fe50680bf808602fe058855e80472b5c011c23700472b9c011c34f00472b34011c045004702cc011cacb0047004c011c3e900471b04011c03700470174011cad300470574011cae10047099c011c01100472b74011c999004701a4011c4450047156c011c231004708f4011c0b900470aa4011c48b00470efc011c32b00471894011c3c300472b7c011cc5f004703d4011c25b004718b4011c59700472af4011c0a90047207c011cdcd0047113c011c43b00473e04011cf9100471304011c53100473694011cf110047362c011ce03004706d4011c33b004701c4011c023017f01d405fc4bd017f3d8c05fc4cb017f238405fc1c5017f07f405fca0d017f0f8c05fc55f017f288411d4071817e2b82009cad7002708c4009c23d002708dc009cae700270d3c009cacd00270174009cad300270114009cae1002702e4009c2a900270044009cadd0027122c009c6a700270efc009c32b00272af4009c9990027020c009c6250027396c009c03700270574009c0b300272b2c009c26700273414009c3c300273a1c009cadf0027317c009c0f50027096c009c62d0027165c009c0a90027207c009cdcd0027113c009c43b00273e04009cf9100271304009c53100273694009cf110027362c009ce03002701c4009cf630027004c064c01501931bd4064c1eb01930244064c3ad0193033c064c55b0193169c064c4bd0193) (ReplayFast.packedGroup 6 0xfbc05fc145017f1d8c05fc0bf15c1033e08080cf9016033e5388ae6819302cc064cad701930024064c3b70193148c30d405995a2016628a805980b213ea059c0b3019303cc56640c188020dea05fc42b0ba102ce05980bf957a2b9a059c0a101670d0c573409f8c36027e050809f8012027e570809f942e027e50a809f9426027e085809f9432027e054809f8bee027e566809f876e027e0ae809f813e02ce24580b3816602fe56880bf879e02fe35d80bf80b602fe4cc80bf959602fe1f480bf8baa02fe26f80bf95be02fe28a80bf95ce02fe22e80bf810602fe56980bf855202fe37a80bf865602fe2b280bf8d4e02fe06a80bf870602fe2a280bf8a1a02fe05e80bf812202fe1dd80bf8c4602fe0de80bf838202fe13180bf829a02fe0bc820481672b9c059c00901670434566409f8b522b82044c4bb01133c5c044cf63011309e4044ce770231009627b8025804a0da2043c02509ed02066878d2e80b7006c02dc04300b70b7402dc05b0103284c040c2ad0103021c040c23901030a84040c0f31599017659d84188087006c021c2af008716bc021c3a90087016c021c04300bb286402eca1500bb285c02ec3c300bb122c02ec56500bb052c02ec32b00bb102402ec40700bb08e402ecae700bb2b7c02ec3a100bb0ea402ec05b00bb006c02ec08700bb106402ec2c900bb10f402ec2b500bb193c02eca5700bb2b4c02ecabb00bb133402ec4d100bb072c02ec38700bb145c02ec05d010311dc040c4a701031aec040c51501030034040c78101031d74040c3ff00eb052403ac35300eb030403ac9470bdd017656e805d873a2b32021c3a100870c34573401b8102006e69c801b95ae006e1d4801b80b6006e1d0801b8422006e03a801b959a006e1ce801b95ba006e245801b8726006e1cc801b824a006e72d801b8872006e277801b82f6006e20a801b9596006e62f801b95ce006e186801b957a006e50a801b8f6a006e3db801b94ae006e041801b944a006e1a0801b95a6006e002801b81ea006e0da801b84ce006e00d8043808601762d4805d902601760f9805d94e6017600880aa8087380c021cae700870e84021cad700872af4021ca5700872894021cda50087362c021c533008718b4021cd0500870f2c021c4030087366c021c473008700ac021c1e70087343c021cd2f00870364021c3e500870954021cd97008711bc021c29f00871264021c05d00871634021c4b30087185c021cd930087119c021c4c50087175c021c45900873a04021c22b00870a8c021c47d008700dc021cf8100873e44021c4c1008714c4021cdcd008710b4021c597008709e4021ce7d00870ac4021c04301131e34044cf6301130f0c044cadf01133a1c044cf1101130414044c65f0113057c044c0ff0485010e701804395ce010e51280439b4a010e56b80439b16010e29980438c5a010e68280438796010e20180439b36010e23980438056010e0f380439a1e010e697804381b2010e1f2804384aa010e6cb804388de010e14f80438932010e02e80438b1a010e25980438c2e010e6c9804388ce010e26280438bae010e22c80439d02010e216804384f2010e73e80438562010e2cb80439b9a010e728804395a6010e55e80438106010e7c880439f02010e1a780438a3a010e054804389ea010e16c80439e22010e08380438bc2010e0e480439eb2010e02183c2810301d4040cacd01030e74040cadd01030e64040c39301032b5c040c05b01030ea4040c3a101031aec040c00901032b9c040c33901030d3c040c30d01032af4040cad3010312ac040c38f0103115c040ca150103295c040c0a90103020c040c2d901030b44040caa501032a64040c34101030014040c509010306d4040c0e30103099c040c2470103098c040c623010306cc040c1830ec501d656b807580ea020655e8ae680eb0ea403ac07501031a8c040cf6301030e84040c05b01032b5c040c09f010316a4040c01101032b34040c39901030e74040cadd01030154040c68101030224040cf1101030084040cacb0103122c040c39301030494040cb210103317c040cd8b01030004040ce0301032954040ca5701031954040cd3901032b9c040ca2501032b4c040cda5010302cc040cd050103165c040c2a9010300ec040c08501030ed4040c3c10103101c040c3f901031a9c040c52501030a3c040c27f01030dd4040c1d101030774040c1d701030a2c040c4d10103022c040cdcd0103006c040c1550103020405fc25f017f023405fc4bd017f1ab457440b384ce2b3203acae700eb02cc03acf6300eb0ea403ac05b00eb022403acad700eb20dc03ac3a100eb295c03aca5500eb20c403ac09f00eb2b3403ac39900eb0e7403acadd00eb015403ac68100eb3c4403ac44f00eb10ec03ac39300eb049403ac53300eb18b403acc5f00eb07ac03acd8b00eb380c03ac33500eb02e403ac81f00eb2a8c03acad300eb369403acdcd00eb3d6403ac0f500eb165c03ac03b00eb0f0c03ac02b00eb0cac03ac4bd00eb099c03ac09100e902ce1d480b380b602ce04480b395ae02ce41b80b3874202ce52b80b3906202ce04f80b3959a02ce1ce80b395ba02ce02b80b391c202ce56980b395ce02ce1f680b3954602ce50680b38abe02ce1338090813f2b7c1e140898112027e56f83c28113022404fcad7013f)) (q (ReplayFast.packedGroup 6 0x22c058c4eb01630efc058c09501630234058c13d01630d14058c0cd01630354058c015016306d4058c01f010f091c06540578072015e2d4805781ce015e56b80578062015e24580578552015e1e0805782fe015e56e8057959a015e133805795a2015e2bb80578036015e58d80578a42015e1db805783a2015e0ee8057805a015e000805783fa015e1b1805786a2015e574805782aa015e09080578516015e1438057868a015e1c58057810a015e04a8057832a015e00a80578c32015e10d805780d2015e16880578faa015e27980578376098a01cc0e700732b5c01cc03900af2b1c0434039855200e6073803995ae00e65638039959a00e62278039887600e60ae80398b5200e60088039800200e61e18039800a00e61338039963600e656880398f1a00e60108039803600e64ca80398d4600e65658039891600e61e080398072015e02b80b1802a02c637a80b183d602c604880b1875a02c657380b1871202c650680b183a202c60ee80b185a602c647080b183fa02c656e80b1816e033202bcad100af04ac02bc12d00af0c8c02bc06700af0d3402bc64d00af2b7402bc19500af03ec02bc3ff00af0b3402bc89d00af02c42e9403981ce00e656b8039959a00e6133803995a200e66828039805a00e6073803995ae00e66c580399a7200e662f8039959a00e607a8039938600e64db8039836200e631980398c2e00e66c980399c0600e608d80398a6600e63168039805600e60f38039813a00e620180399b3600e606780399a5e00e621480399b2e00e623a80398072015e14f80578932015e317805793f6015e7ac8057938e015e7c880578f1a015e7c080579e22015e00b80578786015e74380578a9e015e0968057823a015e0bd805780ae02e66d280b980d602e623380b98b1a02e60b180b9896602e62eb80b99cfe02e672880b9895a02e657380b9898202e605c80eb8a6203ae21686de81cf099456640d188fe0a4200bcae1002f0f0c00b40b3802202ce2d686408157099c5664087959a021e34b808784ce2b4200bc01715cd012e1338acc802f317c00bc01700972b44025c2671599005e00b804b95ae012e1328acc802f005c025cdcd0097362c025c22b0097021c025c59700970074025cd9b0097124c025c11b009714cc025c62d0097012c055c09d015734b4055c4290157365c055c47501571244055c49b01573a1c055c54f015704b4055c11d015705ec055c0a10157380c055c499015700dc055c0ab01673414059cd0f016734a4059c6170167364c059c47101671214059c58d01672b34059c0f5016700ac059c0d101671204059c5d701673c4419840ab84ce2b3200bc0b3002f2b3400bcc5f002f005c05540b395ae02ce1328acc8157046c055c04b0157343c055c12b015704b4055c32301570c0c055c0e301572b2c055ca73015702cc055c48b01570284055c81301572af4055ce0301571a64055c22d01572b34055c71b01570574055c43b0157113c055c23701572b84055cf11015703d4055cb1b0157016c055c0e701573694055c79b0155039e05980e79b16039e04380e78236039e29980e78c5a039e1e580e78806039e6cd80e78456039e69780e785f2039e6cb80e788ea039e15180e788fa039e09580e7825a039e19180e78606039e07180e79596039e53980e79d0e039e2a780e7823a039e0bd80e788de039e14f80e78932039e01b80e78822039e2b480e799de039e67680e781b2039e0dd80e78dd2039e25f80e78c7a039e28480e79282039e24f80e78a1a039e00a80e78552039e00f821a81c713c4071c4150a19038608d80e18a66038631680e198be038607a80e18056038613380d081932b2c064c4f101932184064c6c507f902ce05980c981ae03260648ad681af099456640b381662b82068cad101a3341417540cf9a1e033e68880cf9a0a033e0d2862e81671454059c12b016704b4059c32301670bc4059c50d01670574059c0d501672b34059c26701672b44059c05b01671bd4059c06901670094059c26515ad009656880258d7600960048024810f04ac043c12d010f0c8c043cd39010f1454043c0b3010f0024043cacd010f0324043c2f1010f1434043c15d010f0354043c415010f2b84043cacb010f099c043cad1010f1aec043c05b010f1bd4043c069010f021c1a640c995c202fe18180bf823a02fe09580bf8b3e02fe15480bf801202fe2d480bf817e032623482d8817f2b3405fc267017f2b4405fc265017f002405fc011017f02fc064c38f01930d3c57340bf8d7602fe00480bf8a2a02fe1dd80bf845202fe14e80bf813e02fe33e80bf95ba02fe4e6817e81672b5c059c265159901060598041959a0106064804196760106135804182020106569804195a201063cd8041808202fe1c080bf942a02fe18e80bf817e033e0678026817f02fc068c26b01a32b44068c78101a32cec068c10101a32b4c068c79b01a30104068ca1501a3284c068ca1701a32864068c6bb01a31f04068c30301a30fbc068c3df01a307cc068c14501a31af4068c2e501a30e14068c41b01a3050c068c0d101af122c31240d18202034614280d186fe03461e9807e817f2cec05fc101017f09ac05fcad1017f2b4c05fc79b017f0e0405fc041017f285405fc31d017f285c05fc6bb017f1f0405fc2e9017f033c05fc303017f) (ReplayFast.packedGroup 6 0x5e6c580179432005e5688017846a005e6838017942a005e5098017942e005e01280178142005e24580178552005e30d801795ce005e26080178656005e19f80178aca005e05480178a42005e2dd80178b66005e512801795c2005e7888017863e005e03b8017959a005e62f801780e6005e05a80178876005e500801781f2005e08b80179a72005e1fb80178786005e1df80178792005e20e80178c5a005e7b180178e6a005e380801795be005e74380178c02005e340801795ba005e3cc80178146005e015801787fe005e29a801786ca005e0a48017929a005e00b806f828615ba02ac04700ab00a402aca1900ab2b4402ac23500ab005402aca1300ab122c02ac05500df0aa4037c21f00df0a3c2b2405595a201560f2805588822b4a023c5a915c100a65708029959a00a65688029807200a62458029810200a601480478112011e3dc8047846a011e1548047832a011e023805584ce0156569805589be015656e805580de01560508055891601562d48055846a01561958055810e0d9a023c4df008f2b7c023c055008f0224023c619008f1ee4023c48b008f08d4023c2a9008f0654023c7bd008f2b7c023c04701171434045c54d01171c14045c26715a5011e30c80478186011e57380478b6e011a044cabd15cd015648d805480530224014c03900530e84014ca5b005300a4045cad10117099c56940818102022e55e8ae681132af457340818072020620a808195960206568808189fe020606a8081891602060408089814202261bc80898b52022611a808981160226569808981122b9a045c1d901171bd4045c4010d15022605d8089882602262db80898672022622b8089895602261d0808981ee021e56f808795ba021e2a4808786ba021e22f80879416021e5028087864a021e01184e081030594040c15d01032b44040c26701032b4c040c0bb15cd015e1e580578806015e6cd805788e6015e23a80579b4a015e6cb8057880a015e214805799ee0202027c363009f0234390404795a6011e5118047800a06f2022c9cd0b1100e629f803995ae00e6016861a804b380c012c0a11c0900461768010803703d400dc41715a5005600a801b95c2006e2d4801b80820aa200ac015003708d456840158472005600880158b5a005656b80158caa00564098ae6800b001400acadf09bd00165708005800a005606b8ad6800b04ac002c12d000b0c8c002c005002b145400acacd002b028400ac0bf002b0bc400ac50d002b057400ac0d5002b02ac00ac01500371be4012400580720016073800595ae00161e18005803600165658005800a011655e8ae6803716a400dc0310037122c00dc12b003704b400dc323003713c400dc41500370a2400dc0e30037008400dc15100372b4400dc2a900370b5c00dcadd0037215c00dc50b00370b4c00dc6430037022c00dc45500370b2c00dc18100371c9400dc5250109005e50a80178cba1aa200ac01b002b02ac568400581ce001656b8005959a001601c80058b5200160188005891600160008005800a00561548015878200560ee801583a20056027801582ba0056055801595a2005600d80159636005600a8017808a005e26680178116005e268801789d6005e0288017811a005e5748017819a005e0238017875a005e00b86f4808b00541fd4017808a005e00f8017877e005e04381b4802b0f0c00ace87002b153c00ac0e7002b380c00acad7002b362c00acd39002b046c00ac533002b18b400acc5f002b2b3400ac0f5002b00ac00ac1e7002b027400ac403002b366c00ac0cf002b34bc00ac429002b365c00ac475002b165c00acd29002b185c00acd93002b11c400ac29f002b126400ac039002b013c00ac15d002b038400ac297002b163400ac4b3002b39fc00ac4ad002b001400ac48b002b16a400ac031002b0aa400ac3c1002b077400ac1d1002b02ac00acad1002b006c00acb1b002b15dc00ac021002b341400acf11002b05fc00acadd002b034400ac02d002b3e0400ac001002b005c00ac12b002b04b400ac323002b047400ac17b002b07f400ac3bf002b0d8c00ac351002b2ba400ac2c5002b055400ac121002b0a2c00ac287002b09d400ac28d002b047c00ac085002b120400ac1b5002b186400ac5d7002b0b4400ac421002b116400ac38d002b2b9c00ac263002b369400ace7b002b288400ac09b002b128c00ac185002b011400ac2cb002b04e400ac007002b005402bc06900af007c02bc4bf00af036402bc42d00af022402bcf9100af298c02bca8b00af26ec02bc5d3041d013e01c804f8b52013e073804f95ae013e018804f8916013e154804f8782013e0e8804f83ba013e016804f9f02013e566804f9ec6013e000804f802e013e095804f825a013e191804f800a013e290804f876e013e133804f9636013e568804f8036013e02b804f82ae013e1a8804f95ce013e260804f899a013e045804f89a2013e1d9804f89d6013e028804f894a013e0278095812a02c67ac80b1877e02c617880b184a602c61a280b1897a02c60a980b1847602c629880b185a202c67c880b1871a02c62a5868880af00e402bc5a900af039c02bcad700af00c402bc48b00af0aa402bc3c100af2b3402bc26700af2b4402bc01b00af2c6c02bc1d100af077402bc00100af001402bc05701630fec058c4cd0163)))) (q (q (q (ReplayFast.packedGroup 6 0x285c001c01f00073414001ce8700072b7c001c01700073d8c001cd8b000708ac001cc5f00072b34001cd39000700bc001cad300073694001c005000703d4001c25b000718b4001c3cb0007015c001c479000711f4001c59700070aa4001c03b000734b4001c08500072b9c001c4290007149c001ca230007365c001c631000706f4001c46f000700ac001c00300670a7c019c1e70067033c019c37500671264019c6ef006700dc019c58d006700d4019c02d0067175c019c04500672a8c019caa5006715fc019cf5900673c04019c4bd00672b84019cae70067207c019c2a90067005c019c0a1006700cc025c48b009702bc025cacb00970f04025c17f00973c4423d40458026011624580458552011604280458a4e011600880458142011600b8045959a011600080458a420116570804582ba01160108045877e01163538045959601160da804587820116027804580e201160e8804583ba0116145804584fe011606685d8806b0d0401ac013006b285c01ac1bd006b122c01ac32b006b021401acae1006b07cc01ac7a5043100ce22780338f160afa017ca2515cd00b66e6802d8b2e109200fc01f005b2b9c016c81b005b0ef4569401f95ce007e00c801f95c2007e16b801f95ba007e2d4801f802e007e566801f8072007e009801f942e007e50a801f8152007e38f801f8106007e133801f95a6007e327801f944a02b200cc0130033284c00cc0470033006400fcad3003f028400fc0a50d45006615480198026006650b8019942a006605080199f22006601c801980a600660ae801995c2006600c801f9b16007e566801f8002007e07a801f805e007e034801f8d56007e023801f8f1a007e02d801f8d46007e010801f805a007e052801f9596007e56e801f9cb6007e6d2801f80ca007e1a6801f80c6007e1d2801f80aa007e245801f9a0a007e048801f8316007e31c801f82ce007e69c801f8442007e1e0801f86fa007e00f803395be00ce573803383a200ce25f803391c200ce0b980338e2a00ce02f8033941a00ce4db81b0805f014c017cacd005f00bc019cacb00670084019c26715a100be566802f805e00ce1338ad0805f2b84017c5a9005f2b34017c013005f014c017c15d005f1e34017c995005f2b84017c05b005f1bd4017cae7005f0154017c2d9005f0aa4017ca15005f0064017c3c3005f2b7c017c3b5005f1a9c017c04b005f0eb4017c091005f01c4017c48b005f013c017c33f005f0214017c045005f07f4017c02f00670184019c8e100670aec019c32900672b74019c4530067112c019c033006b00d4111404580020116169804587f60116022806b878201ae0e8806b83ba01ae14585d880ab2b3402ac0d500ab1edc02ac34d0de9014e05080538d2e011a016c22f15990066264801080270284009c05300270064009c4c900250066023801980d600665708019959a0066029801983460066016801995ce006627e801980aa0066418801982ba00661548019903600665698019800a0066000801986ee00664ca80199596006652e8019827e00665518019868200662458019845200663dc8019878200660b38019832200662e9801983a200660ee801995be00660468019936e006650680198b5200661ac801985a6006635b801983fa006656e8019819a0062029c06b00a73c44029cae100a70154029c83100a70574029cae700a7204c029c2a900a7165c029cacd00a7206c029cad300a703d4029c00500a73734029c4c100a700b4029cf8100a7362c029c02500a7317c029cf6300a7005c029c48b00a716a4029c37700a7016c029c01100a710dc029c57700a72b2c029c09700a72974029c13f00a72a8c029caa500a72884029ca9900a70d04029cf5900a73c04029c05300df08a4037c7bd00df3e44037cd3900df0f04037c53100df02ac037c17f00df12f4037cd0500df2b74037c91b00df0c14037c63100df0314037c4b9039101ae02a806b95ce01ae40d806b95a601ae002806b805a01ae050806b959a01ae059806b80d601be1a0806f81d201be24580dc80d71ee4035c0a100d717dc035c0b300d7122c035c14700f1015605080558a4201560ae805580aa01ae566806b805a01ae116806b846e01ae570806b802e01ae1bb806b959601ae027806b89be01ae743806b95be01ae245806b8cae01ae09f806b94ba01ae2d4806b886e01ae2d9806b9a7201ae788806b9b1601ae115806b9f0201ae012806b98be01ae573806b898201ae512806b944201ae569806b9b4a01ae002806b81ea01ae1a0806b84b601ae0f5806b8f7a01ae069806b8f7201ae316806b8e0601ae38c806b99de01ae682806b83f601ae67b806b8c6601ae035806f80ae01be687806f8c2e01be2c6806f88f201be697806f9b2601be23e806f885201be233806f9b2e01be0b1806f88e201be2eb806f853e01be24c806f806e01be0c5806f802e01be7b1806f846e01be000806f855201be110806f828e01be206806f83a201be0bf806f8e2a01be56e806f883e01be182806f8a6201be05e806f878a3e4202ac0a100ab08b402ac78d008f2b44023c017008f2b5c023c26b159900a615486ae802f00e400bcad1002f2b3400bc0170053099c569401795ce005e566801795a2005e40d801784ce005e6d1801780aa005e2cb80179b9a005e02380178052) (ReplayFast.packedGroup 6 0x9e0cf802789aa009e1728027804e00be0e5802f89e600be289802f8f6a00be358802f8bc200be286802f959a00be072802f8b3200be0ed8352804b01d4569401d844a0012009c0050027011c009ca1300270034009c23700270abc009c5ab00272b84009c48b002700a4009c43d00270ad4009c10100270b0c009c78300272b9c009c3bf0027010c009c33f0027285c009ca1500270d74009c27b00270e1c009c51700270f24009c1fd00270594566401180020046002801195ce004657080119426004615780118b56004624580118786004656f8011877e00460068011846e004602380118086004619f8011810a004650b8011942a0046566801182ca00460798011894e004613280118202004621e801188ee0046161801195ba00461ae801183fa00461e480118a2e00463238648801b0014006c00d00230994566400d80120036002800d9b160036115800d802200366e6800d801a004e69c80138b2e004e00e80139b36004e249801388fa004e50980138072004e57080138b5e004e0238013942e004e15780138916004e1df80138c02004e29980138c5a004e50c80138786004e56f80138472004e0428013804a004e682801380ae004e24880138932004e01b80138796004e69680138852004e6cb801395ce004e2bb80138076004e7438013942a004e56980139b46004e202801388de004e67b8013890a004e68780138b1a004e01680138bae004e01780139576004e0098acc805f0024017cd39005f165c017cd05005f1804017c533005f18b4017cae1005f011c017c405005f33dc017cd0f005f34a4017c617005f364c017c467005f1a04017cf11005f3d8c017c02f00632b2c018c477006314e4018ce5d00632b34018cc5f00631554018c01b032500be000802f800a00be570802f8b5e00be157802f894e00be0b28acc804b0004012c2d5159900460008011800a004657080118b5e004615780118022009656980258472009602e802582ca2b32010c0090c0d00460068011800a0046000801195c200462d78011855e00460088021808e008630280219596008624580218472008604284a680230014008c16515990036002800d85520036010800d80720036012800d801a00460238011891600465708011847200462bb80118052004621e8a56801b0014006c025001b2b84006ca3d001b2b9c006c2a9001b0084006ca15001b00e4006c047001b122c006c3c3001b08e4006c32b001b0cfc006c029001b0404006c3f1001b0ad4006c011001b2b4c006c2c3001b0e1c006c4d5001b1874006c1cb001b003456e4029800200a60798acc804b16ac00240218042009635d804680430014010c5ad00432b84010c2a9004328e4010ca490043285c010ca1500430f0c010c2cf004308e4010c48b00430cac010c33f00430efc010cacd00430004010c00500432b9c010cae10043011c010c05b004316b4010c2d500430594010c01f004313ec010c2650043031c010c0db00432b4c010c51700430034010c3c9004319fc56e401f8002007e002801f8542007e3b1801f891a007e11c801f808e007e2d5801f81e6007e15a801f95a6007e135801f95c2007e32b801f89be007e02c8ade803300e42e6401780723e02008c0110009004e0008013800a004e2d580138062004e312801381e600460808011856a004621e801187e20046161801184260e22004c0011c09001656b80018002001655e8ae6800713bc001c43902f50006000800387862b82000c0a10003000c000c02f00030014000c5b300030284000c01700031484000c15d00032b34000c01100032b84000c01300030084000cacb0003013c000c05b0003122c000ca1700030004004c2a900130cfc004c08500130ed4004c3c100132b9c004c31f00130efc004c1d100130774004c27f00130a2c004c3c9001307f4004c35100132ba4004c0df02a9001601c8005804a001600c800595be00167438005803e00166828005805e001657080058006001600b80058916001600880058aee00165738005902600166e68005903600166d28005802600166c580058b2e001662f8005959a0016569800581ea001612d80058c5a00161e580059a5a001650b80059426001650c8005877e00163008005805600160f38005819e001610580059b2e00162378005890a00162c6800584560016267800588fa001622380059b36001623980058922001624c8005806e001605780059596001634080058552001604280058052001601d8005800a002602d8009942a00267b180099e220026004803395ba00ce72d8033813e00ce04180339a7200ce1a0803383d200ce016803380f600ce2eb8033813200ce082803390620242004c01300130aa4004c33f00130044004c01900132864004cacd001305fc004c06d00130d74004c18900130f04004c57900130024019c23b00671944258402f8b522b82001c003005f16a457040038026000e51d800385a2000e05080038032000e24580039426000e00f8003802e000e50c8003959a000e0088003800600be004802f813e00be32a802f8d7600be56e802f876e00be27d802f95c200be014802f8b0e00be2ef802f8c3e00be3e9802f877e00be229802f95a600be024802f837e00be2bd824480070044001c0390007004c001c02500070064001c48b0007)) (q (ReplayFast.packedGroup 5 0x7e245801f89be007e005801f8656007e1df801f85e2007e315801f807e007e0f0801f82fe007e1a0801f803e01d656e807582a201d63ae83fe800b10f40024017802e029a000c00101e501ce13d80048013002423040718e560012037c009085901b600485d680d7023c002400b80160012026c0010099019e080800480cb005c2984063881e0012030c2390009017e58f800480bb0a84002405982ca001202bc2b50009013e16e800480830ae4002403d85be0012011c001083100862d580048037089c002400f8b5e0012001cae1000700e4001c00100070014001c0170007015c001cae100072b34001c04300072b44001c04900070114001cad30007368c001c04b00070574001c2a900070104001c0d500070e3c001cc6f0007000c007c415001f0034007c6bb001f1efc007c249001f05ac007c43d001f00bc007c03f001f0d04007c54f001f362c007cd05001f1014007c1fb001f0094007ccf7001f343c007cd2f001f082c007cd97001f11bc007cae7001f2aec007c4df001f3a1c007cacb001f13bc007cc5f001f1304007cab7001f3e44007c531001f08ac007cdcd001f00a4007cf63001f0adc007c2b9001f3c44007c597001f122c007c00b001f013c007c447001f34a4007cd9b001f0efc007c473001f006c007c01d001f00ac007c037001f18bc007c67b001f364c007c467001f0084007c07d001f12f4007cf59001f3d5c007c361001f1274007c4a5001f001c007c9d3001f159c007c6c3001f0b1c007c1bf001f0614007cadd001f008c007c295001f019c007c00f007900fe002803f808600fe568803f95ce00fe55d803f80b600fe565803f801a00fe154803f923200fe56e803f86ba00fe296803f83fa00fe1df803f807e01662458059801601660bf829480af010c02bcad100ab0034114404b8092012e0258055959a014e0008053800a014e154805381e6014e21e8053801a00ca025c03915c101262d58004808b0014022c2651599010e566803b84d6001201cc005007303040234035855e0012019c03914b900c601c8232805f00e452c4029801200a6267847c804f096c31640258a6618b200ec00906d9004e004862080230c2c008c6bb008d0036008800d800a0036573800d95c20036509800d855e00362d5800d891600361e1800d95be00361df800d801a004e11b8013808e004e02180138aee004e1da8013867e004e1958013942e004e50a80138052004e3bb80138f06004e35d80138f02004e3ad80138eba004e0808013856a004e21e801380fe004e161801395a6004e009801d95ba007623b801d87fe007600e8025804a009e28b8027870e) (ReplayFast.packedGroup 4 0x1e20e80078d02001e009800780da001e72d80078056001e25980079ca2001e0828007802a001e00380278ce2172200fc00f003f00cc00fc03b003f2b4400fc405003f317c00fcacd003f341400fc597003f00b400fc481003f343c00fc01f004f33dc013c129004f046c013c137004d00ce0078dcc80470f0c570400f959a003e01d800f95a2003e02f800f801a003e2ff800f95c2003e038800f9596003e01a800f801e008e03080238916008e011803387820a0200fcd8b003d00566c58014805b362c0164029806600a2004cd8b001100f66c58d9a807700ec56640339b1608aa012c0030125007e012801f880a007e67b801f9a1e007e694801f8c2e007e6c9801f88ce007e2f9801f85fa368a00dc999008d0066229801a802b2b4c00acda3002b101400ac62f00dd00464ca801195760062001c00300232b84008c04300230114008cad300230aa4008cad100231aec008c00d0023004400ac7bf002b092400ac03d002b07d400ac29b002b2b9c00ac209002b00e400ac00b002b2894019400395c2000e021800395a2000e02480038a2a000e15480038096000e00180158072005600a801f959a007e02c801f8002007e02a801f800a007e573801f8d76007e006801f81aa007e20a801f89de007e55d801f8f7e007e017801f8492))) (q (q (ReplayFast.packedGroup 3 0x1054002c017000b139c002c4e9000b0324002c135000b0fd4002c069000b17b4002c51f07e5000e00680038066000e00780038042000e566800380ba000e03080038002000e02b80039b46000e01480038b2e000e01d80039a0a000e568800395a6000e202800383f6000e2238003807a000e2398003803a000e01b80038022000e7b180038982000e02780039f22000e032800380ce000e3278003800a000e245800398be000e00d800389be000e017800395c2000e788800395be000e74380039236000e48c8003876a000e001800780d6001e31880079a72001e1e08007877e001e1528007803e001e0eb800782fe) (ReplayFast.packedGroup 2 0x104002c48b000b317c002cd05000b165c002cae1000b3c44002c023000b0164002c05b000b00e4002c053000b0ed4002c019000b05fc002c35d000b0efc002cadf000b0094002c00b000b018c002c3c1000b07f4002c103000b34e4002c565000b0134002cacb000b0f24002c051000b0024002c031000b)) (q (ReplayFast.packedGroup 1 0x2b44000cacd00030184000c0010007015c001cad300070044001c003000b2b74002c073000b1014002c04f000b3e44002c067000b193c002cda3000b) (ReplayFast.packedGroup 0 0x2b9c000c00d000300cc000c02100030174000c03b0003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x200000100000000112000000100000060020000200000000a10200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000100000000112000000100000060020000200000000a10200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x200000100000000112000000100000060020000200000000a10200000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 57, 59, 93, 113, 125, 126, 152, 181, 184, 188, 224, 249] 0x200000100000000112000000100000060020000200000000a10200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 46 ≠ false
    have hv : Q7.OrbitH7.ext p d 46 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 62 ≠ false
    have hv : Q7.OrbitH7.ext p d 62 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 63 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 62 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 76 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

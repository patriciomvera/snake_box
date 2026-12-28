import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c668cb)) (.fork (leaf 0xd619431843) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023846f8d9)) (.fork (leaf 0xea1cc32835) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21a432849) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xda19416825)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e23a472869)) (.fork (leaf 0x15e27c4888f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xced96242)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c4784f)) (.fork (leaf 0xde1a433847) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x5b036)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbfd782ee)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be36c6985b)) (.fork (leaf 0xde1ac3384f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc56891) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12689c)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a23344684d)) (.fork (leaf 0xd219422825) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15629c51883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da3a4728e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x125643274))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb6d66234)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21b43584d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x20230440841)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a22c448889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x124818)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a233c64851)) (.fork (leaf 0xd219c32849) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x18620c21803)) (.fork (leaf 0x1d22e454889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee39c53867)) (.fork (leaf 0x11e23445883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc758723e)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1141dd)) (.fork (leaf 0x1e61dc39833) (leaf 0x13683c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c5b8a7)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17627c4d893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xe45c124e)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1121cb)) (.fork (leaf 0xe61ac31843) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e4748d9)) (.fork (leaf 0x1c22844f899) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1d42a835) (leaf 0x12163b272))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb2d5e2ba)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae34c63897)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2c4578a7) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x12223c46889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd2d9e33a)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x610a212422843084)) (.fork (leaf 0x15229c52889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239c63867)) (.fork (leaf 0x18624c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc357f2fc)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x108a0f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ee35c5b897)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f63cc59873)) (.fork (leaf 0x1422644b889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12781e)) (leaf 0x1111c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1021e434859) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xbbd702de)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23646b859)) (.fork (leaf 0xda1ac2682d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023c4778d1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdb5af24a)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a233464851)) (.fork (leaf 0x1d21e434867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762bc558a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15a2444688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xba15429845) (leaf 0xcad8e240)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13783e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63cc5d8b3)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4d88f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xe6dc638a)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b63346588b)) (.fork (leaf 0xd619c31843) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x112a23)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21d432835) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb0d5a2b2)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e636c69893)) (.fork (leaf 0xda1ac2582b) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee19c1b827)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19e27c4788b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd0d9a244)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1bc33847) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x72064)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x12622c41803) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11e80c)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f636c6985b)) (.fork (leaf 0xde1ac2782f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c457831) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdfdb824c)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1da3746684d)) (.fork (leaf 0xda19422825) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb8d6a236)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c23646b859)) (.fork (leaf 0xda1ac3282d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16625c49883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd8daa248)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e234467851)) (.fork (leaf 0xe21a433829) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x19222424809)) (.fork (leaf 0x15e2b45588b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15623c45883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x120810)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c237c6789f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1722dc5a8b3)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14c691520))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xe5dc4250)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a23346288d)) (.fork (leaf 0xea1b434865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c48821) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e639471863)) (.fork (leaf 0xf21dc39867) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb4d62234)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x9611421803) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2c45782f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14224446889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xd4da2246)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e2344678cd)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622a452889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ce38c63867)) (.fork (leaf 0x19224444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11f80e)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61d439863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da394568a5)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1722844c889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe2dbe37a)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de344678c7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea394628a5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13c848))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xbdd742e6)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ba36c6585b)) (.fork (leaf 0xe21bc35867) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xca13424845) (leaf 0xda1ac32863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x16e27c4c897) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdc5b1360)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21c434865) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622b45282d) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19a2b44680d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x121892)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be35c6785f)) (.fork (leaf 0xfa1d439865) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee39c6b8c7)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x129822)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19e3346584b)) (.fork (leaf 0x1c61ac32863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ea1d439835) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc728e3)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e635c69853)) (.fork (leaf 0xde1b43582b) (leaf 0x106605262))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xea1941a825)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239464869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x122814)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ce1a433827) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x6604c)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x20220438861) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc0d7a2f2)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1de1bc35867) (leaf 0x11161b434))) (.fork (.fork (leaf 0x103145) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc56831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x145683504))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdf5b724c)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ca1a432825) (leaf 0x12c828))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c629c51883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239471865)) (.fork (leaf 0x1ee1dc39837) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb7d68236)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1b435865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xda19426845)) (.fork (leaf 0x15e29c4782f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de39c678af)) (.fork (leaf 0x13625449883) (leaf 0x142854))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd7da8248)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c234467851)) (.fork (leaf 0x1d21a433865) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1322240c809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19623445883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc7d8830e)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61cc29833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17a2ec568ab)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x128820)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ca1d432863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1822844f891) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x11a804)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee35c63897)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x720dc1a833)) (.fork (leaf 0x17e2c45788f) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1da3946686d)) (.fork (leaf 0x16224447889) (leaf 0x141852))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x123896)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c668c9)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x640a813024043084)) (.fork (leaf 0x1722a453889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de39c71867)) (.fork (leaf 0x13224444809) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc4581300)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11462126a))) (.fork (.fork (leaf 0x107147) (leaf 0x1f636c5d89b)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e638c59873)) (.fork (leaf 0x1b22644b889) (leaf 0x148689510))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe25bd24e)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239452865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbcd722e2)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f63746d8d3)) (.fork (leaf 0xfa1b43282d) (leaf 0x134838))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023c4748b1)) (.fork (leaf 0x16a25449815) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdbdb035e)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234466891)) (.fork (leaf 0x1d21a433829) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xba1540e815)) (.fork (leaf 0x1762bc5582b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e23a473869)) (.fork (leaf 0x19a2b44688b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xea15429815) (leaf 0xcbd9031e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21d439855) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1be35c678c7)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe75c738c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b633c6588b)) (.fork (leaf 0x1c61ac33863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1d432855) (leaf 0x139842))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb1d5c2b6)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c63897)) (.fork (leaf 0xde1ac2582b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd1d9c244)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ce1bc33827) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x79072)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x18622c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc2d7e23c)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f636c6585b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de33c5788f)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f63cc71873)) (.fork (leaf 0x110197) (leaf 0x146685508))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe05b9370)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 13 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ca1b432825) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da3a472865)) (.fork (leaf 0x1021e43a869) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xb9d6c236)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1b43584d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x114a27)) (.fork (leaf 0x16626c49883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd9dac248)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a433849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xba1340e80d)) (.fork (leaf 0x1762b4558a3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239c728a9)) (.fork (leaf 0x19626c45883) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb215429845) (leaf 0xc9d8c240)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11862926c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x10c15f) (leaf 0xe65c5388)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba3446688d)) (.fork (leaf 0xda1a432825) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1c22844f821) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21dc33837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2c45782f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16228448889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xd5da4246)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c66851)) (.fork (leaf 0xe21a433865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12620c09803)) (.fork (leaf 0x1722c454889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de39c63867)) (.fork (leaf 0x19226444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc658523e)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x10f1dd)) (.fork (leaf 0x1e61dc39863) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17e2dc578a7)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe35bf37c)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be3446788f)) (.fork (leaf 0xd219c31847) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x4e01c)) (.fork (leaf 0x15e2a4538a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea39452865)) (.fork (leaf 0x1021fc3785f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11d88a)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f63746d85b)) (.fork (leaf 0xe21bc3582f) (leaf 0x110619430))) (.fork (.fork (leaf 0xca15426845) (leaf 0xee1cc33863)) (.fork (leaf 0x1622bc568a9) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144681286))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdcdb2362)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635c69893)) (.fork (leaf 0xf21a432829) (leaf 0x1318b2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2b45288d) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d239c64869)) (.fork (leaf 0x15e2444788b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcdd94242)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfa1d439835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ba36c668cb)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe95cb252)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e3346588b)) (.fork (leaf 0xd619431823) (leaf 0xeadce252))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023846e8d9)) (.fork (leaf 0xea1cc2a835) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63cc6d8d3)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635c69893)) (.fork (leaf 0x1d21a432829) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a472869)) (.fork (leaf 0x19e27c4888f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcf597242)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de33c658c7)) (.fork (leaf 0xde1a433827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x5d03a)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2022043f861) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc05792f0)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f637c6d85b)) (.fork (leaf 0xde1ac3382f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2023f44087d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x145683286))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdedb624c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ca1a432845) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x110a1f)) (.fork (leaf 0x16629c51883) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d2394718a5)) (.fork (leaf 0xee1cc33837) (leaf 0x125643484))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11b806)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21b43582d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xba15426845)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x340580a012223846010) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x124898)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c234467891)) (.fork (leaf 0xd219c32829) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12222408809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ce31c53867)) (.fork (leaf 0x13623445883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc758730c)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61cc31833) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1622bc568ab)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b627c4d893) (leaf 0x1458da))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe45c1380)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19a32c6288d)) (.fork (leaf 0xe61ac31823) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4c821) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce394718a3)) (.fork (leaf 0xea1942a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xb355f2bc)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622bc5382f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da394668ad)) (.fork (leaf 0x14224447889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x123816)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12f82e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2402803004003004)) (.fork (leaf 0x1622a453889) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de39c718a7)) (.fork (leaf 0x18628c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc3d802fe)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c436869) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x17e2ec4f89b)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e638c69873)) (.fork (leaf 0x1722644b889) (leaf 0x148689288))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12789e)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 14 1 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x20238460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239462865)) (.fork (leaf 0x1021e42c839) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xbc5712e0)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c4c859)) (.fork (leaf 0x1da1b43584d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba16c2a853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023c4748d1)) (.fork (leaf 0x16a2644a893) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdbdb024a)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c234466891)) (.fork (leaf 0x1d21a433849) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762bc5588b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19a2444688b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xcb58f240)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf21d439865) (leaf 0x1378be))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1da394668c5)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1be2844f89b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe75c7250)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b633c658c3)) (.fork (leaf 0xd619c31823) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023e47b8f5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21d42a835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb155b2b4)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be3646b897)) (.fork (leaf 0xde1ac3182b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd159b244)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ce1dc37867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x7506a)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14622c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11e88c)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13583a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc48831) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f63cc718d3)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x146685286))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe05b924c)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 13 6 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ba3344684d)) (.fork (leaf 0x1ca1b432845) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021e43b859) (leaf 0x13b846))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb956b236)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1da1b435865) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1de33c5786f)) (.fork (leaf 0x1a625c49883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd95ab248)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c48851)) (.fork (leaf 0x1d21c434867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2b45582b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d239c728c9)) (.fork (leaf 0x15626c45883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x120890)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x10815f) (leaf 0xe65c5250)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 11 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a23346284d)) (.fork (leaf 0xda1a432845) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822844f821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21dc39837) (leaf 0x13a844))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc4782f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3345686d)) (.fork (leaf 0x16224446889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xd55a3246)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c66891)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x11620c05803)) (.fork (leaf 0x1d22a452889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce38c53867)) (.fork (leaf 0x15226444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11f88e)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xea1cc29833) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3945a8a5)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b22844c889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe35bf24e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x87)) (.fork (leaf 0x1ca2b452825) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea39462865)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11d80a)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f63746d89b)) (.fork (leaf 0xe21bc3584f) (leaf 0x110619268))) (.fork (.fork (leaf 0xca15424845) (leaf 0xde1ac33863)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x143856))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdcdb224a)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21a432849) (leaf 0x131832))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2c45682d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23a473869)) (.fork (leaf 0x13e2444788b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcd593242)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1d439855) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1a233c668cb)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e26c4781f) (leaf 0x15069928c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1298a2)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b6334658c3)) (.fork (leaf 0xe61ac33863) (leaf 0x12a824))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023846e8a1)) (.fork (leaf 0xf21d432855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc738e3)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e636c698c3)) (.fork (leaf 0xda1ac3182b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1d239454869)) (.fork (leaf 0x15e27c4788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x122894)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ce1bc33863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x6a054)) (.fork (leaf 0x16e2bc538a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x20220430841) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc157b2f4)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x107145) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc54831) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ae27c4b817) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdf5b736c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a3144684d)) (.fork (leaf 0x1ca1d436865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023f46e8bd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da39471865)) (.fork (leaf 0xfe1dc33837) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xb8569236)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c23646b899)) (.fork (leaf 0xda1ac3284d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xea1942a845)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de39c6786f)) (.fork (leaf 0x13625c49883) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd85a9248)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e234467891)) (.fork (leaf 0xe21a433849) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x15222414809)) (.fork (leaf 0x1762bc568ab) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13623c45883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc8589310)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17e2ec578ab)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1288a0)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca19431845) (leaf 0x12b826))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1c22844f891) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ea1d432835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1de2fc588af) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1da3945686d)) (.fork (leaf 0x1a224447889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x104159) (leaf 0xd45a1246)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c2344678cd)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22a453889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee39c71867)) (.fork (leaf 0x15224444809) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc4d82302)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0x114621440))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2d4568a5)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe2dbe24e)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x85)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x104a07) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xbd5732e4)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c6985b)) (.fork (leaf 0xda1942682d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x13e2644b893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdc5b124a)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233448851)) (.fork (leaf 0xe21a432849) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xea1541a815)) (.fork (leaf 0x17a2c4568a5) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x121812)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21d439835) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1de39c678c7)) (leaf 0x16e2cc51833))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1be27c4d897) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe7dc838e)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0xe619c31823) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1822844f899) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1d432835) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb255d2b8)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be35c69897)) (.fork (leaf 0xd618c2582b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10ca17) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc5388f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd259d338)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ce1dc33847) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2bc53827) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3a473867)) (.fork (leaf 0x14624c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc357f23c)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b632c4d85b)) (.fork (leaf 0xde19c2782f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1be35c4f897)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f63cc69873)) (.fork (leaf 0x13225c4a889) (leaf 0x144858))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe0dba24c)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 13 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ca19422825) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021e43a859) (leaf 0x128649276))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xba56d236)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1b43582d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xca12422843) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2023c4778e9)) (.fork (leaf 0x1a626c49883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12581a)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21a433829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762b45588b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d239c72869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xca58d240)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x17e2ec5b8b3)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14227c4d897) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe6dc6250)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ca1b434865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c629451883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1dc39867) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb6565234)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xe21b435865) (leaf 0x133836))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1722dc1c837)) (.fork (leaf 0x1de2bc558a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23bc678af)) (.fork (leaf 0x1a228448889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xd65a5348)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21a433865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x14620c11803)) (.fork (leaf 0x1d22c454889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de39c53867)) (.fork (leaf 0x1922a444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc6d8623e)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1121dd)) (.fork (leaf 0x1e61dc39853) (leaf 0x115623444))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de39c578a7)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe3dc037e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de3446784f)) (.fork (leaf 0xd219c31827) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x4f01e)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc3783f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbf57723a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1bc35867) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023c440871)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16e27c4b893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdd5b324a)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b635c69853)) (.fork (leaf 0x1d21e434865) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x7a0d416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d239c54869)) (.fork (leaf 0x19e2444788b) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xce595242)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe37c6789f)) (.fork (leaf 0xea1cc32855) (leaf 0x138840))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1be36c678cb)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14785e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe9dcc252)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd8e4c9899b06c62922121c24314850da628084ec847f08fc52143678f2e1db21b2c8870391047608e863b149109261248a4286c70fdc24b433b839a0b943ed884e867329242188439010a11840e542db85fe0b6a198c89702e62272197c1ed0dd218b4313432d9482049410a432b8c921aba193c1a104910c4e3f288968623227c57c889c861f28544f5899914510bde39d86d50f550bce39c82e485db1e0c3c28a5885d7212c57b884e85d329344ef8b0313b50b9e51e807904aa02c2172c85b10aa0732171c9fb14990b86522857710b620ca16fc52309cd0b761b38369038d0b6e17b81c685b3192448e862685af1ae456f86b285ab0f0c51e42d3855a0b1e1af835b038d0b1651e83cd058701bc05642ad85f20982155c36506c6071a153c33d0686072a152cebb1d9508be1178d18854708bc68b42a1845e345214fc22f1a250a761178d1083f707ec618429b83f630ba14cc1fb18590a5e0fd8c2a852b07ec61442098412308a149c20918410a461048c1e851f082460e428d8412306a106c20d18090a2e1068c02850f08346004285841a2ffa141c20d17f908a61148baa850308a45d4427f84522e9a13cc2291749037606e8b8c8447088c5be427584462dea112c22516dd081e1128b6c83ff2d7c0ff820716a109c60ff8b4c84df0bc424d426187760ea212dc6b9159a1ada126ca3d007e02b211dc6430d6d08e635e86330d0d08d630a861714b108ce52487c712d62512030c061038d08be68680011a1d08ae439887514b1089e0378064842f05f4344402b948a0c6c0158322841b2fe40f68bfa8413305c60c813382662902102cc07150630220fecc330cd630d20fdcc2503e2309a005c00b17c22f42005c22b045e08a45d6820b173e089c5c882231706085c0fe8205041208340fd800b1d923b1c589400b80162c820fdc1fb165d08361068b38841308245a34205840a2d5a0fec1fd16cd085e10b8b74845f2ebc5df422b97822f3a0ffc1ff1676073c59e41ff83fe2cfa114cba103de2e8a105c0dd044e2e3a06ec2290456082c10381ff16c22d8c5ad8b4f16a22d2c59f80dd167908ae1128b708453088c5bf4227844e089410b8b72844f088c5c0422596d2000c5b5422396ee07445bc421783fa082c5b241fd840a07f45aa4205841208145a24209841a082459b420d841a085c7638ec51621085e0058b1e841b07ec596420b83fa081c5a941fd840a07f45a142058412081459a42098412082c7628ec3161d082e0058b1c841307ec595420783fa07fc5a041fd840a07f45994205840a081c7618ec11619081e0058b1a840b07ec59441ff83fa2cc40ff82051d7e3af4584420580162c5a0ffc1fb164907f60fe81ff1d823afc58541ff80162c620fecb2703f728e4591400b946a2c52004c009158a002a0fcc0091586002a0fbc0091582002a0fac009157e002a0f9c009156e002a003c0091542002a002c00514d2001a0f8c00514ce001a0f7c00514ca001a001c00514c6001a000c00114c2000a0f6c00114be000a0e8c00114ba000a0e7c00114b6000a0e6ca3b146e29520e5ca39146a294a0e4ca37147629420e3ca351472293a0e2c00b146600220e1c00b146200220e0c00b145e00220d8c00b145a00220cfca2700150676508800a8337283c0054199941a002a0cbc9b5001506564d8800a832326bc005418f9216002a0c6c9090015062e483800a8313241400541859202002a0c1c7fd000d05fe3fd800682f71fe400341798fee001a0bbc7f5000d05d63f8800682e71fbc00341718fda001a0b7c7eb000d05b63db800282c31ec400141538f5e000a0a7c7a90015050e32f80068283196c003413f8cae001a09ec655000d04ee32980068273194400341378c46000a09ac5dd000d049e2ed80068247176400341218bae001a08fc5d5000d042e2e98006820f174400341058b9e001a081c5ad000504062d4800281ff168400340ed8b3e001a075c59d000d03a62cd800681cf165c00340e58b2a001a071c593000d03862c8800681bf159400140dd8ac2000a06dc0070abe001206cc0070aba001206bc0070ab6001206ac0070ab20012069c0070aae0012068c0070aaa0012067c0030aa60002066c0030aa20002065c0030a9e0002064c0030a9a0002063c0030a960002062c0030a920002061c0090a8e002a060c0090a8a002a05fc0090a86002a05ec53f001102ee29e8008817314cc00440b78a620022054c52f0011029e2968008814b0fcc00440a387e20022050c2e900090276173800481370b8c002409985c2001204bc2df0009025616e800481270b6c002409185b20012047c2d70009023614d800081170a4c004408982860012043c1410009021609f8004810704f400240818276001203ec137000901a609a800480c3041c000405f820a000202ec1010001016e07f800080b3027400240578136001202ac0990009014e04b8004809f024c002404d81220012024c08f0009011e04680048083022c002403b80c2001201ac05f000900ae02e80048053016c002402780b20012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xe0452345dd83e2198a2edc1d100c902ae0558a3c816b02d451e40ad815a28f2057c0af147902ce0598a3c86370c6c522402d839e00b218cc319148910e621c8a48886b10d452444338866292221bc437149105160f8814489ab07d426a40638006018a24cc4991495124e2498a4a892f125c52545d9892a292a2ebc1ed0c4d083e1078a4084230844520421384262902191c32314890c861908a44863b0c7452245d58936292a2e9c945149117464a38a488b9f252452445cd905e29122e5c1f9145117264198a448b8f276c52645c593be29322e1c009145516fe4eb8a4c8b7b1dc452145b9927e29222dac9e1149916c64ee8a4c8b5f276452644e989d22932122c2451485091e1238a428b5b181c51f45ab83a216c22d4c60b147d169e3008a3e8b4b182451f45a18c0628fa2cfc605147d15e63b68a428a831da4521446d80121502233c46708da295a143cafd106509fe52489930a0a136201fc03f0af22912112c28704fe2fc45e08bd117ae2f145d7822484ff09fc5e08bc5175e08922cecdcf091237422cdca430ed62b9c3b7459986060c240e3459798ca1b14633459591e2200442745938806071a2b7c1cf1006162c2b7423b8d7a08ea2c8c2d702761b040e6457f8932292a2a7c54f16b90f561ea8e8e8afb0f54746427f84fe2f722a1c543171114f629e8b9689ef087410d8a4503960ae427b83228ae706b429d456d83be2a140f1456b9afe0d146c0453b83a20d7c29d4569949612a426283f70931025e522831b012e0c721d7c2c7077e0eba2b3c00503951596679827d19e1158e6628ca9194115866bf885d1b010c7e18f8a448abf02b451e455d8f2e1da22adc5e90ed11566522832314da0c7a16ac2d50499155e525840b098612422aac84f05d61fa422b455393d6279c52c449189322aac248455194920af4289843085bf0b7c5264349947a02d453680b084fb1e6c521827d1481083652182590481082e0aa8240841304742634205871a291a0fdc1cf0add03766bf83491b01002e102855103f608241118c15041a002c5d780dd176e2f045e4400b9782082c5e58bdf00162fda2a8c1fd187d08166288c4f0aa20814620455184463044149829b051707f461e42238516154413f8bdf0446082c5e6455197ea09fc5ed8bd084ff088c5e08bc8844b07fc5d9422383fe03745dc41ff84fe15442a98223044a153c0ff45538a862e2a2a8c53d1731153e5ac858f16b5153667f80071a01152e69c80051a7515266a385491a8e0bf46a44549948a20146a44547947e37fc47e8e008a8b15145248e5f132e39822a2ce5f095639821eac3d51d16141474443d587aa2922140ceab03f23ab2114ceb300123ad2105c0dd177a08a429e820b1739037614085450a8603722a2c53d1735150e5c28a3d00f62e1a29fcd2b0fd234b229ecb9308462e5229dc07100c914de32186b48a6b214442581750b060732299c85f10c607321abc35710ba2912298ce4308d6391207fc6b3027603fc0e6452f947e047c09386028a5b0d6439d839482771abc09d86b286b31cf439f82e4869f0d641a781ca89a7290409484d2842b0854520426f94961304137452b8a0a2922292ca3f0bd214863cb86008a0b27bc2828a4c89ef291410c821b043e072c1a584f714ad147e0d181a5038d146e25084ad14ad14263f388a089fb29dc0f044fb843604540f144f98a16087c0ef44f7948a12841a6832289e7069403244ed8436068c08681e289d7118423181ca89cb062c0a7819f14b1138e2098411038d138643888770399137e51f8605020e180226dc2a7063913664a08a4889af22841b8889689a7086c10944d1843a072a267c07901591336721896f1c89131e0ee8a7303c112ae2558a4a822f045c1ba44bd8dae1b4c52c436591120d92247c80703910f561ea8a46891b1adc56486b4891322cc45681cc8907144c1bd4481872e275a017c02f14790fb647983ec88ff31ac640447d996a088465b447b91e2234a23cc9fb11021f9423bc8a1159e226a237ca430cce1dca234ca4b080e1196260844486d30ffc1b4444f8fce26941b5444d898611120b0c7e102c2227a120c2411485112e33684498c5e189a1f6c7a507d9111e5258491157212521f4ca4b09820fa2222c4911495110e08281210c0d110673981f51ce910ee54d824086c70d8c5254371823e0dc2217ce431c8a25f44bf81cc87c71f9c4fd83e2884b276c57889e0874f0eac55983a68847171c51f44219b4636da20dce0b03e638321f8ce9507e1103e20384e6880b2ad427643f387fe13a21d0c3a11d3d0fc61d08e9c87bf0f7c52343ef92d2259c52c432f8cca192419743ed943628aa1f2c3e50c0d0fae522817902fe20b21f2cac90c110b0616083e487d30fdc24843e7943a27dc3ce8a2a87cb1f2452441418286050433f43e3872e225a1f0c50309d50f7e1bf8aa707010f6e35f86c314b10f6672184651c890f5674485151d150ed64d5849087632144566884e874722bc52c43a19d3207dc74d439f8dfa1bec0e4439791060e5a1cec6c30d7a0e2c19881cc87371db45788772873323ac44f4397910207221cac85710b229621c7c68115c619fa1c5c9f513f229621c3c7e1108d0dd621a8aa7086d0d8e4cd83631576124a1b4ca4d034e0da21b9c89f160222621b8c18303990dae4248afb108d) (ReplayFast.packedGroup 6 0x91228bc5170a551c26434886514b11c1e52486c70c6d1c165248639132e1742381c77b08dd1c063bd866d0ee90afe15f8a468df32914258803d063508461078a87042106fe0e486ef03f506f60df81bd0cc51bde3bd86670ee911360a6844c8deb131426088468de703f407d8a568de319d40aa85408bef150457285f68ddf19cc33881c88ddb19d424946df82a2071a1f7ca4914b20fbc4c585d28dbb1f043ea85fc8db7267c36186b28db309dc12540ff908e212c0b880fe8cdb19bc33681c8826b049c09a85fe8daf15d40fd46d587fa0fec0e346d38062133a0a3c1c70a3e051a366c27d0846169a096c12d0be1051e08781470be11b2e18e8aa5064100ae4cb802a8c6f29242e785d10f8e18dc0e641798ba205e426c45938f8617f201ac4a70b2500a6014803501651b2612a81a104951b1e4b5896d03991ade20683f7080e2924356c9ed0b5d1aae0d681ab0cc51aa613e82770bed141628185050b5d19ee17c867a8b27124c54785d4880310042c944cf947a098c26746a584e60a2452b46a385620aa20a5c031029600b2350c1bf037a071a34fc2b505511a6e03c837a8d33291415e84b70635145603683ec8a0b141428a8a488cf700cc0af802c8cef17842d543d387a6291a331c30b061a071a330ca3d007e0f3c056865f80f2291a32ec915122e072232dc9150fc217f21e7c65b079e291a32dc8d91489196652186670ef616f2187c4a714960fdc13741f991ae07e43c2830e8caf28f4079807501610a8670d8df7054119566e98de48c1736ac6e246099b5636fa303cd851b3518166ad8d6e8a9b356c6ba45498a9a1522301ccbb19a1180665d8cd6852b0a546524565991e32922adcc8f19550a361468c8083fb07f462e454f988a31722a5c1fd18ad15166228c568a7f14fc3058dac8a7f0a743048d9c853b0a442b28d86852309e42a58d7084f314fc13c8291053a348a29fc53f1ab909e622582790c0e33a2225c39d0c0a334a1cec2f70c0632f217bc2950c02329a14ac2950ab63242155c6bf0d820e7214ac28d0a9e320a146c283052a31b2141c1fd051a3162113c1d100260aac11341fd850607f4623406583a201bc0dc8064800f1e0c00382f6888307b448b86fb08950a964d687d284e328243e841ff83fe2f5c138854517d90a0e0ff8283054a2f621eac44107a9151e2a383d48ca738fc72846519c82393a327ce3f1c9d19367108e328c97388471846479bde14f2322cdcb1bc119066e68dde8c7f372c6ef463b9b4636e2313cd7b1b2118966be8d908c4735f46c94621853e359a117ccdd045d187e66f822e8c2f32c466346159966332214dcc891935002e0058c788527002c63b41ff852607fc5da429397622f1a114cea104510a2e7508ea68447088c63042758446317a005c2230016318a112c2751891088e30a828b05360a4c11282231825185613a8c4c8c1b09d462542299d4a08a21d0ce9707410f5674283d48afb3a042be44419cba11022a3ce5b0881150e72b85428a7b37f429e42a39bf60a8a20dcdf90836151c702441b88363842305cd990c13360c2b2cd6d0a9714fc6ac429f9a520a7a14ccd2705310a5e69282968a933484148453f853a15242a58d1f0a7e34ba2a5c54b1a7915262a48d4a845f33bc117428f99da0a3a142cceb050915366738278853b181c14e854d19ca159467a454d8a9a340a303cccf0c0b32e4301cca30c0332342adcc7f0a9f31a414acc55051b07f4621428397d609c20fec54503fa0a541468c0b17d20a0a0fec1fd186d15165ea82a597622f0a103cb4b040d0a065a4820684530a9411482811d6108a61148eb8854b0a942a282811d5d15161148eb68883110473885451ccd11062208e7a8a87150c73785451cc9150e2208e788a7b14f42a38e088a7b106c70a42a38546151c70342a38836384a150c2a10a8e380a150c41b1c1d0a7e14f82a10a7e34da150c54b1a890a7e2a48d5285330a6414f853f1a690a7e2a58d42853315246a84297852e0a6429f8d328533152c6a042978a92353a148c291052e14fc69842978a9634fa148c5491a9908be11782910aca33f2148c54d1a150a3e151828f0aca33ea147c54d1a110a1615082850aca33e2142c54d1a0d09e614f82790aca33da13cc54d1a0909d613a8299044a303c148427583fa30ea138c271052e0a3c1428c0c84e307f461c420784f214f42a18275040e09c42a7449b807e28f224ace69098a39aa095c9170c621ba42eb406194962884521849509360594030410983da056c0958108841b290c0aa820c8a6f1af429b453983a201b403244fd94861e5c2ad44f3948628842ad41158436045427e84fa889307b422443ed83a213ca08bca4908c6045a0acc1ed02b204b4084400980120fb21f3c00907cd0c9e5218255064d0fae52689ed122a276216cc1ed05b10a1e0bc8a4502fe0a1c1f544918922292a1e0c3c103f212b429c4443888628fa1bac37514910cbe48e832e87370e6c521409f83de027a273c4e7149913be2778a4c8bff001c3d5437b86f6291a2fec0010f7917ee4a18a488bf307e429c40b1816228f22fbc76f148517d63b58a428bbf07bc2ef42a980020aa22d1c0030b4507ce0f9890c8be720dc5224431886229222f8c1ed02110de61bc8a4686fb0df4523437f86fe291a1c1c383148d0fd60f983f48703))) (q (ReplayFast.packedGroup 6 0x28f217ec2fd100a2912491cca9197d0796289807903c9134610d84d0924328f401e82630155247e04f821d148111461ae850309e10256228809508b11b4e51e83bf0da628f248cc87910fa0722489c03306351dde2528776921b068427c43e587ca28fa485c47114ad15be334856e921309a412a836786ce290a18fca45063e2a8c18e465f8cbe28f226dca45094e136a27bc4f7094e2912483cddb1c9637ac71d82a3120b20cc71645cb8efa263c2e5490380f2291a480caa306fd23f6261845091eb130c22c48f38bda17ac0e448ef8f520ec2096c15b0259238e1e7837e91b3290c2f688d891bf04742dc42c191d6225a15fc2bf0582291246ec6e511b9236606480c511b2290a464c8c9149113de27b8a4491bb2304520407b80f628f2365c7b50006072a27bc6cb007213da46cc77b0cda17d2464c5fb15b2173a463c03909b7291417884da9183043410d84c691771f942fe48b9821e098c0ed48b7948a0f3437c48b5948a00e4457c3cd10cd228e52186e50ef6166a449c26903b5223e5228355079a222e01c831c8a1323ac284487f8cce0d9a43bc03903951ebe52481c90cba1eba43ac5e9147d21ce48789fb13c521c62f48a3e90df35ac6c48d8b0ac2355c302486d877e0d8438c4869949a14a443d85b08edf1e3c3b74867948a0af4253831a8107076c04181de90c7291415b832290bf16342cf4859894e292431c89970d011bde3cb86f690a3265c4c985d905e229121f9ca4d09fe0fca2a8ca49094e1542422c1ff17a11406280878c90830b1c392483f8bca19bc41ec5890dad1e7e4d2832b0f3e0daa41dca490f8609fa18cca4506322aac190473d8a060dea1b3c5e906cd1c760f881cc8e3719742c9464785821ef42fe460d933e21643a3428185021c722a4c71b0c8d0a8639e871b0541106e38d841a892b125430642798e5a1522103c4950e5a081c13c8d74852f1cb414b439d892a081c1ce8cd685331cb414c46218e5a188213ac49504e9089624a822483fb081c24a81fc84471254111453f840e1cb424a853f1b7d0a4624a872d040e0a4214ac495040e0a5217bc495040e0bda14ec207092a1cb414e8d9a8a97081c24a854a88971254103844a906f081c24a839d19a10a3624a820705190a0e24a8207050507fe24a820703fd0a6e005829a8a8f0a042a343d585020f522a1c2810a85193639e864c8c971cf432542a38e360a8a29ec71b1be214f241ac73d1c3920ce39e8e1e85830b045234831825e17c22aec55d148520be0988212905b058c0b281c6904311f466143f5867e0fd452b481d816629ac05848178132072a3fec68915b21a0a3fdca4b0992057c22247f9947a0f0c3fbc03301591fd62c689a5108d1fce65a8231196d1fc6522834300720c8217dc2f505f6071a3f7ca4700f2144c1bc43df948e0efc1ef47ed823a18e40f142479486057413b82468fd7390c3da8e448fb3081c24a82830b2e11fa3eac4b102aa1f4e2498abb0bb10cfe19f834114ad1f4640687cf91d6234a2bdca3d015e29cc05945718af615c40fd47cb80e608740f147c9947a00f41e684ce8eaf144c3ab424984ee09223e2ca430af216f42f2839e8f7f15ac6b98d551abd1ef63ff880303911eee03c8a3c852723e447583a68017125414987bd18a6064c3dd800a8f7b09d400541938326310239eca4b1c2e103470c4495980e04746044281892a292a103c20709360a02396ca470e5a1cf4522471b8e3628f23ddc225044502f62288455017a117a24ec155098212723dcc5e70b0e1b5a3dbc4c108a10116022802f00591ed64c3898503991ece2f3858703f51ec61df83b28f5f1f0c26c47ad8bc6179c0e447ab82ee05bc45047a982f605c44504637806200b21e4ca3d079203f405841838b5a038c2d3417582ea060a0bfca49148a073431b87c702fe17ca021c02f008600b2255c99509551e9e4c98639071d12ae2558a488f470ad43d0c2cf05511e7e3f181c88d631af432186b08c1f18443078a588f37292c0aa84a909251c8e52282e50e4607323caca4505ca07343e385f28f2704cc12d4791898a212a1a3c34703951e3629184f08f0f1af43198239158e1a22033c07f00cd1e0628b853900da07a40ef4777893e295a395ca4304ee1caa3bac2f914891dce08581230b411dc635e81cc8edf1afc359475780f21d5a082c121020a16823b6c50d0bf107fe5e081fe8ed700fc05647699abe35ca3b2ce43130e3912013c0b1004e02b20c9cc650326319a3afc5c103911d6e22a8aa908b11d667148e388eaf046c0ed41b7836e06e40e34753835606b40e3474790962bd4426473f8b06212a39ecd1b0582347238dcdf307a637d222fc45f0e351cee450811f112d18a631485d68e73163451f46b98d7a1ae4358866b07691cde5f38be50e6b03cc07c81ca8e67175c0e447319b661cbe6e38dda80cf019c2ed472d9a360afc68e472b82ba08fa394c4c10ba9052e028814a85a30b44154472785ca07343ed88508e4b0efc1d447238f8e1722074c68101d21a1a390cad70d051c7e10281ca8e3b151c2a183a10afa0a2c1f882288e37117452b4719875a2ab41d447178cca19a40e44715992632a2385ca4b09861c2a0c1c183113d1c4e2c6844e8e230efc1d645a98b522b3c2cf44e98a0613a2387c5c10b551c2e525815d088914ae521825104da) (q (ReplayFast.packedGroup 6 0x84a344c6bd0c661a2247dcc530a9623ea4f7c58b03f52586136824a91f7165c23f45c391f6170a3ecc581039908b6087897a81d732d41168cb681c7038c07586b289d329341ae84e8828b04a40a2457d90c207321f8c57d07e11cb64f78baf0fb10a064f982808c0f2584303420793de2ebc3968206873b2ebc4f7839c8c77258431d442192c210820fecbaf03f914fe4b08baf13de1cb429f4295975e27bc14a42f7975e27bc17b454b975e152a225cbaf13de112a41bcbaf13de20da146cbaf13de0a32141cbaf050507fe5d781fe88ff27bc23f429b93de0a6a005c9ef0016322464e43a193e60e821f8c9f307e128364b08d9e941727bc64346f993de3212296c9611b410bce29682f307290a7652283c30df10a464f78961175e0a4430389f70539282623e8c9e8d9b269c0f787b489a729040948a410436134c366820e935726ac503c079148d28164d384529407163426f80fe9403292c2cc83e88c0318041424949949a27b44a449ff822626b2215ca3f11e2217a044c0a10112072a213c42708560dea043c08703c527f608d89ac93ef19546b549f39d2221a474949619b2a291c1b08d968ac732bc2b14231826621a44b0875a845b08c411681ca93df31ec0d48c7c904329046508cad104106a60d48a4093d70f0c1d443f3949a0d741f9443588722a1421a49e189a215b24efc7970f8927764828e3a93ab202c40681c892270f344894325879a0c9236fc1570dbd045608a89d493b718144ecc60304f1136e52281cb0072136a4ebc2bd06450c9601c832493ab13440e5807703c5274e5f38be50c3a186c52c4919895617622fec1c9123217f24e8c113021108562688214908b2ebc42247b7992a32a43db49cf8b1a23dc42949cd906a35da277c4ff07fe0fcc54e84ee8dc71e644d185c28dc31b8437181c8939704640ee4669901219a24e4c4b10bb1271e379859e8db3057436c49c380f2291a1dcc3d707720eaa19cca4903960aec19c434f9afe0d3c6c049bf850a32fc66a49b99afe17dc6c046d58daa16fa142c72d050909e63968278851f1cb4147461f8e5a187a117c72d045d0a463968290853b1cb414e46d595da16d2088ca49038e044436a49b58a2e16d236aca490daa13ac1ba479189821e424d9c3cd148d26c612986d8935f2934510887b0b7d10de524811908c610da4d6c51303b526ae28b89ed03b5269e2398475039510362068a4a933b292c2588155092504ee2c687970275266e6bf886b1b011ede23e8cbe8d9711d4365414381d2050c34344b3901a162c42344ab896612ac52243478b0a21ac42440dd9afe360406e83468baf1a24563868685b30b643db85d68eff1de43bf8a589333161436086b28def288437286f68d9711cc36549978b82169a3dbc1330f6d265635e868491fb04c447e421f843e086452b498f8dd21bac0e444e19afe13846c0498d949a22142df472d99c609a467042238e5a088c4c48c5a8447088c639498998ca319c5498c52930b0d74392497f8a2e0dfa4bec6130c3207324bdc1a3081620c24bcc07904c619860ed81d9952a07622f9c5c90cc217ca471c3b3078a0ee452b46e7879e238c04c837a858728f416181c685970b2c154440f8dca1b9c5208a4d0a460d742074729880e1ca22fdca490bf62bcc2e8436986d2293204fc5e10bca0722020c04f00a6010404f49779b8e38ec6ed8945120925d65218259048510ee13e87390d65090e521843b04851b660d086d892e7220418948a79486095412043a3914e0e8a4b8c6bd0c6a1a1a4b7c8ed11f20eaa4b6ca4304aa09024b5c1e114ee078a4afccb5045a32da1c1ca47070229dc1c148338a2217e230ac615195a3282326ca4913da13620ccc4d90332174a325ca2104810926521815d0491056608981588a931524326453d8a7a193214bc53d0c950a16142829684eb09d4639472d844631d2326c8330c99106e4198e2e853f106c6e98de885330a64396829f1ad1242e14c8d64906b0a646b1441b883620d2151cded0545085e24d821690d314a4520426984d228f2355c2550d56076a38dc0cd0e351e8e12a815d0db10c06180835b0f451a6e52385130d3521662918868905f12c442c47b9948214a441746698cd21ee23eaca4b13560fdc2ea47a18faa292a226c44d14951c1625387048e071c0c521465b9102196a01aca4b05f200d238eca3d077e0b9a113c00d044d0c0e18187a08bef21841a7886b0e3915be2ba856e8a63390c7228531121504b6205812c813b17dc52140918122027422946778dc616dc2d98676861f0c3c52547cd857e28dc3e6454f892a153a4adc1ed038d25664fd85b492af23e447583ac92ab176425d8a5692a7102420581c692931b942d74947894e124a3d0c4090f4125166f582a2928714a42da46af8b1a1aba4a0c051005918a631e86288f1b06ec3c6493f8a92192a49ac35306ae295a024c935148d0106020804903bd24f651e8073069124ee6eb8939906a379c20d493793023912108c2111481014e029805903bd013e027805503bd1dc636087708287050c0e6491f8846247a49acdcf07263742499c021003e1cdc51e43579afe0d5c6c043539b0235fc1a989318ac2291232acd7f15623602150c6550541123e404848e925f0d3c496c8f1125316344254925947e23c42d3481d88c604a43ad4805903a) (ReplayFast.packedGroup 6 0xaf434d4b1585620dea589c03f0af505c60b781710b912c461568a44893b0fdc182849c961f291c1df806f06f52c363fc81c696171fb4289827e9613292431c89ed02f1085610a8a40960f19745264afd8dca27b42e34afb91d627ec3f3887b0e7500ae4c9802a95f318e44f685d093af291425389d682e705cc0bd884895ef292c255849295eb165c52e4af38cd6124a0dacc531882165c0da4aef835e140c0414aed915222c452c48bb8f8622ea575c669065e072256cc1a903760ba24e7c9a5139d196652186e50cb124065048a32870f23ac1c343559bb224e20edc2690f76076a1a6c2bf056a0ac426c8ad914910d2e10d821d06960d341aa81ca8c9b18e4326487380de2012377c9ed0ddd18c637281c90cba18c414e46ef90f621ca27eca430dde13f223fc3d108fd0df6523890106f92ba60e487ad0dad2b8e47c88ed075905160e584d102892826422849518b6297404449af8cce1e1a2ecc4a30bb120de650883682b3292c1fb81590cc61c2a457c5e10139219e52583f7098612623b6cd550b090f1e1e38a3c8ab729141dd88668a7f29344fd89ae896b22bc522447f896a1db217bcc8b1482328423e853e850b211424a8c5b14ba151423f855b19160bdc1428a090c011276254849c95c315dc3fe44338232118c2194adf8f6e072256eca9d00810f1625282670789131e08984c695b3264c5224ad78b5e16d40d487b8878314441e04ad5947a098c5154ad1884218fa567c4a106821562566c77b0c721a1a35dc7710d752b2e4228aa6912709a44494ac78d821a12562c1390d092b0e25585d495830b340e5433f867e146c191404189a201040e549d18346274247ac6190b4516962d28ad30b41136e54d81c6813704c447a408f8136023a238c21b043a136a235c47108d6295a047c08f08a528de49c8a371bad224e0ec8892957f295c10f825f03bd2af63358446956f12ac2ea4aa182be2a8255ac98b14b12ace7298542926f24dc7214ab187ba0eaa020c07300812abe2b881c8955b170444b43ef813213420ccc77903320fba529c96712d2294a4e4c14d13912aae13480ac95531dec37085f49247324c4918a32954f153c2cb8a5c953b086c54e4aa58cd61112551c4c90ff61114550c15b038d2a7e1eb851a953b04642634a9b80a219ea54cc6e50ef616f62fa8ad30b792a5e65f828e94eb20d453a4a8f908a2a3a262c4c514952a566c6852c952715846ab4a8f8a9e29722c2cd6b0ac2289a270ca870b09037606e81ef09c11df63be8a4a8e731ce4492499d8e96137a3bec2f91339143e50b877d0b790f1628783c4951b288423d4a67947e1e5c4008a3f0bd223c4496858d14cd2a1e17e8492950b069c228471391ee1c4a541c7e711ee1fd2540cca1050929fe147829894fb163426f4a7b8f2e19c4377809f132d11ee2f4847a94f3375c1514975948605544ba4733921635da398cd8d0e61161617287270b0a1d1a14ec6ef0e6508b60a8822c8517291417c829c84530a2c11440e381c60732528cbe712fa2f92274ca510bb50f862748abd07c129de0ff854494eb35dc538cd8d11b929866dd860885bf0b7416f43e186ba0f82515c03d078602b2505c50300f2077a365cbe70de62f922adcc8b1926156c530435199160bdc4ec8a09106d0d2e10f8351069518ee72186cb1c89187e2c086b287fb290c0d7896c82b30ff40d581588533187c14c422f845e0a62310c61f0c410e86117862085170e84145452d8a5a18ea489c52d1b6923762968db284eb09d450542238446282a147ccdb051d1be663886f89063068c418483f9456290a407c913148902d651e803701f202d2394c72914951bde2f486f6887709dc21d4647819a033c323471b81921c6a401c1a911b91e8e0d087a28c530bf440743fb8cca18a210bc11d042d0c061fd83008f6f200c41f408994e2290202cc0590111180e3db8a4084f3180c13c4a6789be0b924d8c5810b3d1c665f38be514ce1cda164c35d077e1c62154c2c9055105260a489b0906f20dc13c4a73997e1802538cca10f6d0d2e1a584d0873b36ec6e14285873a0a12537c3bf058e1c622e1c7a50b8529b623f855a8c070a5423e860294d716042d04a698b820f92398c52d0e622512506cd8b141929565f38be514aa1cda21cca4908722a04219499b933609e2533c00512f9299620d8e3a849f093c12548659afe21946c0499b93b6180a2becd7f1b02266c2be486f8fc61fd232aca0d0caa21ba531cd7314b503f65f380fd17c92986520847d197d297e66c828e934f390c4d38e4494bb31bc37c4863867a218a418c10f1061296e6c48a0c94ab07c44be4a53846a1b1a1a5c34b043d06d62a2847e836706cc0da81c694a307a40f142819b1a18fc296893f1b66193c6e3828083bb077453f81de949f11fc64a49db88fe1592303c9db0c0d28ee30289b90c0d28e66b08d72946f370c483cd89141a36ba140c907050128d66e1893a946733541424a3188fe3254654444b889609e2517ce430d9a3912516c6bd0c6a1a121acc58903f50bce1ac82f294571e5c2ae8aeb0af128a62b58d54878b0f142fc4a278c0a181a18dca4507860c6a512c3db05ad13be526835d09dd288e2dd85a09427068452045f1822617c2508cd7f0e12360221ac4351491164611d81cd0b021642507c7dd13e72184424421384fa)))) (q (q (ReplayFast.packedGroup 6 0x4cc3eb4a8d90022a32592c1a104aa091258dc1f907291f5e26286ae88df290c3cb846e8bfb1f5c3e085fc94c732b466147a58f1e1e9452c4a539ad6158453146bb8cce1aea46fc8df1491222e44584d09067145c503837a87970f2c41948df823a237c58285d2936328fc3638a5313612c4651f85bb0b5a22660938898870b0e1415b83789603292c260830508892bbe08e810f0d012ab640c8aa290fb21f45564405949a148c20242df85be2932574cdcf07123742190c33d06412b6e52686fb0a7d173e2e78adb0ba5246e31c868a90a313244284601949a288443d86b6852b0a5423e86008b5316a451f432d84360cb23f1caed1ba1191e48d87e30c8d284e3bd87bb13fd1c3e441870e8d3303cc03a80aa855f29141e6803d0d310aa615782a8928f251c52549eb8fd2115a279c27d04ee13cc51f49c3932616e24c6c77b0f4d038e09d80e2930b28fc3cb85e90e7122e6335844481db137c2cf80ed03991d8e31c8aa28eab0fdc2bf4321856e0c8239fcae50cfd06564238195109d117625c845d08ad1c4630986190e451b8e47c88f107590e1e40583868daf28fc2f488f109bd19f652581550ad1039e0e6877101ce1ad2287c3bf0ed513863a9896c893b031424786d688271f7c45288a084d7160436082d684bb21b4523420391ee1f9c39d889705ca17043de89ce8403292c2cc844482930bbc558411784ba17e2088c1c90fc217f205ec59d00061c7a01bc0370bca28fa01bca41006e17a451f403788261d743b386e3006e178451f40378872292425483f7147a096424e8413149a00dc0a4875d0ec61d9c0aa8117093a104c52680bd022219742f08a3e82230d6c1af8a3f149200dc0a487550ec605542c688f70f360bf41868110817b28f41df8259093a104c33e803702921d743aa87630ece0554388872512ae0bf4185830d036e092c51f826d0bc2163421c81110932292403780650dea09ac402820304021fa405280bc822f11fc28b89ed022e29240f780750ad2143c51f8a4511ee04ec27046e3947a09642098a4d0eba1d9c0aa80790da61b2411681a103b228fc163884114921784331865d0f0211fa21cc4391499162e32e8948893b104c526875d0ece28f451f85e90bc212741828a490e4a19741af835b08fe1b4c2c54413948206ec29184128cfb28f433e8a4d0dc617a451f46e38592261417e8a83147d19f633e8a3d0dc617a451f46e3930a1dd41648713147d19f64fd875d0ece19f429f898d162228f43ae87670a7e16fc4368713147d19f648d891d013e28fa2c5c7531172071a24dc07915dd044652484a90ad204440f780fe806f28f401b83bf099d10e632e89ed08fd045e08b843888a30be44f5414982922902209c40708a10f3e4c9864c85bb104c16e434590b61cfa18ec20506f1093647b83b083f728f412a80b0833f108c10741998f72225a0b3c8eb1602203443d816711a628845218ae9148a0324062858b0e2e07ec51e89c304aa0b520b3c8bd02ce2cac4878a490b162ca20b3c9a502cd011e023821082cf059c5218b0115d229144068b2b14960be406380c5079e1f9c47589fb0192162c25981bf0dc62ca4429831d068a126c0c484ab06420afc126819f0cfa0662126c367147d059e525858b101a2ba458083cf148a284c522816703f628f412a8b1b0499284e5098b2514792cae06280c90e2d2ca65748a451602203452582f9079e1f9c47584a7134a0c76522884710a607ec1a2831c964f09540564b2592da095433781fb05aa2c6e03c8a468c9b19345244b01818e03243d68a3e95f324e4530ca611bb12ba657488d10add2ba643d88eb15d2203406480c711a61eb451f4ae9917e15ba567c1a90dca1d5a36bc66f0dad10e652481cb09d610e2551c66d0d010da6434836914811fee52583090ff5268652584c3080e126247fca4b08161112195c58d134a0caa1f3c9a107cd14a6291852887cf23fc1f3455b948a0be42ad436586ca29323abc2630ead16de2d985b70b55253606c80d714a228fa4a5c94d12960daa08fc127023e0c1a548c1c90b0e06fa13ac27518ca088c1128c411522319a46dca47147a29141e688da867f0bc419f44e9837213a2294c52914992a662478ae88a03069c2804a09880e2c6a146c28d14112406146890094f72a8c5254a2b94f628fa488caf9149122ee48888ba83b71dec0ed49d19532290a219c433149127261788ace8b8b2724525450f945628f21f0c3e11499139e2878a42880b293420284e688ff29342e28b010b5d10962128a4c84d709ac23f45a588062742183c5a5147d052e183814a8b7b16f4521471f8e3e373a4acc9591499120606480cf149a27ec2404875807e02b2354c8750d5122e628b89ed140e22e2591ca4b088a2a2c2ea47079492243c4f687068783129c2ea425784ae0f02151c2a31bb2369c3044465949616bc2068464962b2c545234b21921e25623d5c7ab03992aa65548a42963f07c42ce48598ee2096a294c52910b22c142df4add93f62282544cb190ee1277e523807906f60dfc0418099008118ae4ef8a4288b728f40138adc853b18f4315829c88af116c54484568b47216c2d14439857610e258ec2bf06f5076608d851303b227f258dc52315091c7e6e880490e3d2c663ed836b109221841914521947e161c2f28520863b126c18e4b17948e) (q (ReplayFast.packedGroup 6 0x2db63e1865a81c728fc2c680e310bd2dae72189831c892da61828931898217521a7c34f12612d9e2cb8a7713b5272e10d89ca96cb31042b24b5f8b2e276a5accddb1b8e1a9653888dd13ee35ca1fac56513b10136144804d0d4a0f5c1fa419989a208542118198940b291419e8b588b231e5c3338590931309f43cb823e929f059402243c187ee130417883c08f37292c331879a89ef13dc1a58a448df328f41df84ce8a9f253c502443594920fdc21a41d78a9e297437c89890a8907560ea81d70159143e03c850e96bb27642cb89da96ab11f43de4b53877e1a6a5a0c37f004e205a59ec39712b1239652e819303fd235647288d511a52cce2898978964b130422b476393261d8a2e4c17702f61722590c9f11041268629181a713411d8e2ba87628bbb08842ee47bd993e276a2c9c7bd0b25214e4d287e710a52c5e5208ca108fa2bf66548a9695eb21a4291882883ff07fc52e86f9131229da553cb6316752a3e6208597151d180e14d860292271cb44f8861510422d920fecb6303f923766c788dc9217363c489452d9b1e14b2311c90b0c452a464858d78906b20d43114a81906a35e2147ccc1051d28ce6608a3284eb09d464b4a1384ea3262005c2750015088e1118c9693e3088c64c472d8446002a2b2c72d0ac921163968c948a9f21142a74495908a12520ffc1ff0a9d1a2e25584c50ba90cfe19f8a448bfb035c34542958bfa0722146c28d052917e62fc85fa8223275408849c9813e2a4248dc28d150122ee5aa8a4290fb2c5c52545d98bb2292a3aac755149521e65908a4c90c72c9452145b78bc616da3ebc4c30fad14fe29f8a4c865b0cb4520482b84d2284a2e5c863148912764f885ca84bb21ec12e43cf879e2922063c0c7093920a657e8a4c8a030fe428046d58daa293214ec91705390ef6476887c84ef272452241b58b0216a2071c4df01c5022604481b504ee2902193c82b10521a0213bca4b02ba09dc3644089908a12541118ccb064e06d40448a4d149612c41de432798822a9c19341b5908a12541118c5318b62bd45a98089149a291c52581b50f92291a0dac1b516be0a645998b411481209e33387711235201e403887911751f3e40087ce8d171dc4319868a864f2d4c193477d888207223b1c77b0ec502260448a4a8c2316945b0408981120be442284950446332c3be8089108a12541118ccb0c222d4c64c822f14be20823becb3b16a632641178a5f1041184655385c5188102260448a408c0718543084327845e2d7452f408997a207fc525832716ae355c525808917a207fc3d0860307ee29241e7882713190c9e4ba83268c07328424a822318822a9c5a9860305f21c2a044cbd103fe1254111840d14960be43be8c41154e2d4c38581b516be0a64147808894ff096459e4327999a12541118c41154e2d4c1178a5f16be06d413b815d064d180e0da8c991042180c53f4b6594be08ba308c611045d2d7664c882096af2d5c111884509292d6e5208ca108fa185a5abcb5b16ae18845318b5d19312d8e0ff849496c3291c16385fe96bb29045ae8a4a96bf326464a856296bb1e8c59d849517a207fa5adcccb07422d4c4228495154e2cec6208a4b05f21712531ca41194211f45314b59857215625abcca11482002c23e861696a7002c64c861488c30fdc2304add8fce2b72338c67116a52d56338855c96a71e5c195476d8eda29121e9ca3d07a602c25a6cab9169a10025a8c7fd01c20b5a5a7c649088106c63c481b0933326944cc823b03992d3652282bd101d2d2e13e8277013901ae035807f06be06e42ed40f381e629a21c9c39306f111b6293846c80e7008400c825509a201cc0d0856c8b8b292c26185c495630c145584b49807e00f43404b419682293258bc4a9029a15fa0f2c11909a2079258ac47d13b129866d3860b14c121ce4398a3c941b28fc2c387970b5126ce20684908cab195452d475589861d524d6c07913590986009800d058e09824d0c50309e3101c278460594b628344fb86048bff291c1e68b16838b26cc58a41c3947a01b456a41c18eca16720d8c1c5038607040d886bf0efe17fa40fc9fb15f9120e52289930e4501c6523807109051cfe39f86848bf3292431788c90f8607221deca4b029a2682132c51104ca0ef42fc4815902a207c42543958e120e5418f47f7947a01e41e682550fed13ee13184fa94d329a451f4b4780f213e25a2c2fd060a2a0a5a1c2690ef609123d0ca4b05f21e82110c2211481101652681a7080a101c5254b41880e10122ecc4bb0bb12cfe3a98538812f291401e84b107860be404b4b3d82aa090a59dcc530b2e2cda308c82114bd177e30885de911312e425f8a568b6f22242db48fb91f6159226ec40d10d2137421249199232292a58fcb1f0e3d12ce3f389a509651f8e3f18dce85831f9c1604461859a118422b4625877e0ea2311c6230c4a27dc6bb485f90be28fa4e7c7e7139d1516422854496730c2c18681b2892f292c2588496850320d43138d7708420a0259bcc5b14b92cd61e183a89667297c0d78cca8b9f173c524429d818e032c06786fb053921fe43f8a429663131445c49b580f2077c50589b4965f00e418c453f921e14fa54ec51315390bfe52282ff101d2cb603785da8217042c09183e49657131426186670d652ca6136827b14ad026e04d845708aa) (ReplayFast.packedGroup 6 0x1e7450f8700828318e43bd8411148e103451f84e30d42074403782270cda0854211814312ce25a40a04153947e04842088a47077e0d745718b8b01220b245208a451536138c3508227084614920a3ca4d103e1bbc44287248283183c18340e1800e291c1df812114820ffc277881f0dde221420a830d075102460038a3f0e2629145d18091000e291c0708a4d103e1bbc442872481c3101c0904091948e0484186809108020d7c20a4091800e04845208b8b05f229144c98a3f11ee18e43f382fd0ef6038420682eb01220be4522830d148e0efc20682dd037a138c113806f08460854183894b11321b1a048ca4d103e0f3c5b688831559001e52383bf0242103451f84c3080e102c1fb840f149a18044f6847f000e0c1442083ab02be2a6c0a588f912822464522803f0ef618e41e7868117161f0c0ca866c800f04842038a47081e18042058007028e28fc2c680910242001c2038ba305fa102c331840d148e0fdc1df863903a229345228b6d147e23dc4f685fb09b2050409f86a710960d1439388190b760c1c3888872828329340a08a3e828f21043698a4682831edc3be4091800e2e8c4c98a44800f28fc47b8121080e29342068a47081e27b423f8a17143a18041fb840b148204c4261877b0c72001c1e789930bf60afc3e18091132618e43bd8a47077e0c3433182c703a22c3c551803f03a90246312884106c2057c0218af5084a27d45c5809110261a040ca8aa28123051c3e189930c721dec42d881b05e620643868aa3028216cc3914007948e04842038a4d00f218e4206840f13da11fc50b8a1d0c020fdc2058a410262130c1df8a4505f20b4c59a81cf02be00cc33d804306c224642c78af5084a13644888b0913ea0afc18c809102a628fc43587090d9a1e2c0ea857b0ff20de402b861b03a617dc003814482a7051c0a987cd032218a20cac7610ea2265a0c8c2711021051e51f88f7109e1d1c3f488950322114c18382350d9904860908a81028d05362f483a8828f051c2488713147d051e5208121089a0c340a68a470c72051c41882c6828f2904090870b089a28fc54088f710fa0bf40a684c3149a27b42488499148e103c55281470fd2115c47e8b8f08fe17ec57a8a1d142e26044c3898311222e7c1834147947e23dc185830d05fa21f452689ed148e103c5208131077e06544d78b6d147e29040988917013e051c0628575037d051e32e81d1028d26be23f84d9143a285c15f814700f20e0c1f68423060e0dcc4d78aec971f2db451f88f7122e027c5c785c10f2e169a5c7c7b70cb92a962c68a3e935f186c439470b9482291c2918a84824723dc1b54121948e130c2488a3f14822e94526870b148e2e9420782fd060a29343338a3f11ee27b431c877b171626bc2dd83070242048a4d7c77b132618e407488f7135e0cea385caa50e1611145c7815f02b621025d2c35d134112465228ba5148e293417c8a3f09861c2c5528491171e057c0ad82d2974b2904523835d1341213e47b884e97470be42e24ba18ed61e9a20ac41508012e7e11a860f0675294e6af8a531b5d2aa64798aa8909b2934372843881c3216c070884e8b9f28fc4768996842b173c2e8407f80fe0852286cb99163d0bfe52282bd05fd12964248aff10991266255849887a31294286811787a2045a077c53101de18ea5adc00b16b513fe27f8608972324dc5b58235172129d66aa8a451ad6158453a4b5f8846261250ccb5f13b11d567218e450eca11d438c449d9432127235dc4a70ea9155e550855685eb190c35d42b385ea0aca225cc41089512de6b5873317290ace01e84b705660c6a32acd611ae619525ceca3d07860ac41614221996e088465a4b9b804600841a74b9981a2034c2be4b9781b2036c2be44178032006c1a74415882e1054587481f949a243c40f4b9594e22a4c57e487d9496130c1fb887c9727289c45989b8893b235c24e4b919c86391449b87eb1306183a34cc69914792c562a289db16292e3e51089d0971b1fa41b94b8b8b1a28fa5c4ce431c8a1d9423a80bc89ff09e43b643f987f213fa091c1230e192e1e3028dae91cb316c4724b858dca2932536cca114da2902140cb211226297c14046ef8dca28843774b17949e2c5a16fca4d080e0b7a540c305150113fe1ae84fe8f1b369c53844ff89fe1e3258eca5b1215173e2e78517163906163f2818512e52e0e17a86a28cff19fc2ce4b7d8e662df25bdcdcf0722374257ecd5f0d4929b65278b7a8da3293c53641f3874607ca33fc6d10fc503966498afc81c30394070867e8d4b2a443524b599abe25145488b588f73290426887b897031ffc5b64b7f8f2e217a21aca4909d610d24cdca41194211f44cd4b7d94e21efc46e492388fa248a5bdcca914c311f44df493994c224e21b3c165148619ac5bd8a4d14420d9c51f4ae1932625c43b88ae103991186260846096f7009451e8a470f760efc5554b79886e0ce25bbca430bd220fa39ec0790e792dd63bd88928b17162c5264b738042007c00c82690ef6010451e404780aa011a540ca4b09922c8a1f0cd5f150106ce52681b307c12dc63b881cd0aee1cfa4e1c9c314911406280835d148d14062808a4096a72d4c523489b8ef626ba0c2c185113515366b0854c96df09f4122470394861b94381432186422912356c6ad14990b2e0e382c70595))) (q (q (ReplayFast.packedGroup 6 0x12f41ec86a4907b370c41e4845927620da41ec93b0a7a20da25ec41b097920de532865307fe08a41f8844d8e461cb4226875890632034405898e897b0ffc39184bc904f25dc3914813928a20464ee8722801709d400548099426002a3fdc73d14251ef63688a610f7a28ca075cb9b082e03aa3e9cdbb0ca90a3e147839c8cab19541ce8dc305451eae51f88f701c51e9e39d87aa896723ac259477d9ad6158c31f8a930ed11d7e6b58a390ebd1d8e2108afd0b2e29b23b0c54d170d0c4e21183128c4b370c29bcd6b0c490d566b58354847714dc564823a8ebf2c7454986048ea3195454987008997241c5498b86851f369c48341919b7614b20a0c6d1051d031e24a80c713e2103c0c8862114be20d4210814115f9081e48d88371ac2081a1eec4cb04f60f72179c00d05e51cf65538b6311c91cb67268ab287ab392c1ea47239c962aca387cd6115210ffe72983fe882b2a5420a452d8a5a1052210c421082918fe54a863e8ac714b431f41918322158a385ca4f0ac51816302890a8e0318146d8465594b636c22fac26904aa17d230ac875147911c632a8a4a828f0adc0a3433d867a11c20f2c02303c90da64fd83688a87185452543619012150a159c0cf06c103261598a44818b032406246ef853212ba370ca5f0c0612ba24bc6df092d1b3e52689e513ea16d2366cb8115bd1aee52584b10dbe089a01aca4b07ee00d235aca4d1102245421245838d82160a320c98f07f50ede17783b70c811ac615883028c0f221443d82ac818f031c2d945c9949a27b432e82e889eb293427a85be8a3328bc4d38b990fe6181a27acb050b610c0e1ad830287df1c4c51f41779b4e0fba0b8c5c902e211da0b7c17702de11da278c4f50a3213c2352c4cd1491182e1ce8944893f12ec24f85d4849f2ca41278a56889b0f6471143ef8c162be21cec39d089907760ee837f07de0dea2e1ca1d0b8519ee141899a877700d41fb8a4a87670b1c1dd83b28b47291c15e867a8b07160c2d141998332290203fca4100fe072a350c305074d10d652484a70869143620b850c8d03165c4cd433d948a129c17882b9067a0c8a33fc04f039519ee1dd80708cab20b42cc84468ca31dc4322c5bb07c919061eb83aa8c53358435242219ad6297c4e68b95137e0882147ca9716aa0a3a312c6551b5d185e4d286b08c2b058c47f44999c5612621c4cdcf1ba20e241c888888057167458f802b12e117f65018a3e84a7124432984cd1c69082e5218253041516de35e8ac50d690d5649d8355009228ec3044071948e0d7c03845b3892a2cea1f5ca4d110e0faa236ca1310410f761ee846c8b5701e4013459387e208a22c7c3b90eed155621180648a6b165c59b45338a6614d21dec57b127a21da11ac23503990b4616883bc818303041eb88e28a9f2f9c5f280f90c322c7a2a3c6cb03ea274a2a1c5e7107902461c680908a4b269c07b85308a031eb455744ef978215920c9cda706aa18245ae876c81c307ac22c400781c2001c37b8a3e818f07fc0c980c6800f291c0038a49149613bc52040e181c2292c0038a49148e14041ad835f1542130c223450181c21c9452344e38e1e0722070ca4b01c22d1451f43e391ee1d7c1f144bd87e208a222ace2908a912be6b58627152620d2070ca47149603840038a4907ee0c0452583050ff60bcc53d40e1949629043d180071492292c5208a3f01c213bc33389d0893b29146aa8a5281c3038400d801d0e6e000c0038a4914960fdc01a8a450ac235546b5887d188208941ec8e351ca6378c7128da7148236ec3d18a0919962b2c4f8840f0742189c210849d14be29d420a893f0c9e0ffc11483f10a86392c4ee89450e5e226c2ce449d844a27c45e885631782064214fcdd7053d106e20d86508933106c71e4491920a194222ac9051c7911366e48ddc882b371c32244119b8e377214dc29b0c2d103e39686148017002c30a43ff9cfa151a1eace7d07a90fc673e83f080f701ec2d543f3944229321e0c8690a9d079600d81e486eb1dec4134361819a164a17dcb3d14990bce009884085bb036c2fe42cb8d76292a164cb7f147d0a0639e8a46818b03143b1427196d2292a132c35b170508ce184894e844f1f4c52542158782292a0fec66b136507562578264837f1bac2db41bd96fa12da0c8c1d71089038652580e10f462902070ca3f0322285c50e80071492292c1fb8035148a21f43bd84c3148204c40de8b1f10b603820dec0071492292c6dd8ccb0a0239f41fb8035148a369c2b08d6b1492292c1fb80351aaa21f4620822507b238d47298de31c4a075c14040e191ee292452583f700922c7c07084eb0b0622e417e855481c32c7c2bb8a4907ee373c6e88049163e1c7c45484eb01a603843418119032b12ac1ba4191948e2934525800714920efc1ae83f3149a292c59c83a882a70d7c587414d84aa143a0a3c2fb059505062cb890082431fa422a40e19b9e37442ce88b10979001e0038a4a818f07f452e4091915a2952028c4210c8100b62ce86cf0cfd001e523800701220c140a38091148e0efc0908a3f14822e2c208835d05922b8c016814b09c61a8411384230a4900b651f8a47077e0384048830506ba05340908ae30592001c5c5840d14821dec31c8153093a201c4c980c704661b840a0815f00a200b401f87a6828328fc271814103a2) (ReplayFast.packedGroup 6 0x143c12183390d7a18cc33584ab0d0901ee22486690b1a23ac43d88010f5a07242e081bf00f60cec3c3859504d21852054ca3f10f620044f68b81131e16c421c89f50b82178c39c88d50f4900ae520802b148e292c1ae89a080eb00fc342402b90f624b452489ed005616c44fc89f50d5a245c52586b707d6290453f863905f228fc2c687ad00ea20041ca860d0f9e235459882ed064d01d65208a4b125a292443d802b0d5a245c1f589ed0b62058403a866b04aa090a03ac0a9147e1eb443d86b711d6291c1df8a7f02ca058c1638075031227540e885c114d201ec416814703f6099415880f30c3203e43f4838103960e640f884888313220c2fe827d10c502a612a824280eb28fc3d689f913ea12ac475887b149218e44cf807513aa210c2e08a690e720e640c786970eb501d60b18165147e1eb44fc89f5095623ac43d8a490c72234c03a899f007e2d2434284e50d2e10aa03ac07504aa2e7203ac16502c60b1c51f858d11d618e417c83bf063201d44cf8a3f0b1a062443082ed04721a1c34b80ec80eb213c3f486a304aa0b0a015ca4b02c212ac4968a490c7227b437486eb00561ebc3348a3e8057220c52086e90dd627544758a3f0b1a0b1451f86e90dd627545258161094212b4255887b125a292417c8a47098a150c054840d122a07f44e2865d0f5a073c3d987d1007e00ac12a8b9c8057220c43d86e90dd627544758a41148e292c17c84c50a5e36ec2a182c714fe28fc2808ccd18a631041128597166e11b452f8d6b1aae27346d386490442244c2578bd10cca1da40c88a490c7227b471183bf1c6a01d472285b90f9a0a94470818d0fd220e43518d810586241c1348dc30056216a0c6c7a711420ec411c818d0f0a236a162c3870e2e1eb42fe827d10c502a652581a9094212b42558a4913da388c3828b090c9a0afc03a8487114d01d652582f90a86291c666888318a6290453f8c41044a165c59b846d14be35ac6ab89cd1b4e19241108913095e2f443328769032228fc37486eb13aa06a443d8639077e38d465088b9088a059416383b31b7602a44c785010f661bfc01f85370632370c03a803b0e3901d603a88148153291c1df80010fc220b40378065161e0e0421180a301520e6459488b31686050a0b0c87b125a292452582f902c20fac35686b7122e175426282c5072a28fa162ca4b05f221ec0b086b70baa24b452489ed0b6227e44fa86ad122e0fac5208a47044e29fc262887b0d6e220c33588eb05f20efc51f858d0f5a1dbc162803f0b6e27540e881bf105a099415887e90ab221bc25287850e1116de31c803f108a28fc2c684c511d624a437a88d30bfa1f6c0c487a5132216da1cac8eb0b1a1eb432842c585f20c6c158882d04aa0b120b0ca4b05f2089c335892d14921ba43758a3f02c216345c08a9882c32904525888305f2089c37486eb13aa19ac475892d149228fc0b0840d122a17543d684c50bfa09f44314161910628fc2c686e90dd6275452582f9044e19ac475887b1492291c36a86cf13f2058449483870ede263c3d689ef007e0c6c1ca82bf132219320b0ca3f0dd21bac4ea8a4b05f2089c0b28a4702c60b1c33588eb077e13144cf85d512a601ac03780650846250401f87b3131e04443f08161057e0ec42ac8381116617da4a0ca3f0dd21bac4ea88eb14920c6c15f864d0cb626443d6873907ca02cc30e87a4925b292c17c84a7044e05940b18b60902b2c7c42d4651902a1f3a2dbc639147e00fc5a485b7108a1a143c282350ca1246e3bd86391292249c5a442358c1e08d23adc2ed0d0d1bfe5e08c4117a21bfc13c41298eb62c940948ac0922327343b48898900f201c575416f82de1dc247eca3f172219143f548ef819e1eba471c1bf0f691f7651f8b9100ea0f9400187dc91332c741478191113101d64d38a2f00ea1b0434282550c291bfe4a686ff028500264fc89a9001121be31c838f0ffa20bc3458a88908b262c36186848feb14dc3fa839d1b86036c06a89450b3a152442247f58a6e0e746e189450a9220dc49d8dcf1ba222cc5708d5706a914be3ed88ee86e716ec29783728fbb16ec3f542eb91e2163443787f50fba0baa090c1210de90bae3d682ea913f1034137478f8ee2073409f825a85d70bac30b80ec8f07245447e47599c6a2412396cc4116cd1c860e6877116a1187e360861e8ccb328452088e314c119266508648899b1c8c39684cd1c6a1d62324cbd111c5039e32480e68b2b18cc4ca4463925a163426289eb0b2911262bb86c10e42239216cca770f79065652486670b3a02f42bb86c102321a0c2318194846304741c741358b7627e43748665089218e420382d904621fa44c0889f07461e0c35f878f0269242e2bb8374920b292471283d9112123fe51f88f114f915d64c985750c8123f64c9865d0aeb1c5c2ba8a2c8c8319040e448e58aee2b1a168c163105a166400082b505a22baa101c9a50476080a471caa718a631042cb8a77146122664a28891927e0f5242dc41110b5220e52587a3148121f621c86e90f5d21de2a5859713b514d66208225096e26fc29a871490eb1ddc19c485b94f2216a305c191127e241c30583d490d720b4121485b852e0f564ee849107a920f60758a188d4b03ac4ec4593928a241c41e44bd8842370c397893f127629e422a84bc87ab1c8c1ea8592897b)) (q (ReplayFast.packedGroup 6 0x33345208a4b14fe3104112888318a6165c59b891308da297c2578dbb14ea10846b58d550cca1da414789450a7a273471a860b038203ca03dc7830ae901ae525816302ca00ac52282d3148d00ae525806b148229fc0158a3f014601ac03d82151491028e52280a304aa090a051ca4711da27ec43d866b014e058c0b282c7014607440dc8b2d06262baa053ca49100e264c0df84490e0d028e0b2840105a101ee520802b00d6028c4f6888300f6291a051ca4b13f6243c4f68ad9147e23b4182887b08d2089c4c488790e0a234450a8a1b12a22c444d8407b9496059433583050982150c4fd890f15b228fc476887b02c20b1c3588879105a234450a8b2d08460c4444b83e512ba258c0c7812705561232035c02b065e28fc2598a8310160f8a032ca4b094212e42ea402b948200ac065802b148e29040b08a47149600ac51f88ed14820c3c524863913da1ac443d83050982150c032866913260364468806b019e03343d7406b949629244c9814704aa090a032ca4100560194466887b1062028a032c02b014e290409a88d102fe28fc2c68a4b061e292452386b1060a13042a18a7f02ca20b416383b3036e074403283290a56108c035892500f6121c13e812b063e2d0c34680b682ff09541214135948200ac51f8a47149621ec18284c10a86028c0d486e90dd614ac4b6807b00d5032e5258a7f148a07e4523887b060a13042a18a3f11da19a40658a4b060a13042a183dd148e0f441fb830108e217541af81b900de01943d8852b07be108c1eb845f0eee0e445c68b24819729244f68639132606343358191089222fc46888cf0bc6032c3d7865d0a461ba41fd89e30bf604d40bf40cb8cd2292c43d830513da18e44c981f7132619a452583050982150c52383bf0cd6059422482c701960fdc18084710baa01bc21340cb932618e44f6887b14960c1406c80cb0606102416781bf057e06220fbc46507d21bac06541919492264c51f866911da19ac22481910812292431c89ed06060b3c15f834d164a270c471865c832329244c9863913da20b40a381d111dd063612a824283132c943da89c282c30f74525830503760d74394852b09e22a7c3d84147947e29241df8165105a0b1c0e8806f00ca197432081fb08462c244be83e481b329244f68a4b01960744375882d08c9032e52489ed10f902de01f87fc814f290433582550485028e525830f149227b452386b1060a1adc232806b02ca06dc295407b881a0c140b2848707660ca42ac831f057e00fc3d9811080d7291c52586b1060a13042a183dd160209bc0b2882d095a128416383b300de0f5c1998a57164a02dc053837c80572904523806b07f2292c1ec802b1436285446688c3117a23446668a7f188208944418c530b2e2cdc489846d14be12bc6b583bf1b4e38d451f8bd10b1a199439984b7014629146aa85610c1a1da40c88907073a06240b08a450ade2e044c78993147e1634306807b0892032c48b83fb0b921e544fa80d9028d0626712829707aa1f4c3b68bd1147e0fdc4418a4114fe165c6208ccd1942314c5e0827917ce2f9449980fd13a609540d088630a26079407d80f903ee09ec43a40a394960fdc52383d105f2129c15e89470faa17540b28163108e12e425f82c707661fa4132882d036e01bc587852b07be141c0518a5680d7291c5208a4b00d60d744d0406b8056286c50a88cd1186234452383bf1482292c53f806b02c215bc5248b81131e28fc2c6860d132601ec22480cb122e0fec2e48b09067627d40a3406b948a2904035866b04aa090a0b0c66b04aa090a0a3c2350c8901ae6dd8a4b005623444618a151436355c0c48a471ad633344418c53148229fc62082250b2e2cdc2368a5f17a219943998da7096e244c25787690322292431c89ed1c46233471a806b149600ac46888c3142a286c6ab8189148e369c666888318a6290453f8c41044a165c59b846d14be2f4433284b7073a35ac3998913095e1da40c88a3f1c4629244668e35028e2f040b0406b831a10341748a4b157610241ce82f917a228fc50d8a15118623441df8e35148229fc2cb8c41199a2f040b08e431c8a23f43ee843d087e000c25583c100d601820c6cd6b199a220c6298a41149629fc62082250b2e2cdc2368a5f17a219943998913095e1da40c882f9149218e471183bf073a2f4451f8a41149629fc2cb8c41199a2f040b08e450eca2dac49b88fd17221f74068842b0d1614cc3d24189910633345208a7f17a219946b5876918a6310451f8da70b2e32844838b8717362e5c52a8bc104f105866e18ca11482058442d854f04f1051e37586e90c720efc0a341619b860a5c6b5885b07aa373c6e8804917260a8a0a3ca3f1c8a1f7447e892b0cb61402015ca471482292c015835d134103ce52285611aaa35ac4418ccd1482292c53f86650ed2241c6e185971882314c5248e231782089459b891308da297c2578a75084238d46508a4110b620dc3aa84ff053d02a652586630d162bdc1b58165105a1fa4163869e805723ac666888318a629045258a7f188208942cb8b3708da297c6b5802b1aaa2734522880103f215846d38a75122612bc5238e35194228fc5e8858d0cd219943068bc10ed20644483839d0152292471283d907ee0a5c1ea87d30eda09e45f38be51266253412a81a10a26079407c86190676) (ReplayFast.packedGroup 6 0x4c007895303f200ac0d5896d0cce28fc2c68a4711ee0efc03c82550322388c5228d550ac21dac57e83e116022bbc6b58a670e961da46f184df0fd6182a0fec0270cae159a0fdc163035625b4333811d147e163412a82fd05f229143b588e515de28b44ce848283f3264c3ba8af6810f28fc0b186c904fa1e8c0d5896d149a07b448780870eba1d9c240809e810f29340b181ab12da28fc1f3890f0b1a291c47b89fb168a1f9c03788a1084a066c0c489e90cce289203ec8210dc101a603e806912d50206040808683ef254c5914007800e28f20e8c1ff18a6165c16c41c389c2290a072c1ff01c907060158a4716a61d5c15a8752837f291c15a8b52837707243d68358837307bc07880ee836f06841244191835627fa0a0cc8b16c6088c553882118a631042cb8a77028103666b580d8831f1c9451e4043861a057c021418d8b2e1ef206ccd550c4e03620c4c8e9031e0b220bfca47077e0a020b0c07904ce14440ef40078056001c521414781aa264c4854089948202245254145948628845c084fc819328e406441359552290a095c1bd13ee29c2064cb1d14521812053c63f0f7e158a046c80111d60b94429408b98a61cb2044ca47080e148c542406b80d602241878a448113291c5228a4b00d60bc40a38a4d0056290c045808d14420222046c12b148a292c03582f1116e02340a38a4d110a00ac52184c10dca1adc1af8496811700ac5218a45028e2934520812b110a29240b08a4700f218e43bd866713da0f34525806b05e21b9451f846f0bc2179455883b70756197405384ab095a20bc3828acd02f22d2426c861502861b1419080b3057e022c0f781d30fe211ac0a240a7948e0d7c5228a4b05e209bc4a9803306520c7a044c2f3026901ae053806b0192292c52282f902fe1aea035ca451496029c2538a4705fe022409582f906be0b1c5a6806b00b61542044c02b1486001c0a3812b149a22140b08de3103e38d431c8c53188208942cb8b370ef6199c0538d6b1b76292c52280891aae332c5238da70ab600fc48d8b490ffa211450e8a17124e1b0435f802d10520e2c236886514be189c4e68ad114e21cbc4a28549106e24ec6e189070ed2151453640a7814e291c5258a4505f204ac45b808d06be1aea0bfc1c31489029e6ab802b148629140448ccb000e314c62082250b2e2cdc2368a5f106a32845208a4b028e04ac52688851492058417c8de30ef6199c40f8e3513da36ec3728a471b4e28fc3cb846f0b1a274427385e10bca1b6c50e8bc10cba15140538a6d0ec627d457e89d30fea09e45e84161948629343728a2111b2162c2f588a2828f04ac1ae8a46825729045258a470256051c2024135826a29120a3ca450056290c51082ac8257292c523812b1342293209ac135116d04ae52285ff148e292c4d0812a826b0ac435d412b8056290c52489ed0dca11fc48b8915148a292c17c8a47114623cc39241279472042e3b08a29120d041651f87970bf903ce128896080df21ec03740d98ed2033e522856115a229d439785928197239c20940b794960be44a340a7949a171c174806f910a1c92015ca471482292c5048a4b00de0c142608543005629343728a47014e0554591860114de1a8419b8636814f199c5268a4b04ba0c1426085430dca28fc3cb86f705e629bc350801102ca23e42388b011232292420686b7159a27b458484250ece287450b86c30d7e1dc41c583a30b76042c22185de80df01bc52340a38ee60414386406f8056292c03780a30e2628fa051c7e7149a27ec4d283bf148a0be43038293103e1cec52482af096a275c01f83470cce1dec34481cd141e163451f406f814601bc1df8a4d0056290452588830cce033c17e830b061a06dc0538259006e092c2b78a3f04fa163447b85fd0b4e137c33e85c11492197403c899316121dac1ba40a79ad6028c2b0802b149a36ec03780b71aaa220c6298b5b1882089459d846d0c42189c44d877b0b2e38d45258a3f17a21bdc53b8de3162e273406583f7014e065431f8905128a1cbc6d38a74814f1dec12a80a6819f35ac05185610056293403780b71aaa220c6298b5b1496089c5208363019e12a46208225167611b431086270cce112444d8447098a0f6414985971c6a328451f8bd114ce1e5c2c687b714ee378c392836b162e22143ed8a51039a1eac5e086770ece0a344268e251221033e1df8079019609640c080ac819729243bd8255014d02de3bd8a4b05f21e8411384a71492095405340a3948a00ac52582f900de089c333877b105e00fc03c83bf164d01be1df802b149605540b28163047a08dc16389570146291444d806f0056293437b8a3e80df210417e8663147e01bc596858d08460c1c05886190c260cea053c3bf00f22e82051c02b149605940b182c7149a0ab437b8a3e80f7127c525402b805629341fe8a41005629340dd8a4b02ca058c16f406b948a292c5a68946805729040158255048500ae525802b02c605940358a6f148d01ae51f806b0e2636ec71a806b0ac233345208a4b14fe3104112888318a6165c59b891308da297c2578d6b02c60594335802b1bc6291c6d382d310820b1c6aa8a750cc610840e88bd10cca1da4483828f1b86251429e80a307f21d6441b8993170224ec224807b0b39028e5208a4b14fe15845e88a49132611244d08e231492))))) (q (q (q (ReplayFast.packedGroup 6 0x554526406f80de29321cbc6cd14990e561f18a4c830b06145264391970229321c5c70314990e1e5a78a4c87032b74526437d951a29321bac8df14990a7614e8a4c86d3137452643638c8e29321aec4f31499097612e8a4c86b30f9c526416782ce29321a6c62b14990d1e3188a4c867326ac526433792e62932197c7af14990ca64018a4c864f1f14526431f8cb6293218ec55314990c6623c8a4c862711045264311865e2932183c39714990bd61c58a4c85db0e6c52642e993ea293216fc88114990b664438a4c85ab245452642d193822932162c9bb14990ad637e8a4c855f243c52642ab93d22932152c91714990a8e4f68a4c8527285c526428d936e2932145ca1d1499096e5788a4c8487286c5264213942a2932102c91d149907e637d8a4c83bb12545908a630b66088c0ecc0071915070606b80db05e9058e5258163148106ce51f879713f616ec22189730a42138a071ca3f0f2e038a029c08300a5069e51f8797085505fe10f856c82db2b2c6298ccb0a8a1ef20b1c523080e2a14523415593f6268c2e141458ee22caa09bc09f132e072209acb5f0a7104a651f88ed0c89040e1098182814b069c52681a91442068451f85e90f2e027202ac6b51142145c18e404f895a0f2a004ca41147e17a4521802b0012013c0d4825512da058c02a8367148e0efc03c82c70a26009c4ef4009809e06a451f85e90e56290c12a8031047e091413e858d0db60154526800904f625b40b183670a5600ac2f381031196233c46888bf118a292432e86cf148e0efc03c82c705ce2d1c052806d149209f412a802b077e0b1c17385730c2a1e042748423023a168430e861b14b22644516817e814b185408a866300021ec40e480a5026e096c35787d712a61b0435e868b0baa146c3ca8711144502a63f782051141026e1cf8a4c809f290404d804f148e240c1df802704aa290c438404f809e292408788cb11a2293452383bf147e17a42f38a430cba10e412a81a10a0a090c4ef836702c60b1a04dca09148d013e02785e9147d013e0548a45009e21a446788c5148600ac12a80550f4601cc51f8243149a218c1b4866b04fa0fdc04d8255026a291a04dc4eb0252026c23187e90b1a21541b986f50ee21e4c22c4135877e16aa08aca4304aa21aa087c5e3147d02de0d184c6815328fc52385e9148602a452082550486058c1b3886304f60684295802b016e0f0c17c825705ce2d1c1d980a51112146c2ea40b78152290446588d1081a16bc05b86ad148e102c2048a3f0bd2043c52181c70a3e0b1c12a878103f1043e2f487f7148502de1fb8a488153013c523840710d22a14520404f9482291c027835d1341013e523804f119623442d885bf09ea145c2068a49094e0af421880b706ce016c5b04097858e06fa027c8d11196025c2df85b1119e2314018810f0152291c09a810f11a2232c04b84f50b7e16c451f8255149201e40c88a45029a0efc2068517119e22fc46285e90b1a1c74013804f0b9a0afc08a807106b621ac5204135948617a451f40a9949a2914015865911b2279c521878915ce1e643a08b1b076205b409a862d0bae1a5c34a8746809f292425580a916f206b40274115857e1a6a087c8d11196025c27a8a490b7e10342d8810f0056095452383bf00f205340c883050a2e233c45f84c116022adc1b385cd058e0afc1bd410f948617a451f4097948e0d744d08a40806300c451e8975148100c604b8a3d1206098c0188a47077e02b204bca47147a098c520822d058e025a080c6fb117502ee2628b22816b055c0224097948e28f41df8079100a28f403c89850846022404b8a4107da254a04bca4d028a28f43d880a500f207541df8a3f0f2e17a40d98a41012e12c454584a3148a07040808b31117202ec2608a6708562a340f88657016a1bcc0e5850b0dcd025e51e814500f21bb404b810102aa124a04bc7c9148900ee522828b012e12c401e82b1063e147c0e3803b021e04520e0c07900561b244868b288203293451f85e91442157437d8985020206a45bb8a3d028a06cc1df8a410382292424780270c2a1ecc4e481dd0cba1c6c28b88950b69070625481d90dda00ac41f41b390f62934044411b82362cca0a2c985147e0c1418583a5061a28f42f487970b1a291c2e081b303821704523842305f2291418583a5061a28f40a2842306160e941868a3d167e0a320a2c1b3028a06a4596828c8383288452481c1159e1bc427e8569070d0a36331822d148109465268a2104a22932020c019003e008402042818c96293204cc97f013220ca137c9e51499092612a8a4704922d8212cc87b1499094643d8878849301e40c8423f8cd6199c120423d84fa1e5c11f423984aa1b6211bc9a5147e16343cb86d70b21014e1bf802700a6205a110cbd110ed06be12a80ac82ff05e44be4055947a00ac0d78255148e0d7428183bf141601e424d871d02fe01545a041fd8d8e1dc40e686430bb907ee0458a7281cb290423e8ca119162d8c1118a6301c907e62f4824481e3269c0788530801f369c0158c8b148211f4650829b04aa291c03c84ed02c606ac0078013077e25b43d186c9147e2f446298aa704fa23dc13a88210e2a2a5c14c80871c6a254c4bd822d0116199c539862303f207ec1da861f0276088411b86670e96217c0fe80e2846f0b54577422182c6) (q (ReplayFast.packedGroup 6 0xa760b1829c86d3058c1b4444982c621e2222c1630a7d08160b1820486c7058c1b1435d82c60d7212ec16304b90f3e0b183ce82cf058c0b3444382c620a21a6c163069911060b1847e884b058c212443f82c6256221ec16315f629321e5c16307950d1e0b183468783058c1e0433782c60cda140c16305010cbe0b1832e876b058c1da432982c60ca2193c163064d0c7e0b1831e8873058c583431982c60c62189c16306250d960b183648623058c188430782c60c1a04dc16301350bd60b182f485db058c17642e982c60ba216fc16305bd0b660b182d885ab058c16a42d182c60b42162c163058909660b182588863058c4de8a4c856b058c15a42af82c60aba155c16305550a960b182a48547058c151406182c60184526442b82c6171a149c16305250a360b1828c8517058c145425b82c6096a121c1630485084e0b182128853058c5818a4c87e7058c1f9442782c616d2210c1630b5d07e60b181f8882b058c5c244138cda14021f6c7a3199503263b489cd01920a3a1f2c83507c205aa147cdbb051d08e629e831c83f731040ff8c8b1482328423e82390e2a07ea0daca3f11fa2e440da43bd81a20ef20edc73f03b61ff21dec9930cce03544728ae103b704740ed40c193ba28bc0604357845238d4408428f851e1434397435380f20d4c1ab8b9b082e0fb20bbca270e0205da18eca650ca61134114430f95a2108438f8afd12be26fa16ecd6b148a35542b0876907fd032664587bd0ed2032435283fe85af24e4161c45504a6133411442ad89321c8a142cc8b163a20f430242739c8639144d3853108e611d412f80f5077907660ec8c52848f2924712830f127e35545ac83d884230f0c01980ac832b29142538a04816f290c0d082471495013619e80b6808f290456b8047042209cc026416d8b2e05b2028cafd00a1029e0b589f7014d05ae6dd82ac82d328fc3cb858d0ce223dc3db813682af165c14241518b1a1e5c16b40898112291a07fc9450a920f62044c007032a0b74524808907ca292c0a885690736290c3bd866709522e140358a3f0b1a1e5c1e0876f0db61acc145867911ee0fdc543892901fe215c18e80a282a328f41df815702a205ac0b482c705860c2c1d442dd947a0654131807901120a8c1df839b14862e1403586670ef6264c31c8147147e16343cb8ad50df2185447b818102d60b74051822705fa120a203c3f707f9101652582f90d7504de09b8a3e87ff2c7414743e5832a00c452542ad8f1a10520e9ce250ebe0ab420a81d2855b35ac3af8a39051d09be327826e84c300c46f141d3927e25141ec419582c60e6c521877b032a2e142378a3e832b02241cd8a43147e1784569806b0b1a179433388f7170a1dec0ca82a30722264c31c8acd068e1a441b587db15c2028a0cac0070736290c0868a3f0cce2b4c2c685e911ee178403585e50f3e378c5258ccb18a631041128597166e27c42a2870b14be1dec2b08d6b149238941fb819507ca28f403c8a4905f20ab4130855106b6044c0e98b0c87cb35544e68dbb07ca24fc6d3873107b109e613c8a4087fb129c17c85d487cb36ec003839b18a631041128597166e20244f8870b1996297c3778da715a10f667128a491c6a0f6406140c18c9e03020aecda71b761082038c07102b906b6620854482bb332c0acca411942248a038c3fd1496291c51e807907f20fdc0388c5302b2291c51e83bf0736144c03c8255035a0d7c02941598f3631042a24071949605742618a47147a0efc289807902b2219c223807108520f921fec5970da22904650859713b611f453943f984aa06421f8ca4706b606fa1c2c3850e7d0ce60d080730f96010408e827e83cb01e410d808303ca1fb413f40dd81ba02f451b423183421d2c11883388207084421181f1024a073408143ed89a2058455f43eb813a0bb40d4826908b50fa628f8052870b00fc555437b8e6a02aa1acc26904aa11ba137c827045109261c28a46810f24fc04340c38c9e030a043c64f010d030e4088228810f204c114405d82c6292c51e80c30ce61e5c2f28a45039e059c520808705da09a40358a4700f20be4179805d148e269406186730f2e17942c486b306b20b8c3f382af148a0be40378477084a0624155826f07b50176524840116c227fc02e8550838701ac5238079148a27fc5b0408785f2291c1248841010e2922061c167148a0be452381cf1486098451e872506b620b40e140c18e4608a2029c05306f502fe06180bf0181051e03580d1028d00ae51e802b148508a6114816307fd093e0d0824e877b0ef451e42eb85d628fa078c0f1147906ee4ea81ba86e728fc1b98a4c87cf149451e40ef81de28f21f2c39b0d5506de0db8a428133281c04c4101948604045264249873609220c4c189147d029e053877c81e7068407943098a46250a05ac309016906461cd819087c71124035438b87360e2a102c20515b50f7e4c6806a879f01ac1e78a4c87970e6c32c8a4c87830e6c4e88a4c876f0e6c48643b58736228c526410b821614da064c0c90ebd049e0938536856f1d5451e410d913601aa062c0c500d501ce1cd80728213001c08681091182145c1b44055948e0adc02a439994860e6c64584950445074662081d084530e6411443a391f2230c1d5439f948620b44b6439b805628f2035c06b14790e661f8816282ab) (ReplayFast.packedGroup 6 0x12e44e380b0812b17a41f983b50f2e009c058807f00ee290203fc0830cfd01de0d481a1013900d651e8007014a292451f85e907e600d45228a470a26292c12c837d0cbe0f1c52087a3098601dc182807f04fa02540528a491482292c0548460812b2af41f5407f947a292c01a8a45147e001c12c837d0cbe029452485e907e6291c2898a410f46169403b83010182272c1fb813109860254072835f0dce01fa072caa1040103060d48797013901de51e80a51492292c1fb8a41006a291451f87a31996001c6458031188208941118a6314be35540eb815907c2369c04a8ca108fa0a6c1d088351b761c541878a470a2620042b08e2511da35ac16e8769052e241c6e1807703e210cc21b82bf09560b842c68b1f067629e421e83d880ef28f45258035148a28fc6dd8da70ac2355452087a31996001c6458031188209640eb81591ad61da44838dc3044a088c5318a5f012a328423e829b074220d438a830f014a389452383e105ba0a5c524851306fa0f1c3db88ed0e3e29e41ec8205070202a41ca81cb06c601da052ca4b006a291451f85e904b2025452083f3014a0df41c887b7078e026c222844d169621a43dc84c30262023a054ca3d148e0aec171825911d60efc3f380a8812b28fc51e8035148a0fcc525800914821e8c04a83910f6e026c3cb809c812b28f45238a4b149229042d28043058e06fc0e3851f026901d66208156806b00d452040479b4e2b4201ac047006a2922023c007012a322c5e88b630446298c51f847d19420a6c0fc82b5090203940ff8299008e369c03a8a3d000e322c525862307da056203ac47f02b9011e51e82b9008e1c7c04a81a904b2292c6e78dd1115a22cc51f88ed0bd2001c10d8103021221a409288b111522c7c1f983c305f207e415a8a4700f22ba45bd838d09f627541cb841305aa0c7c3f08455136a0afc0cc807504be0a2428d880e80eb28f452382c700f228fc0d485170556277c0e2820904d2071c28a842303061d3c3ce878b156a03a2023c481008e2f440ff8095000e039451f81f9056a36ec3978da708fd011e0238a4b128a29e41308a3d012a2f4462081ff000e322c52587a31996056417c83c3057228fc2f48ca103f20ad40d4847d07e60964476835d0992291c6d380790f2e199c4848bc1168e0e5c47f82c9130a36ec6ab8dc30ec227642b28be501f601d451e80fd0846001c06d80050e3213440928083065a067c28b8289030e0da428d857e80eb1dc452a8a510b960c8431a84ab00e9011e29e8a3d0572001c51f8bd1012a32840fc82b508fa322c5258483090e00c43d180351882332c71181ff02b20a5451e8a3f006a23b412c80951496388c1e182b903f20ad454d8a4700f21ac40238a3d00f2096471181a907e6007c4d3849104521c8c4ee8e3505c6112428b8329038e0b1c2ed84230581011e4ea83970182026c21c81110fc20afc13b8357147a292c52382590f4628fc04a81a907e6011c43f4357934e072c248835700a90a566b589d5072e03046dd8d5708720a546e187691b4e049c48389d9173629545e08564890f24ec14f80351c4636ec6d38609090e291c51e80791496025415a81f9147e0ae471189d5018210e408882bf01361f841cb825911e20f0c1f98a9b091228f45258277012a0fcc51f82590f4606a4023887e8913269c24882290e46277471a82e30892015428b883303960ca41634487947a292c04a8a3f000e0ae413081f9056a2754060843902220afc1cb8d570f46332c62083c317a2328464583f31ad6121c499848904b20b8c22485090a2e01da244ce3513ba194c114872309de1462243c9a7092208a439189dd150638d2241c2c3006a388a240ca4b0062310223fca3d000e322c52587a31996056421ac39315f910863e181e486f719b40dd435d947a02545e88c4103fe001c6458a4b0f46332c0ac8a3f194207e415a847d1ad60e5c6dd8d571b861da46d382ff947a332c6458537120e27645cd8b9714aa2f042b240a1947a129c52382ff0141011e51e8007043a05841e1826916e62d1c4da851710d2011a060c5e902ce19bc71a857101810d5e17183568573291c3338a3d079a01e451f83f3121228f401c801d003628fc2f4837b034d02863088a3c812b28f404a80091495025651e83f3012a09a412a859a812b029415c80a114920fcc1ae8a3d148e0f3403c80950f7200e42af435d84b2113215cc3f306ba2b9435440a194960fdc25384c305f2175204ac2591496130c09882b9088a28f41f98529011e0f34523408f947a0fcc04a808f081a108428b8a0706f2028404984528573008400e8a49057210d2089c1130806154223cc4cb0e1e04ac1ce4473944e08e66d3812714720e7449c87d3047111c658e815c87270e5c6ab4077948e01dc1c9404782c6011a0d9c16303662932171c16305c511be0b184bc8213058c084405582c601521f5c16307d508c60b1823084a3058c128400f82c6003a080c163020105560b1815481b3058c06c40cf82c6033a037c16300dd11b60b1889888d7058c488437382c60dca234c163112111960b1885a88c7058c41b43d582c60f5222fc1630d9d0e5e0b1839688ab058c35a444d82c613d21cac16307290d9e0b183668723058c1c8438b82c60e2a17dc16305f50e1e0b183868703058c1c0437d82c60df21bac16306e9))) (q (ReplayFast.packedGroup 6 0x388c14b8a4908fa27645418e3504aa09140ab8a270caa095c1ea8135134d01665208a3d022e002447583bf1ad600c4521839b08fa322c650829b00f2068412a8ccd0ac20e645318a5f053212bc02c8a3f148228f40188a4311d6068412a85e30b1a17045b785a680b3292c12281b7147e2f4413e826d04f6314c55387130b1a056471a8027015a0b9c30a80531492388c1c880bf1482388c2b08d6b0e6605ac0188a4b147e1c4c71a8dbb14860e6c6458597199a086c10e871f134e01646208b150ebe11946d38624817f25ac0b081df023a03c428b80590cd2264c38b84390d0a28b40bc877112fa288a02cca3d04c200f46aa846a80a728f452081a104aa0e6c039856d09d60fdc0f381eb02421162004ca41147a09640188a4304aa0e6c0d08b4700f2045c02c8a45077e002451e8a41077e00c4521839b00f2068412a8513032215b422d8a4b048a25b40f481650ae60b1c08340099492292c1228305041625b40098009147e09b413d866b02ca25bc46a88d30a1e264c51682c711ae0f4c05f80530a2e144452b81f501c629a430d897d05ea05c2071ca41147a291452489930062045c51f866904b2235452181a104aa091413e8439084e17e417a82870c3604a43ec85a881731cbc0714069928a01a2049c72f0225016605c8a3d14820bbc0188a43079a09641cd8079022e068412a8a4b048a25b40098009026628fc0b2896f11a612ec25082c716c220942ea8a49004e02b4029840d062a145c13f833903ca0e0c21f84270fda072c049805910d2079c22940b9947a29042b582591b7632840188a43073601e423e8c8b034209546668d5716ae292c1788bd101722d8c71187a304462a9c531815914be0f841f2820b12da004c099808b02ca0d0413b84a113b20b1c1588131113e223c2a6882d03be26d458e80671b4e0ddc17189a7120e373c71a8110830729044ba8a3c822f291c51e8a410062290c0d082551496045c13e8244822f233c17e811710022bfc0c14109947a29041368255073606845a3851b02122ca2099ca3d1482290c12a839b03422d1c4b68257048a059459483d700260eca05cca3d00f202e409941098a2204220c1ca41147a29140188a3f148601e426281a104aa163439c88ff084625b400982110ae60ecc122866b091612141cf83350876099415887710fd227cc2ac4117948228f417e803114860e6c0d0825515fe20045228a4b147e16345238079168e060c122826d04f625b4467811702ca167c211857312a617541e4851a8307290451e80311486068412a827d048905d66d389070fa60b5a0abca3d148209541cd81a1168e09ec13683530a2224d209aca41147a00c452181a104aa091413d81b9127904ce51e8a41034209541cd819513c104c65208a3d079a172c4454125804e01fa075c627106a03ac54b4117947a002449241139c6a25144d384688223370c23240619496130403084090ba9042608b8a3c820f10040e38599055104161fb8930802f388c0404013947a004c00b81ab073d013e51e8a4b148e0954027410384b221b451e40fd947a10a443640e99c460b0a072c63b056e1fcc1fa40e3928a370c03440c1875a23e42d340ab8226292204ec7690101025651e8011002e0c2c420408f947a0c143588a7b1536254a042c5770b05010651e8079043a2c2c0204035947a09a412a85788063290401a8a3d0ce617b440689ef007e00c41f985f5148e01e41df80ac806b291c51e80ab006a0214018809514920fcc51f8985034e1e5c47883bf020e199c04e82e70e6a1864002823701c6073442c84c5053a04cc1b28529011d02ae51e80091495021e4ec8ccb0b2e00dc225408584b2021c0428797147d021e51e80091495021651f8095149200c41f9844d148221a4478858d00ee134a040c16b07fe021a034c93b058500c651f8031012a292415a81f9072d00c65238a3d015600c45208415043601e433383f3121206a403480830a2e07c43cb85e9056a0254524825911da039451e841500f206a433383f3121200c40418517012a292412888ed04b202ac5208a45043625ac0428161010207c427c87970bd20ad4525886906d2149c18484550872161c50689c712fa12e425087a908ae135406087e90682037c1d840e5833e14842d68439013625f43e08175119102ae51e841514822914018821b00f2199c1f98909035201a40418517012a29241e680ab08462612055c20f10d21154060803f015503060fc82b506f500c651e80c11496291417883cd00620c8433383f31212039439a85e9034d039651e83cd00f202aa018ca3d007e0ad40fc89d507e600d4018866703760b6423d809514920b5436e85e911e21e5c2c686db11fe069c0718771031626a43fe845f0efd030651e80350062199c1f987970bd207e415a809514922754478858d0db6030401f81bb05b20b5436e847b11fe069c0828771031626a43fe845f0efd030651e8a45079a01e433383f3121202b2018c031149502e645a8a3c8153165c6458ccb035a266a052c10b1272182420d82a1055a08a204aca3f147a1e5c2f48a4707e60efc0528a3d07e6199c4848a47077e144c03c82bb012902963f7869b014a01dc52040a5947a0e941f98a4b0cce24242f483b5077e0f14289807903be27fc05c82c706ce111c51e88ed0f2e17a4525858d097e) (q (ReplayFast.packedGroup 6 0x10c5248a4700f20efc001811d0c5e00e40138009147a29043d18a4304d20bb404f80010a3e04b41694039947a290452587a3148628fc524862f0f2e2914076826905da17841cb4003947a290405b8a4b0f46290c51f87971492041451e804b148e01e41df80390686018c07b8aab148200240188a3d14961e8c6658007191602dc62082250446290c5e881ff1042297c301801b003a1cdc51f8bc10506010431187970032000c7118a49148e01e41df8da71b7625c417686870b3a2ac401385e50bc21a4c34e804704ce10e4189893f013e0c1c21a872f128a09cc24882290e46277471a82e30fce055418c845512ca06741b882ab07b6058c0c24105948a03b413482ed0d0e17843498313072d03c651e800900862102076ca3d148e01e41df80268123024451e40b7948e292c0048a3d02960c141df80b7058e0ea2060ca3d148200241df82c7038e145421180c081cf0e7434080e081c70ad445740a79b76029a070c1f9056a0e4c3b040c99336076413c40bf840e020205bc22d148102960188a451aae15ac2a68080812f19845204073801228f4525830505e6290451e8a4b00f2019433380731496019433381cf060e28fc135808d01b62662039c51f038e0fe441582ed147e1794183807317a1023651e82e3077e07343ef8477115a1fbc15e8203148901ce5208a3d006211f46298c8b04ea298c6508061188208942cb8b370e2a2a5c5ad8299011629cc3118da701521c3c095815d1782332c333826b085e0b8c6dd83bf153a01cc06d87df0b3a1c6423b872f040e22b44a287ef0a7a0af46aa8291014901ce333899880cb28f45208a4303420e7a030ca3d0236290202cc15f012e2a82029c17f14810106645818c806300246f14015947a29040d08255073600143e381e50082072a004ca47147a29040188a4303420e6c525825500f200542b6805300b2292c185800880b320b412281e90a75014e5208a3d0062290c12a81a1048100265208a3d0062290c12a81a1016e28fc2c68053148a00244d2805900c1002651e8a410062290c1cd800904aa01e40d08015135a019420e8a4b157215b41408245090a079c0704065948228f40188a43002a01cc1cd81a1153a0d3c5e88255016e322c666807913fa074462982751042297c0298d5507c202346b58769163a180c3118471147e23c42c687d5148a0dac3f48c4114ee15b410c8a4b07a22d1c2cb8dbb00ca0a3c4cd8e350b0a0fdc3a886550baa11746e1853d08c612fc1c486cb053e2f0417b408d802a04145254065947a290400a80311486095405b87d5149628fc03083f715e608ea030ca3f0b1a10f40464053948228f40188a430736068400a8a9d00e628fc2c688f114960af425387d500a6290451e83cd149600540188a43034209541cd80790ada0f4440084f704f60912029c06100a62174153884a80a70c9410a8a41147a00c4521825500f2068400a80b7147e16344788a4b048a08fc13e805306560baa030ca41147a0f3452584a7057a00c452181a104aa0e6c03c856d153a01cc51f833d125e0c8a02cc617047619ac11e4015802a23340044015947a29040188a4304aa292c00a81150342091413e80f10e72291c211853a802b28f452080311486068412a824504fa02dc02c8a49147e1634478800101ce038c5208a3d01ce00540048a4b0062290c12a81a1050205941cd8a3f0002254c122827b1492003c05f805905b601940648d5712060d84030810f0f5a10e41a4862f148e09fc1e6810904920492030ca41147a264c0188a43120600240d08255048a09f451f858d11e223fc2e783c3015a2a643b583170c5e28b403088e50675032651e8a4100b202fc00080c91c6a00c4521839b001228fc12a80b71b76292c0d0824504fa33346458c5304ea2f444108a5f03a2310453b859713361c3c65086030c46388c52488f10426090c2a680f1050a057414781b5148e0a5c1ea81570562041a071ca45132617cc42a80e311fe173c07688590c7a2a62073ca41147a016405f8001019238d400a8009149600c4521825503420a040b2839b147e02dc4a98dbb048a09f46668c8b18a609d45e8882114be07446208a770b2e266c3878a49001e328430186231c4623c41098243057e039c16d8111147a292c0188a4304aa28fc2c688f11206206c5238791079a175418b80ac8223355c2a6828502ba0a3c14b80f1036a291c1ea8157020f195451383031ad503c6468800881cf28f45208059017e032471a803114860e6c0048a3f04aa02dc6dd858d0342091413e86db199a322c629827517a2208452f81d1188229dc2cb899b0e1e388c52488f10c06084c1218a451aaa15843e3854d07ca369c58e810b1b86038c42f88ff036a2b84232814f0fc5038e4688008819328f452080311486002451f88f104aa02dc21489a504760e0421e8167139e0e540bd80e6817f290451e80311486292c0d0820c80b3290451e8031148609540d0866b048100265238a4b148228f400488eb00b2291408b83bf0062290c1cd80790342095451f8a830b1a091413d80bf0ada0f4402982bd06962cba05fca3d0062290c12a83bf00f2009c5208a3d001201645228d5716ae00c452181a1022e28fc3d1839b17a2060c0a084af1ad6322c66681d10ed236ec4e68ca118a6310453b82850a5a022c55385970192) (ReplayFast.packedGroup 6 0x28fc1df8a4b060a1e5c0038a490162185402885a90e6a00144be8a2d0956264c2e540518b1a28fa026c009148228f402180070016290c00a8a4b00720c1451f8797045a01345208a3d149200b403c83bf0bca2b543698a45038e147c163806709f6072c04c84410722026a026c5410da606a40e383af0a7623e4211858d0b4d010e0058667148500e60048095149500b620a82a30881009638780be802b002451e8a41077e292c558800714920abc260800b148628fc16a82a5013e10341828797012a0ee458088b905da09a43dd877b015a009428f8a6f00b613b43e5896b012e072c10c851108ce0b34592400b8012291c5258305012a0154005840d1601002e0048a41147a00c452580431aaa291c0d08255060a025402a824b02ae000c629839b1916002c13a8bd1104218840288141074e23e41798065000e292411f804d1326143c0fd83e51b4e2bf451f8dbb1c460054029829305161d9c3a6838f0d062b8431786c1005a07bc01c809280a700240188a3d1482292c0218d55148e068412a8305012a015412581570006314c1cd8c8b001609d45e8873d1042188423e82f300ca040c6508715152e0e9c47c805103f60f946d38afd009a001c52480150a1e08fc51f8dbb1c46014c06881ef163e1cbc0898449070e08c401c4053948228f412a850f020606840038a4915c21dc43a2850503b501460048a3d14820c1404a805507720efc558807904aa0edc0ea85d9049d013e5e881d0809b291452580438012290451e83c302920bbc1dc8255148e013c03c8095076e0154079851b12a9010651f8007149228bc5c88a6a800f292c51e8a41006236ec003800318a60c141fb84c1148e369c1df80431486332c3338bd10e7a1fec404827107fa2b0c5918d55035a0e842cb870b14be20d4020810d07c616740298051048e107c0268b24808329040048a3d000e0fdc5238043148613041fe8d550006314c5e8873d1012332c1d087fb060a2c8c2cb81ad0e16297c41a8bc1148a2b0c13886670a2601e46d3846100822bf40ae80590232207404b851d0a4e097c2c74059806228f452080030b2e31046dd80071c6a314c39b83510a9a0a3c4a280ff0a7a0c7421680dd112625c2029c73d14d9013600483330755010e0048a3d14820c141dc800707ba068412a839b078a13041fb807b0baa111c10f805300da20b41678457083a10640f040079482002451e8a4b000e290c00981a112da05945378a46800f291c0148a41147a0efc51f80030f2e199c5258305000e015402c81ed00be20ac17680430bca144c026830705c6080a02cca3d148228fc5258305000e01541df86670f2e01e4289804300b228fc00186710086000c51f85e505c61e5c04f830700e61f9447b873a80b30bb41348aab004a0b1c1f44055801228f4392835f1059010e0018a3f05c6199c03583c1062203f41014007801228f45258007060a0bcc50040079482292c20181a3025e17c2001ca4b00061324182800680530fc451e40079482002451e85a5148e0bcc02c84468007002451e8a411492292c05b87a3148628fc0318387148e0efc03c804300060a4c12d80fd012a0c141798aa110a2001c04f8009147a292c0318a490006291c18282f301fa0abc3f2808f05662912003ca3d1482292415782e31486109428b838702aa199c3cb82ed06b200e44d88b750c2a04741ba816f0e7d000e51e8a410062292c3d18ccb000e322c05b8c41044a088c5218bd103fe208452f8603147e1e5c03181590c463284524838705c6010c5e086670006388c6d38a471b7611f4071843502ba24fc064844d0052251416180cd066e01545208a3d000e292c05b87a31486291c03182e31492032422681a9008628fc00180cd066e108c29d8001055e109c28b8b1f0e3e0ef419484db1489015649d8dc301c227642b28be717ca17bc1768a41147a0b8c3f2873b055e109c1558517089a06a422f8155148e01e41df82690ef22dd430a89b500fe047400280550ee207f45228581045623d2066ca41147a0abc17184270a2e11340d48a430f2e038c1c3866700f20efc0e4809f064e28342c384df006a2dd405889b500fe047430c800503f9032612e8a3c80c7290451e8a4b0f46290c05b86671492291c03c83bf00c607b4189862f0d26032451e80091496291c54d82d2819329144c983850bad018e51e8a410062292c3d18ccb000e322c05b8c41044a088c5218bd103fe208452f8603147e29240ac86231942163471a80431782165c3cb80031c46369c5238dbb00c603341c887e1086a355c1b9815d07c224fc0728dcf1ba2012404889a70506032405240e5806238d439789450586277449d82531b8608a43b080e50e45018e0048a41147a292c3d18a43147e163402186670f2e291c1df8ab1000e01e4264809f026e0bb42d481cf0f6e09a41e48a4501621ac407d851f01822d1c0ad840b0a3615fa025c0311c6a328402389450586277412982290e460adc4d38283019201240938a34808f0894111882114be06f4397839d1b9e374409380910cf5010e47b8a3e80730b8c2dd81b30a420cdc04d40299b76039c39782831b9e02446e84003948228f45248a4b0f46290c0148667000500a651e801b0032292c52383bf0956264c4638a44800728f45238079077e00a45208a3d14961e8c5218a3f0f2e)))) (q (q (ReplayFast.packedGroup 6 0x5842b68e350792388c298846c8023000c1f7400d88fa2902005cc8b000f000c04440059ad6000e5238009147a292c1828725147a00240028a3f00060054525830505e60d6c032825b06b20efc03c80268007002451e8031000600545258305077e2f440058c8b001a0504620807905e600142cb80071c460ee404a87251562019433387670e9205b45e080270086016412f8267127e01342988050801b002451e8a4b060a0bcc006400b801228f4525830505e6003451e8009147e00ac3cb800714920a8c03583bf0016292c18280c5075218e41c58993058e17840f6832e801b002c5258305098207da005ca3d002a292c1828005147e001c524800d039e00440178065016a011412e82930516096c33a8a47077e01e44b7802701662aac1ac80f90bc210e4005806b054618e41e783df0886264c2fc868702f2050c411881905d2065c35f81f307b5002e0048a3d0062001c5258011001a01940028003016a291c1df823300f2009c01780b301ea2aac55883050e4a332c629800b1426165c0d6870b14be310400d801d0e6e2f445e08901008a19d41dc80191c460d4402c8267127e01341f38050802b291c51e8015000a09541df8079004d005651f8a430f2e0f2c5208a3d0062332c00a800318a6284c645882114be180c23e8005147e290c3cb801b003a1cdc20b8597000e388c5248a471b4e0efc03c8bd10cce038c5e080271942056447d826904c6188c4ec85bd18821c3c0fc820702d604ac49f817507260a4200ac0030b65002e00185b2800b291c0048a3d0016290c3338a4b000a0efc18282f304b600e400a8a3f0f2e001c52483a3003e01ac151838b0ef60f3c31c8147132617942f087c30f8e0cbc01281630c822932012c347039a07b405181c70d1e1b4c566401f8016000c01c8c53003e02a40188009147a002c5218039000a000c00f8c4119160efc525830517a2332c0e88025000e388c2cb8bc100b224fc62987fb1042297c1dc83a3156201e46dd8041006228f40058a430072001451f8003003e310464583bf14960c145e88ccb03a200940038e230b2e2f0402c893f00a6314c3fd882114be0e8c3338dbb05160a4c3cb8a491b4e00b44d38a2f036a015c3608749042e15ea020c05b147a002c5218a3f0cce0a2c1498797000e29244d38a2f036a01040f786c10e92247c3fe80ef04ce185202dcda70059009652080310016332c0018c5317a21fec645882114be180c311847d148628fc5e086670b2e1e5c0038e231b9e37440248b1f0122269c5cc826b06a2328471a802480b3332c0018c530ff6322c4108a5f0c0607443118c41147e01646e78dd10122369c0ae83510c5101666dd8da715a1014e0048a41147a00c4005801514860014149828b04b6292c6dd83bf060a2f44001859717822ac407e8725191600e400f8c4118a606b466581d100a6290451e80311996000c62987fb1042297c301862308fa28fc0038e231492145c288850b06de10ac6e78da705d22b44650899b0a8e24fc103870f11ba042c05c40538ff6180c4108a5f0c460ee400380790cce388c449809704be099c29880430e1e0134053893f00a336ec6d3802c809b28f41df80071492373c6e88b7b116622b41b68ae1067d010e0018c53015100b601880071c462924001870f02561cbc4a282c3092224ec1148dc30e461d844ee8d571c6a0e440b4401f801228f45208a4b060a0ee41df8ab100f20bcc36f81d504c61b4c26785d9043e147c0be81e2800b290400a800b1486001c524800318a600b4645847d04ea013462081ad0b2e16cc0b686d10e162a5c054870f148200c451e800b148636ec0038a49002a00b4645804d1882010c001816d1996314c13a85b30c0611f40d685970e161b4454b8623147e1e5c071807900720efc711801f0e3e029c49f80530012290451e83bf1496002c52180051562013402180071492005401681a90e8601444d38a2f043a1b040b087fd03722c4a028ca41002a001c524800b148628fc00285e503f20c1c22f809b005a322c0268c410086000c0b68e231996314c13a85b30c0611f40d685970e161b4454b862300a21e5c1c888f70fc202941b98e3505c6055417d815100b22662029c4410b7a145c1348aab1b4e04ac3978945058624ec6e187611aae355418a87f9072e054c4ad401f9482002c5218005147e17940038a49002a00b4645804d1882010c001816d1996314c13a85b30c0611f40d685970e161b4454b86230f2e388c0f8801f134e014c13485bd069a07e416f845f0b1a0e4447b87e1014a0dcc71a872105c6055417d805902a1014e51e8a410062001c524801f134e002c5218015005a086c0028dbb147e1794645804d1882010c001816d1996314c13a85b30c0611f40d685970e161b4454b862300f200e471184ed00b628f45208007149200b410d80791c4606a40fc809b0fda020c28b883b05f6014a02dc4410b7a145c6d3889303be04ac08e81a502ba2c3449f8a451aaa264c3b088e5073a370c58f806880b3032c15583da80a738d40524005947a29040038a490016290c00a802d009a010c51f80790f2e150401a807700a6073c3fc809b000a10845224053947a29040038a490016290c00a802d009a010c51f8797006a01e402984ed0009014e0058a43147e1e5c01c858d0181001651e800b1486) (q (ReplayFast.packedGroup 6 0x1c9401687670e92332c52f8a75139a057401580d905ba373c6e880ff06de22cc4568ae10df205f44bc402d8012004451e8003006200340058a4705260a2c6d38019147e2f4400f8aa70b1a1e5c36d8b63044620840128e350026103c6aa8621148a36ec39280950ac201e41df825b06b202b46508715152e00b451e8011000e01e46e787e306de1afc3bc8217012d00b606c89bf14e6332c04580550302089a015c00b00221d9c6658bd1003e2a9c0ac4013802228f417c8a3f003216343cb801f0db6291c1458293002600ec174806f0055004e51e8011005a004c0088a3f0f6e23dc00f87970b1a006406b80db0d7a2164595863d026e0e442038a48802728fc3db88f70f2e16345238079077e0b940098137005e28f4001801105f228fc47b87970b1a291c1df83f7094e0af41fe87d516320512017ca4913260a94317802f01aa1f6c3e381790ba60a3421884d6805f00440e68b71010a1864490402d8022002451e8a4705f20bcc00c8a3f0b1a1e5c00f86db05160a4c6ab802f005a0a3416882e9007600e406980db007e1e3c42c83f712a6232409c8033057e1744255831a807328f40188005001a001c0058d5717a22d8c111801f154e2084017802d19421c5454b89cd16ae03ac1748dbb004a38d46d38a47007215f406a8a7102d61674397894501fe14f418e87eb0c9e24ec1148dc30e46241c4ee87691c4629cc030808a807723dc2dd860f0b4100be51e82f900de291a016c0110076355c0128e35003e2f4451f87970b1a00646d3802b084a103401f802f001228f40088007000a00c401d8425081a28fc2c6802b1aae2d5c52382f905e6009471a801f18a62f443cb857d0c4e01040ce88ab1c8a1dc45288b2b178200b41fe80750282388c399809c8083004401d8425147e163401580410006004420682f9147e23dc00c858d0f2e007c36d828b052614bc1988043114a170426280bb0d161dfc1ed83fd0d06292406f84388087000c47b81730fb611da020c039194100be23b87db0ee200bc359403f8016001c0068011147a00140188b5705f2009471a8bd116c6088c00f8aa7104228fc3cb858d0032291c1df86bd02761ae409f8ca1165602ec34581391c8a1c5404583fd02821a1c34280eb14e6388c4e682690e9200fc3b485a90d3226e4040403b801228f4005800d002200c400380051aae2d5c52382f905e628fc47b80251c6a2f445b18223003e2a9c41080190b1a1e5c36d8c5300f20efc14582930a2e10c401d80db01aa2e5c3ed84d70c4e11dc7228ca1115a066c38a837f06f2274c54b835b057a27342028e231782020403a87688077001c51e8011147e1634218802b058a145c6ab8dbb11ee009471a80190f2e007c36d8bd1154e314c5238079077e369c12d828b052621643b886b3005e066c4e9803b002223dc3cb858d0fc222342d085a7046a0fec04f403b912e328401c813d007628f400380030022002c006800500622d8c111882119421c5454b8597148e01e46d3828b05261d9c56a85ef199602a46208535178206c40ac8291018e284411c403b86b216a40c480970efe296410b861b015d00e60048a3d000e00340058011000a00c46ab8bd116c6088c00f8aa710421c5454b89cd16ae03ac51f8293051600642c687970db6274c52382f905e623dc0128e3518a6369c2be823502d629c45e0802d10be088403a808708e500be51e8031000a00340058b571b762d8c1118aa71042374423b8ca110721c546c08a9701d627345688a710e5e251429e831d1276370c4838769137e29cc66587a1011500ae00888f70b76047c44e40258006004400f8a3f0f2e163400c89a5065623dc38987e705c60174424830706e61ea44cc401f800628f4520801100162f445b18223081e28fc3cb858d0f46332c012802f134a070400f8a5f0dde00440018a410016001451e82f917821e8c6658a3f0f2e16346d387131aae0284650802b02b206f43b4815d0fce23dc5e883730afa00c4002800d0016388c49f8dbb1492369c523890702ea11bc5138dcf1ba217144ec809116c900be5208003147a002400580050062291c01282f905e628fc3d18bc11996165c5e88b630446369c2e283bb18822a3c5248e23104201f452f802f00120254523402f8aae36ec0788159009606f40ae893e805b29040038a3d05f201e41df826312421b4c01d402b8b8a2a3a012ca3d000e29040088009000628fc3cb858d148e0efc52287b7004a01843698a4911ee0e4409b822d053a0c4c16386a7031e0bf433183450e4e21cc2dd86130b4100960058003000a28f45208a450ac22f445b18223081e1e8c6658d550742189c51f8bc11b4e31044108a5f14ea0574012800b148228f43d18a8f19960562012c49d073a006a00fc00b16c6088c531401b80620044006800b0006251429e8a450f6e2f443cb858d11ee1c4c71a80ff063a0e4449c81370eda0a7418989d919421a9c2b281230fb6294200cc667002100560048a3d08a20f0c03c82c7006606ba009c0030fc21ffc1264011947a29040058a43199a004452587a312ea013a008ca4b0012002c0018a41000a28f40038031148e01e41df8a4303420e6412a8ccd0f4625d4009896d048a059442082c705a628fc5e8852b04fa09ec0ab86630dc6176c5228d550b1a050403e842303d21da439980110b42) (ReplayFast.packedGroup 5 0x332c0ac827514c6328438a8a97015228e423c829b0dde06f40ae89450a7a36ec29b8dc30b1a1e5c47b80130032027c6ab80010fc2147c1b981c306aa03a200ec0310006001c0068011148228f400580051b4e006c6298bd10e7a28fc5258a47004a332c0ac827514c6328438a8a97004202a451c847905361bbc0de815d128a14f45e085970cce31043cb80131b7601e41df8101006a01dc00c8211004e070c00e80239c46012a010ca3d148e01e456a401d801600340038005000600c4008801b134a388c650829b18a609d45318ccb14be1bbc6d385b302b206f40ae893f149236ec0548a390a6e11e46e18945058624ec6e78dd1116622b42c88a3e8037002c0088a41000e28f45238a4b0f46332c00d8159003a01845248021148a0e440098079077e28fc3cb8667064e2aac00c817d03f20a944bc8517088100860058a41147a292c3d18ccb0036056400e87c9148d00766208aca803700c45208a3d14961e8c665801b003a25142cb8a3d000a002c6dd8a4700f2369c51f8bd117822b546208046803b29040028a3d0062000c006800b1b4e292c3d18ccb03ba297c0de802b1c6a006c0148a4919420a6c377815d1c4624fc00e8dbb148e01e418e80c31c8639143b284750e6e02f449d8dc30a6e27645e88bc115aa2d9200dc005147a2904005800d000600c4003802b1c6a328414d8a4b0f46332c0ee8a5f0dde369c0de815d0e6636ec52382dd093a251407f8dc30a7a0c7449d8dcf1ba20124459863b0186388c0308c41147e2f0400d401d806236ec00e802300421c7c4d3826e8053292c01482cb0b462a82015ca3f148228f452587a31996077452f8a41000a28f40018031001a002c52587a3199636ec650829b1b4e291c11781bd0c4605740158a451aae02843b48a491c460a3c49f8945058600b46208bd1005e001c001800d1942369c17f402f9b8624ec6e78dd1012222cc1aa89d917821592016ca3d148a291c03c83bf04c600f4056402b80061c4a012ca3d001e005200fc00d0016290451e8ca1188207fc38a815914e6332c3d1808a803300443cb80e3072d004e0048a41147a001c0088a3f0b1a1e5c523807904b623dc0098a45012a0064186851f005a000c0088031000a002c51f8025002629146dd856117a22d8c111840f003e20846aa86210c4e38d462985971b4e291c3b3802b19962f0424e876914be370c0678a7507ca10446e78dd1128a024429e831d0a96266c0bb402d86b2169c21185c10a76198c0f689ff072e292200cc00b001200440028003006229040038a3d1b4e00645e88b63044620840128e350026103c6aa8621148a36ec2b08627148e))) (q (q (ReplayFast.packedGroup 4 0x5c0068a41000e002c0088a3d000600c400981a1003628fc2c688f7000229142278e35072228ac2b08ca10536314c13a8a6317a21cf438a8a97053236ec6d38a470a26018403883bd029a264c06c8a2d0b39005e711801b147e163447b8001148a113c71a85611aaa328414d8c5304ea298c5e8873d0e2a2a5c37782991b76369c2358b8901b1004e0028003001a002c0038031003628fc2c688f7000229142278e3519420a6c629827514c62f4439e8715152e1bbc6d38a7502ba35544e685611b76291c665815905ba12743b489451b8614f418e893b0326373c6e88049035a22cc31d8061002d0006006800b000e001400880030062328414d801b18a609d45318bd10e7a1c5454b86ef147e16343cb88f71496004c6dd8da7148e00946658159037a057401080a90cce28e429b84791b86251429e800104d216f41a681f905be1f841c883731aae0d54161831d1c4638d44d2826b04760232000c0310006001c0068011147a002c0028da70036314c5e8873d147e292c52380251996056413a8a6319421c5454b8021015228e423c829b0dde06f40ae89450a7a2f042cb8c411b7601e41df80270ff200040f6867116c2008a000c007000a00340058011148228f40018031148e01e451f801b1496009401087f9003a369c6298bd10e7a) (ReplayFast.packedGroup 2 0x1c002800b001a00c40018ca10536006c629827514c62f4439e8715152e1bbc6d38a4b148e00045248061003e06f40ae8733147e163447b8a4505ba113c07f40018012001c0088a41147a28fc2c6879711ee2f445258a470026003c04a800103f600dc36985a7058e15540e340018016003400280030062)) (q (ReplayFast.packedGroup 1 0xa6c6dd801b18a609d45318a3f17a223dc2c6873d0e2a2a5c37780011492018400f873300120be405584a7057a2d8400a880f0152158422781d28013) (ReplayFast.packedGroup 0 0xb001a001451e80070062000c5238a4b1942))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400009080000040a0001000000004000080084000000020000044000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400009080000040a0001000000004000080084000000020000044000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400009080000040a0001000000004000080084000000020000044000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 30, 53, 86, 91, 103, 122, 156, 173, 175, 182, 207, 212, 215, 234] 0x400009080000040a0001000000004000080084000000020000044000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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

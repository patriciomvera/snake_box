import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x188f0a2ac)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xee17c2c857) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21d432835) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1aa334628c3)) (.fork (leaf 0xde1a433863) (leaf 0x12689c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc21742681d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1de3ac5586b)) (.fork (leaf 0x20220438841) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21bc3382f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc538a3) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21e42c857) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1d239c53867)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61b43584b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe61ac32863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61dc3a873) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x620bc1682b)) (.fork (leaf 0x1762bc5582b) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 61 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1622b454831)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xee1cc33837) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a433865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1722d454839)) (.fork (leaf 0x1be17c2d81f) (leaf 0x120810))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19623c45883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1c234467851)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xea1541a815)) (.fork (leaf 0x1d22c454889) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2d452835)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021f43a86d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3446684d)) (.fork (leaf 0xfa1b43584d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x87)) (.fork (leaf 0x16a2a4528a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xea19431825) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a625c49883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xa213c2684b)) (.fork (leaf 0x1da2b45282d) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2b7)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xbe15c23817) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820c416829) (leaf 0x2023846f8a1)) (.fork (leaf 0x103175) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ca33462845)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12781e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b22644b889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2b81f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15224444809) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c2344678cd)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x19222424809)) (.fork (leaf 0x15229c52889) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xf61742d81b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ee39c63867)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba3346588d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c48821) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x10e1bd)) (.fork (leaf 0xe619c31843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de39c678af)) (.fork (leaf 0x16224447889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc31833) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622b45288d) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x16e2d459893)) (.fork (leaf 0xb215c2a819) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1021e43b869) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d232462889)) (.fork (leaf 0x1d21a432829) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be27c4d897) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1021842e859) (leaf 0x121892))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da3946686d)) (.fork (leaf 0x13e2444788b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c437851) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17e2dc53897)) (.fork (leaf 0xfa1742d855) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d239c54869)) (.fork (leaf 0x1021fc3785f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de344678cb)) (.fork (leaf 0xfa1b43282d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xda14426845) (leaf 0x6d05a)) (.fork (leaf 0x1ca2b452825) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1d432845) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa25449815) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d439855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd219c32863)) (.fork (leaf 0x1de2fc578a7) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x18c7112ae)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1ae1642b847) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be35c6785f)) (.fork (leaf 0xea1942a835) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1aa334648c5)) (.fork (leaf 0xde19c31847) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742681d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14624c41803) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde1ac3382f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2bc53827) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b21642a849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de39c638a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x110a1f)) (.fork (leaf 0x1c22844f899) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619431823) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea3544a855)) (.fork (leaf 0x1e61d439863) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 62 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xee19c2b837) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a232463889)) (.fork (leaf 0xf21a432849) (leaf 0x1288a0))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2844f89b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19a2444688b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1a233464851)) (.fork (leaf 0x108a0f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc568ab) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xc21742d855) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c72869)) (.fork (leaf 0x1021fc3d85f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3346284d)) (.fork (leaf 0xe21b43284d) (leaf 0x12c828))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5b036)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca1d434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21d439865) (leaf 0x133836))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2bf)) (leaf 0x1622bc54831)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x202384688a1)) (.fork (leaf 0xf21dc2b837) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22844c889) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f22e45b839)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1922a444809) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a452889) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1722d44a835)) (.fork (leaf 0xf616c2581b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x10817b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21b43582d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023fc60881)) (.fork (leaf 0x15629451883) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xda1a432863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a228448889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1be35c4b857)) (.fork (leaf 0x1e61ec39833) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc214426849) (leaf 0xea1942a845)) (.fork (leaf 0x17a2c45682d) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b21842c857) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021e434839) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x19e334658c3)) (.fork (leaf 0xf61b435863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd619c32863) (leaf 0xced96242))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x10e1ed)) (.fork (leaf 0x15e27c4788b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e635c69893)) (.fork (leaf 0x1021c428831) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x15a29416825)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1ba1742d84d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f63b4758cb)) (.fork (leaf 0x2022043e841) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be33c6584f)) (.fork (leaf 0x1da1b42682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a631c61883)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae2644b893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf61cc35863)) (.fork (leaf 0x1de2fc5782f) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1578fe)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xee1642b847) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1d432835) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19a31461845)) (.fork (leaf 0xee1bc34867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xba1542681d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d632c5586b)) (.fork (leaf 0x14622c41803) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc35867) (leaf 0x12e82c))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1762dc59833)) (.fork (leaf 0xc21642a849) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d633c658c3)) (.fork (leaf 0xf61bc3582b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd619431823) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1de3ac738af)) (.fork (leaf 0x19e27c4780f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf61d439833) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 62 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e22c456891)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1dc33837) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ce33c63847)) (.fork (leaf 0xf21a433849) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14227c4d897) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1722d44c839)) (.fork (leaf 0xbe15c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1962ac45883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e234467851)) (.fork (leaf 0x10416f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xbe15c0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea2f45a835)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021fc3d877) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3446684d)) (.fork (leaf 0xda1ac2682d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5602c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xda1a432845) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1a626c49883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1da2f45682d) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2bb)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21dc39857) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b22644a889) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1722dc54839)) (.fork (leaf 0xfe17c2d857) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15226444809) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xba1340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17a2e45a835)) (.fork (leaf 0xbe16c2581b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x10317b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1da3346584d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc78881)) (.fork (leaf 0x1c22844f821) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac31843) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023c4768e9)) (.fork (leaf 0x16224446889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61cc31833) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe214427811) (leaf 0xba15426845)) (.fork (leaf 0x1622b45282d) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21642b849) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1de3a473867)) (.fork (leaf 0x1021e43a859) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d236464889)) (.fork (leaf 0x102169) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x13e26c4781f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x10218428821) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e635469893)) (.fork (leaf 0x1021c436851) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7a0d416825)) (.fork (leaf 0x1762b45582b) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2dc53837)) (.fork (leaf 0xfa1742d84d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1de3446788f)) (.fork (leaf 0x1da1b43284d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x79072)) (.fork (leaf 0x10e1a5) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a631461883)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2644b893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23646a859)) (.fork (leaf 0xea1cc32855) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xea1cc32863)) (.fork (leaf 0x15e29c4782f) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2b3)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1ae1642b817) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ea1d432835) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce19c31827) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1422644b889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2d84f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x18628c41803) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1322240c809)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e62ec59893)) (.fork (leaf 0xf617c2e85b) (leaf 0x11a804))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1de39c53867)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x10d1cb)) (.fork (leaf 0x1d61ec35863) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f891) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17a2ec5683d)) (.fork (leaf 0xd619c31843) (leaf 0x123816))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x11018f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61dc39833) (leaf 0x106605262))) (.fork (.fork (leaf 0xc214427849) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2b45582d) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb215c2a849) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d232463889)) (.fork (leaf 0x1d21e434865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1021842f851) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c43786d) (leaf 0x130830))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2dc59837)) (.fork (leaf 0xc21742d81d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f23a473869)) (.fork (leaf 0x1021fc3b86f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da3746684d)) (.fork (leaf 0xe21b42682d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xda13425845) (leaf 0x6704e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ca1b432825) (leaf 0x12589a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2644a893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d439835) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e22c457891)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfe1dc39837) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c32849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1822e45a899)) (.fork (leaf 0x1be17c2d84f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13623445883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1a233c64851)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d22a452889) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2d452895)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021f43d875) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1a23346288d)) (.fork (leaf 0xda1ac3284d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x85)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xda19431825) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63d479873)) (.fork (leaf 0x16625449883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xde19c27847)) (.fork (leaf 0x1da2f4568a5) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21642b849) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d239c638a7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61b435863) (leaf 0x129822))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xce19431843) (leaf 0x122814))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13e23c4580f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b2354698c5)) (.fork (leaf 0xf61dc3a873) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762bc5588b) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1da3ac6586b)) (.fork (leaf 0x2022043c841) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21bc3582f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ea1d439835) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023e440879)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15787e)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xbe1642b817) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21d42a835) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1a433863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfa1742a84d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f63ac6586b)) (.fork (leaf 0x12622c41803) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21bc2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b21642b819) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d63346584b)) (.fork (leaf 0x1d61bc35863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd619431843) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15e27c4780f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea35469855)) (.fork (leaf 0xf61d439863) (leaf 0x131832))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda1ac1682b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 62 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822c456891)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee1cc2b837) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21a433849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17626c4581b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f22e45a899)) (.fork (leaf 0xfe17c2b84f) (leaf 0x120890))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19626c45883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e234467891)) (.fork (leaf 0x10116f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2d44a835)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1b43582d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x4f01e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x17e2ec5783f)) (.fork (leaf 0xca18c22825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1f63dc79873)) (.fork (leaf 0x16626c49883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe214426811) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2f45688d) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2b9)) (leaf 0x1622bc56831)) (.fork (leaf 0xee17c2b817) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21dc39867) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12789e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422644a889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1822e45b839)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19224444809) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622a453889) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xf617c2d84b) (leaf 0xb5563234))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ee39c53867)) (.fork (leaf 0x102a03) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61ec3582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023fc7e881)) (.fork (leaf 0x1822844f821) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619c31823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1a224447889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61dc39863) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x20230440841)) (.fork (leaf 0x1da2c4568a5) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b21642b855) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021e43a869) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d234464889)) (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1021842c851) (leaf 0xcd593242))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da3945686d)) (.fork (leaf 0x15e27c4888f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c437831) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xba16c2a81d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1a233c6588f)) (.fork (leaf 0xda1942682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x72064)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19631461883)) (.fork (leaf 0x1ca19422825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1d439835) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x18ff1862e)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ea1d432855) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13225c4a889) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2d857) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x18624c41803) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e62ec598a3)) (.fork (leaf 0xf21642a819) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1de39c63867)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023f4768bd)) (.fork (leaf 0x14227c4c821) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe61ac33863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de3ac678af)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61dc39863) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d62ec5582b) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 63 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1101b1)) (.fork (leaf 0xc21642b855) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b232463889)) (.fork (leaf 0xf21a432829) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be2844f897) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1021842f859) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1a233448851)) (.fork (leaf 0x10c16f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2e45b837)) (.fork (leaf 0xc21742d84d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a473869)) (.fork (leaf 0x1021fc3d83f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da3746688d)) (.fork (leaf 0xe21b43282d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa213425845) (leaf 0x5d03a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ca1d436865) (leaf 0x12581a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63cc69873)) (.fork (leaf 0x16a2644a893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21d439855) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(bitC h 23 1 1 (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x63e)) (leaf 0x1822c457891)) (.fork (leaf 0x1ae15c23817) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1dc39857) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1822e45a8a9)) (.fork (leaf 0xbe16c2781f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x11e23445883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1e2344678c9)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xde13c1780f)) (.fork (leaf 0x1722a452889) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea2e45a835)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11b806))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10c17b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b435865) (leaf 0x12b826))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x5)) (.fork (leaf 0x16629451883) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd219431845) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1a22c448889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61cc31833) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe214426849) (leaf 0xbe15c27847)) (.fork (leaf 0x1da2c45688d) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(finish h)⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1762d459833)) (.fork (leaf 0xf21642b849) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021e42c839) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d633c668cb)) (.fork (leaf 0xda1ac3184b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe619c32863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19e27c4788b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xea1941a825)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742d81d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da3ac658ab)) (.fork (leaf 0x2022043c861) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a632c61883)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e27c4c897) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023c440871)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18bf102ae)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xb215c23817) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1d42a835) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1a433847) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfa1742a81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x18622c41803) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac3384f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e62dc598a3)) (.fork (leaf 0xf21642a849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10ea1b)) (.fork (leaf 0x1822844f899) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe619431843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61ec3a873) (leaf 0x105603262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec558a3) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 62 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1622b448831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19231c62889)) (.fork (leaf 0x1d21c434865) (leaf 0x128820))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4d88f) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x1be17c2b84f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1a233c48851)) (.fork (leaf 0x10716f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e2b4558a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3346288d)) (.fork (leaf 0x1da1b43584d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5702e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xea1a432845) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1a62cc49883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c64859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2bd)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1ae17c2b817) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21dc39837) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722844c889) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1722dc4c839)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19226444809) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1a233c66851)) (.fork (leaf 0xde19c2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xde14427847) (leaf 0xda1341680d)) (.fork (leaf 0x1d22a453889) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xf617c2d81b) (leaf 0xb6565234))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x104a07) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21b43584d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc70881)) (.fork (leaf 0x14e29451883) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe61ac31823) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023c4688b1)) (.fork (leaf 0x16228448889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61ec39863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xda19426845)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1762d459893)) (.fork (leaf 0xc21642b819) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021e434859) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xce595242))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021c434851) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xda19416825)) (.fork (leaf 0x1d62b45588b) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2dc4b837)) (.fork (leaf 0xba16c2681d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x2022043f841) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1b42682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19631c61883)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2644b893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b23544c859)) (.fork (leaf 0xea1cc32835) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b5)) (leaf 0x1622bc56891)) (.fork (leaf 0xee17c2b847) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be33c4f85f)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca354668c5)) (.fork (leaf 0xee1bc33847) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722644b889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2b84f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13224444809) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x15222414809)) (.fork (leaf 0x10d1a7) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea2d459835)) (.fork (leaf 0xf61742d84b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ee39c638a7)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x19a32c6284d)) (.fork (leaf 0xd618c2582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1c22844f891) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xd619c31823) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14224447889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61ec3b873) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1722d41c835)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 2 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x16e2d4598a3)) (.fork (leaf 0xf21642b855) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x106a0b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a232462889)) (.fork (leaf 0x1d21a432849) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1762cc5589b)) (.fork (leaf 0x1021842f821) (leaf 0x121812))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da394668ad)) (.fork (leaf 0x10f18d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x16e2cc4b837)) (.fork (leaf 0xba16c2a84d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d239c64869)) (.fork (leaf 0x1021fc3b85f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be344678cb)) (.fork (leaf 0xfa1b43284d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x6a054)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023045e8a1)) (.fork (leaf 0xea19422825) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1d439865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x20238440861)) (.fork (leaf 0x1622bc4782f) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1622bc48831)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239452865)) (.fork (leaf 0xee1cc33857) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd219c32829) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17627c4d893) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfe17c2d81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19623445883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1c234467891)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xba1540e815)) (.fork (leaf 0x1722c454889) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021f43d86d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da374688cd)) (.fork (leaf 0xda1ac3282d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1b432863) (leaf 0x124898))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16625c49883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc214426811) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2b45282d) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1762dc598a3)) (.fork (leaf 0xf21642b819) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1d239c63867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xce19431823) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xee1d439863) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xde19c17827)) (.fork (leaf 0x1d62ec578ab) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc21742a81d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da3ac5586b)) (.fork (leaf 0x20220438861) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21bc3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1aa324628c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf21d432855) (leaf 0x134838))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8c47f5434d909a212c0f2434993720d221a5c8b7185622f21a4c9b703c907de0fb8b66868f26444c98b80868b2db44c18c3713010d0e4878b0714450d065b58b4311750cfe4218b7482af055c3b88b72867b17845ba432786b60c9a19dc165052d0ce65b387830ff90cde218842d03cd07c60f88b66866b26146198988866726544c781e886632db44a48ac313010cbe31085dc8653277c194432b96e211dc22e432993c607a2193c35303c50c963c1875c86472d9c4038c1310010c8608b811903cd0c765e788668637188c2ee4319921a299451242ff935a26c40f242fd930e2db217dc2f9090a078c184838885f3121417bc07f01dd0bce5b8835504ed0bc6805901a8487090c73142ef84863982176c2431cbd0bae1218e5c85d3090c72d4105820a35d2173c1051ae50b8e0828d7085bb04146b742d7820a35b211bc2371acd0b5611b8d6485a308dc6b142cd846e358215ec2371abd08e611c8d48857708e46a342b98472351215ac2391a850ac611c8d40855709bc67342a984de3392152c26f19c50a2e1378ce085130914662425184a232d2143c2511965094e1298ca684e7094c6524241992e09cc1208c88850b09cc642428396c21b2a140cb610d9109fe5ae86ac84fb11e45b8427b8632244c5b942799246295213bc46f08b909d63be880484e31d343a78b8084af01ac0f1424f9cea39dc125c92516d9090e72b80011cb107b60f68b66804f2d8c0848027021d08fe03f807684770e240178390847334f41058d3e846f356c6ae81738f122d9c0b941379a962ee46a641059ad208446b540fd9a2203f4689400b8016348c6888d13026e002c136826f1a46041466b8ce719f2002c6928d011a1504de6758bb119d904166898d11199a2e9c667400b84ea04141378ce904da336c12b8ccb04a232ec09b8239047608fc12182370016406480b8c4a8017002c62c4237846e319a121c24b18e108fe1218c7e847708fc64742398472327a09bc24f19590416137826d048a09441298cfd19fe33ac6768ce719ae33646668ccf198e32d46538105048208ec6438c89190631dc09b8c74820b325c6488c93020a09c213acd011a1d09ce1398c7303d631d2139c23b18ed09c63978b6284df33741068cde84db091412b8cc8848b09b41378245048208ec64c8c9b1926321c6448c8318ee04d463a426f84a632a2136c251196d095e12b8253049e32aa12bc2511971094e65080031945094665782051961093e11c8245193908e611f8239191908fe121823f18f9090e125824318dd092e125824f202e4054624424f8016315a125c23718c9091611c8241191508e611f823918f508fe121823f18d9090e1218245202a404c623424580163152121c23718c5090611c823b18f108e611f823918d508fe11f82412026404462242418016314a11fc23718c108ee11c8c69047608fc807900d188108fe0058c4e847708dc62e4239847208ec808900f188508ee0058c508473317c11bcb5f18b5002e5ad8c4c80130024600800a846700245ff800a846300245fe800a843300245fd800a842b00245f7800a800f00245e9800a800b00145c88006842300145c78006841b00145c68006800700145c58006800300045c48002841700045c38002840b00045c2800283d700045c1800283d32d845ae8b7c83cf2d7c5ad8b7a83cb2d745b08b7883c72d6c5af8b7683c3002c5ac800883bf002c5ab800883b7002c5aa800883b3002c5a9800883af2d3c00541d59696002a0e9cad70015074656a800a8363286400541af9266001a0d6c931000d06ae4978006834724b400341a19252001a0cfc8ef00150676476800a833723ac00541998f42001a0c7c799000d06163cb800683071e4c00341818eae000a0bfc71b000d05f638b800682f71c5400341798e1e001a0bbc70d000d05d6371800282d31b7c00141678db6001a0b1c6d9000d057e36b800682bb1b54003415b8d9e001a0acc6a3000504ee350800282731a7c00141378d3a000a09ac69b000504ce0038699000904c600386970009044e00386950009043600386930009041e0038691000903fe003868f0009039e001868d00010396001868b0001038e00186890001038600186870001037e001868500010376001868300010366332800881ab197c00440d38c6a0022068c4b5001102fe2598008817b12b400440b98956002205bc345000902d61a1800481670d0400240b1867e0012057c33d000902b619d800481570ce400240a9866e0012053c3350009028e17f800081370bec000409585ee0002048c2ef0011023e0c28004810f060c00240818302001203ac17f000901ce0be800480e305ec002406f82ee0012036c175000901ae09c800080d304dc0004067826a0002032c0b90009018e05b800480c302d4002405f8166001202ec0b10009016e057800480b302b4002405781560012029c0a9000901460538004809f01d4000404b80e60002024c06b0009011603480048067019c002402f80ca0012016c063000900ae030800480530174002402780b60012012c02f0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1da018c1eb006107ce0f98b6689ff13fc5b944fb89f62dca27cc4f916e513f627e8b72830f08440c3459d843216ea0f7c1ef16cd07060e08b648b3706ec5b241b7836e2d922ccc1bd16c906fe0df8b6485eb082c3ae4007800e0bd22cbca2716e5164e5148b728b231fac5b2458f8fda2d922c5c7e916c9161e5158b728b0b08cc5a6458395ee2dd22bfc00916a115ee5778b748ae322ec5b5456b95f22dd22accaf116e9042e0858b62821304245b1454f8bbe2dd22a5c73f16c5152610286e88a8b1d0c5b145438e722d8a2a0c74116c514fe39d8b628a7722f45b5450f8e7a2d8a15cc8b716d50a964598b6a84a7002433a40c38572030c6988d331a52349c680811f1a22345c682825319d633b4064c0c916e1030e1528d110a1e3404682825319d6030c676453996d622d20dcc1b916c914d65ba8b291086112a065c0cd0196078a0fbcb6702ca07e40fb45339b5a204c6d7452d866e0ff21a1c34316e514ae26281e2821f043c5b1452996ce202c13a452796ce0c8c0c1880f03d114964f689f31701148e02281e68a432b1428fca8f18722a1a256c4ad19290a961528d1a86b70d6c7ef451d86b63f72287c2a51a3902360468cc0893f127c668450995762a3a283c03f00920e2a205c29f053a079c188840b07210a261aa835905122a1a282c0a105b20a32280c265177609a227acfb9158e3eea277c20d0de627dc38e44ed9bfe224470044e99e32279478d44e7804e079a056c389015a0e2a272c81f043607a400281e689bf38f40ab8e3a89b338347078dff1c0237cc5e88dea89733b244cb8eca896b27bc5c0445b96e2116c5d68464896703bc5d580ec8963237c45944af87222e541c6405580aa1b145b1437b953e12320fac1f516cd0cbe5828b0117010b7e2308be308b50aa65658407150d0a265658b6c84df2dcc18a860909ed09b61978b74848b03dc5ca80f2847318a4146423785360a520abcb6b02ae0b7c4718b6682af239c5b1415586f62dd209bcb670f0e0f0a082cb6501f60b0c0dc40fd83d61a9a07dc15502ae2d92005c137095e041411b82511ab208e4154828900160914136826f1a72349c69d8ceb1a0203ec6758d27019e32f207dccc519b203f46768ceb1a52349c6668ccf01f61c945b140fd99ce33546728cfb1a1603f468f4289851233d46808d08855334041548d0b1a42002c69d44af9af2360a09bcd971b2a12bc6c281371b0d12be1288d5505aa0b9c15dcd791b01094615d84af054a348412882a91a1912be69b82a51a3634446898d351a522ecc69342a584a234046844253848233c2128c241051233da120c2a5095e12c41288253095a0902258c08d198512be24f8cd2895b2db42568b6319221b1464944ad9922015464944ab9c92001c72544a79d06001474244a59d223a4c1ac8b708947128c5b18f4d09523d2a251cf4b07063d32224c4a308922dcc7d78ab31f61128e5b28faf0af23ec2224cfaf0aea3ec21adc35b1fb610747ec435b96e60d6c7ed84491fb10d6e1ad8b7489433fec1198ffc8557400c004900485530a2467d82ab093e09b466b42898552128404682888943127c66a408d997a023465f449f999a0294667449d9d863b6475e8eb2893707a410681e689331df4401449393f627e45c0448f80020d44247448193321202247c30b060112365478c3b1511120e7c785271f2112064cf81e888fb2a7c54644798852117a238cb7316da243451581a3035e260a236c93b153a2a32234cb6d16ce2b2c19c846d123e11a2236c407130111a619c81e488bf25241b8416796ce20040c1816703d1114e5b98a27186228a210ec21d16fd060e5b383c303062002228c3e707ba079a037c06f0132079a227cf191e360e844fa8b6e88972dd45778c3d15ed11262fc843b883a2dca21ac5e316e910ce5ba8b2715dd02ae20f80ab084510a623b8b70883b2c2c2fe8b7488170a6c14e82a103ce0f642058b7e8837087c11081e288330e4411d8b7309fe13dc05a807503cd0b1e46682c716c910565d0826688270a740a68268881b01045b2440b8aae0f6c1c84409844201da203c945128e07921e0c0c116c501561e0805516cd10165b9855f098613da1f6c51d0a3e079a1ebc4d709aa078a0bbcb630e7a05dc39c43d5939a2dba1e9ca2316e50f4614e829480df0a34149806f079f0a7c0f343cd919a12141e5c08b01dd0f267c78a691f210f1e4f889f703d10f161318b9d04cd0f0e3fe8b6687831b1c5b6434f8c460d3a1dfc82510462e02036c06d03cd0ef63258b7087773f843168fe286b73f647ed835b161e2dba1dcc8051806200a1dbc60907e50ed66d98dc8876737fc1518e00822304445b143b196d622f21d7c9d516dd0eb62f58b7e875714b45bf41f196ce07dc5df81f08753295c6198a5a874f1d9c3ae43a58f0629521d1cfc304323f121d0cf1908663c6a1cfcf8f1f2229bc53881e8873b3bac780439b9eae08547ac439995962a4a1cacfe507290e5e26085de846308c47f7439584623fb21afc35f16dd0e4e5318a6117010e0e5078b6c87032c8c58e8b8086f717945e585dc86f32cfc59188e516a10dd65a18a8e86e71dac0f4437188ba2dc21b7c5fb06db088c2f1436589822dca1b1c8350eb90d862fd85e286bf0fdc5ec83f886bb3e3c2908f9086b73f643058fda869f088c2f342319fd2) (ReplayFast.packedGroup 6 0x6b41e946db83c6106c09e46d994ca299c0f446038dea180a2dac1570b691b5e5b281fd007e06ea14bc29517520a5a20ec5fb083a156236aca9f15251a561aa80c70d2914ae261852a87970b0c1e546d385a60b6c5bf46d196de1aa434f808506bd1b3e46b88c306951b3618485ac8d9700d4063818b00611b2619685ac80cf01a403385d485f3232406282f886df0dbc5ba46c796ea188c2ea86c5845a08ac0f146c396ea17dc113854e8d7b0b0c03e80ee8d63055c15246ad91ae23042da46a983f207f419b46a782d6168a352c4d309a2078a351cb650ae6054c350c1b7178206e234fc1f903fa079a34ec08b07e51a6e18a85730711182e552848c8813027c03e8408883b10743058b728d332d94161814503711a5e5ba8b070ab11a5601b81970061152638f85488d270d9c1b481e28d2324742e8468f9e4a3c9c1d08f0d1dde3be2346cb6b118a15c2345c7e50ae103de07b8b9f01e1127e7c9849e8d133dc47c246879ee23e02175cf651e860baa32bcf1d1e6118f677a8f0e8c773bd478446399d9e3b8a127c24f1d7118de7518eb889573a8c75f44a58956129231ace051c3518ce7028e208c6313946f7462f9bb237ba315cdd91be9126e24d8dc885630ac46d246259b16369226fc2b11b3d129e6c58d9e85d30ba431e8f1e85d30b3431d8f0a859b0b3431c8ef6859b0a1c31b8ee4850f0a1c26f8ed0850f093c2538eba849f093c14382cd05d239b2127c24f1d490a1e31282870c6a38ca312c6250c663872312c61b0c62381a30dc4e50c5e37c2272c4e50c56376a272c49b0c4a372a24dc2d70c3636d216bc2b105ae368211fc205047d0ac615e82b11b190f761f3899d134e0f7424d44a19032084c272444996d6237c39088b286c7082c3c1876906c50e9e105884b074d0e8e5a4882a85cb2d2436642738cae0b92120c2411a2e09cc2508d2e857b090415e84491a310d6e1d1835a8ca319441ad465587461952342c6510ca91a0e7c68f9e8d033e2c7cf467f9f1a3e7233ecf8b1f3919ee7b58f7c8cf33dac7bd46779e760bba33acf171e5519ce78a8f2a8ce33c5c794466f9e2a3ca2336ceeb1e0519ae7628eda8cd33b1c76e466785c63aba121ce270485199671482428cc737f470846619bf6384232fcdfd1c2519766e88de48017002c6e0465b801636fa120c65b048233ca32dccef1a0d0aae7f982aa85cf3fc415542d59fe63fda15dcff11fed030e0618da8850b030c6d3400b8186002c6d54251850a363a061c65b05760b9c16a80c304a2355a32dc2851b2519661428d9085573fd415542319fce08c21adcfd706b519567ea835a8a3b3f4c28e46539fa214721d1cfad074519467d583a2895b3ea4256464f9f4e12b224fcfa5093d128e7d1849e85df3d2417742ed9e8e0bb21cdcf450736128c7a8439b87363d7231ecf070c773bcc31ccee10c6f3b3426fceb7094f093c75042e39ce60b8a16ece7105b90b4673782d0894b39ac166424f85d212942538e69049e39e2253c4a71d0d12962528e94848738e412142b59c6e0ad2145ce35051512ae718828685d318d417484ab1c5e137c71f44ab8956393231ace190c67380c318cded0c5f375c315cdc70c4b36c430dcd9d05af0ac46c442bd9a5a09ca158c4a10c360b5c15e8d4f1a560ac230dcd791af5128668a844999de340a046cc8301190bc6640808c85570bc415584a120010aae155900885e30bc422484a11ffd1126155900687470e8c7e084491f6d0e8e1d18fca895b12b47df84491f6912b61d18fc8893f127c7de84491f65127e1d18fc685df0bbc2518f5485df0e6c7b042ed85da128c7a942ed87363d7a175c2eb09463d3a175c39b1eb50b8e17182eb049e3a02175c4a71d1d0b8e2528e9c85bb0b74171824f1cfd0b8e2538e8c85bb129474d42d185a20b741278e7c85bb129c74542d1894a3a62166c2cd05a2093c73d42d1894e3a22166c4a51d2d090e12182cd09be391a166c4ab1ca90ad617782b509be391215ac4ab1ca50a2e176828b09be390a145c4ab1ca10a1e175828709be3902143c4ab1c9d0a1614282e30186354c16842859af235fa139c27305ba0b3415a8d5084e735e46be408d8516127c046828704e60a1425644a98ed220f417a427d9e8209f479f4383870612a45b145dd96ea187c2ee460796ea188c2ee413d841606540b5813c896b3c6478d844f0969180e10286ed0dd112665b3880b093117fe5b8849705bd01de102807d00ed12fe10584bf028e04f220ac29d029a105420945fd84160e9a2fcc205013e01da204c20508110f460b283d08603000418584bd0601179610a89ed14350f06102807f00ed0de65b88a09140e0f04231400980120de2170c15705c10c9610583248bc7082c19241bd9032084c6948d270e96049427241bb96ca06ec5da81bc8bbf17845ba434b86962daa05dc20d0175176e4008b668bab17745ba45d38bca2dd21f9c3f316dd174600088fc8b8b086456c45c1944a2dca2ddc98116d908ce119866288cb11945b845b988c62dc22dbc46116e116d645c8b6a8b6722d45b545b1841a1c722d7c9cf16dd16b600083008b5727445b74335866a2db22d4c98b16d9169e4c18b6c8b4b26145b644f789ee2dca2d1c20b02790fd61fa8b6e87ef0fdc5b743fb87f62dba25bc215096d0fe61fc8b6e8b4308443d2459f840a))) (q (ReplayFast.packedGroup 6 0x2c3457d48898b82303c2c3488790862ca457d4885800610f40f34883808206e2440c141053a0f1243fc00303d121f649085d090f72c2457d4879852a2e8c1484873828a21c6161826090df052c27b4869954a2a4a42fc2cb04c1217624283f290b700f40f3485590aa2daa42ccb6301420a3242bcb2715f5215646c868c90a32dc432482f2804f214401380ab03cd0d26593834915f5214e7598b6d1da63b5425c8e9f0c6d15b6020856d071121465b18117012e043a427c0ef00b603c2424cdad1b5e084c10d81e680e306e4038859a908f2d8c2878c090a812116130807304c920f6187839090631b04287482b865a1b3205bc0b703cd209e5b2876f153e162a1cbcb750bea0e5a02ac05516d909be5b9855d04dd2096030805b04bd0af612082bd0f4e3442411c5f70f411aae39086bb0d551e761c38be5071d1d065b7808b0c120fca39dc5fb07e513d610881e8877b0ef42b8446396e2118c5f5846089bf137c27a879c89bf2dcc27a8f890d061f5439d449b8f6636640468d0109be2d9c1da87ad093509f627a827d1ec63b647748ed30e8109463d98d9b16ce2d946c3878d04a2368c6db482189ea1cea328c4f50ca119de13e867685d73d8c13e82ea893f13d424f44a389ea128a1cdc27d073519663d98658894b1d3c25242d18e9e0b4216ec74f05b9199e3a78666850b1ecc14248118f660942158c08d0f660ac2061c7b301850b36046874f0f660b34784424f811a1ecc3a7824e8c631ecc04686308c371ecc046861a850f02343d9874f050e3b8a405c08d0f66137a403c7b3011a126a16bc7b3011a0b5a15ec7b3011a0af2120c7b3011a0902272c7b3011a13946fa465d80161972342c4f50d090d6e27a835a8cab13d432a44ad89ea12b2327c4f50c9d19ee7b1867a8cf33d8c33c42ed84fa0bb2177c27d1e7a0bba402cf631ecd200e7b18f68900305bc2d147ff96d6112446f81e50e3e0a92016c1b9005a06fa258c4b116d50f565b781e50fee24041ea47fd876638323fdca9515362e023fcc8a5114207a207ac1e90db2246452c40f381ea2e4c079451b923e146a2d5c5af185a16aa3fbc9b3136a07923facb630182043a3f9c0af03cd1a8e5b2804105861a8a1afcb6f066e0d7a3f8cec907ba3b2a3f6c477006e03ba3f5c0370dcd10fe5b686c115a216ea21bc437087e2dfa3f4c35106ae078a230cb7108e611821b6cb750c460db216fc2df16e11e5e5b78ef107421e5a314c62902e20a3a3f3cb6b10862dac46d88b28fb31b642c947d587923e623e6c08d0f660b5c1da849b0a66366a3e5c0f1173a03d23e4c083053e09a23e3c041090a0f2a3b8c6090ee11f165b582b90ae21c841a6446396e211cc23147c389ea3e243cd86830caa193c3e0c2310f7f194c1ca87b08f7b192c15247bb8c962dd45a18b6a8f7324ec54647b796e20d5423b845c8f5f2a74548465b920e0f4a005c7b30cb61edc6cc87b50f5e002a3dbc28500151ed63c68d848f67352c07d8d4c8f633fe415547af84a2030a3d6c5331b0d00d65b280350abe1eae0a981b88e231e3c38881e68f532ca457d47a79a52047c693474d8e9a2dc23d2cb6d16ce2b2c36081a08f4716242aa4079812601e23a3c7490e8e2e02043c08703cd1d067738eff1e221d023d0c6210bcd1e7e40581e88f3b3e24341873b0f373e647cd835d1efe3e0a3b8c08b0ee1083e6d6820f1b5d1e662998d9b094d1e5e77c87959e1a3c82120cd0104810bc6042869e811b0bc4021808c8f273a9c75e47919b5a20846d7402b81e600ac077478f96de0214218835e8f1b36b41008dae8f173c642218f1a8f132d940f3869f00761c4a39ec73d16d91dee7b98f828eef2d8c0508108855f020c15785008eeb0aec17347739baa37723b8c15304c11d962fb85e68ec702ac19043c79e320f1c78d43af82a613f20bdc3af02f60f5228dc9010ba1146628d85188ebf37fc4508e008ebb1d7c17a475b96da0e0c24b83350d6a2d8a3a0c6750d1e19dc79b867905da1d023accd291a4e0496092812b03cd1d5e17a81e48b3f3c44792407980f2167a3a7ce6504f6399a3a6c47306e11d162c5815d0b1d1d0e54c8aa317011d0633e8f690e763ddc39fcf871f311cf64918ac30b511cee342864f0462194c15d839505cd146628c8b7e8e7337746f9473396e62a7436f460d8bf6153a21dc60d08751cc631481710a091cbe4d289a117011b7e5b986d90dbd1cae46283b08e5317543114317818a031c0f1427b84f60c5c5b7472580c2017407a47238aca01041c4471d85222ef4149471b818a031c352471983ca03f238bc22d04561a4a052c0a5013a150a38acabd152e2a42389cb650b362edc0e0471196de0c4c21683fa8e1f2d94056869f0b3504be5ba862302a904b6097812d16fd1c365ba862306dd1c2e5b2856502a61c2c0c981b88e172d942b2815306161c140dc4709853a059414b47058322078a37fc0a50142150a233c4970182119a37cc8d711ca0e4a37bc1770a1e058c36c41a18b7616940d081668deb2d9c1918811101a0e02355c6ab01f91bc601a83ca8ddb078c20d86ea82db05140b685a28d7b031435e4409818a1022375c1450312168a374cacb150d1b9e1c58bd7071d1b9614f809905211b8e5b98b1b121e1702370c1e9066624642d446df96e6161c2c9890b0dbb1db40f441ad8b26) (q (ReplayFast.packedGroup 6 0x278a4f3c635094927965b983150bea13fa4f1c3cf03ce022413449e196e629944444425884a2ea421349df866e0ff24eecdd50766377445a49db8bee099a4ecc15313af0b0c3e449d596e216e45f585b68e8312143a049d39a52349c3aa87531701274606085b8939f188c28249cd829604f215ec2bd139733ac0648cec9307377c6f989828983201476043978bea13041cb8bcd0ba50ebe5b9855f075d272606085b6928319245b8493f927e25040f249c782a6255a4e2c6230bf60cf45fc836e93871304324876493832fd421a49bf906a20dc0f249b981f6223a4dbcac5151926ae52c8c3514b526a607d815307a51d065b783150e812496235892489eb10f44f884f481ef011407b49a59d92114476549378516382470f44bf9d92242c76542b581f606e20b7c16f097d0a2e401828a8487200c32f8df9048638343338e230cd60ad41ce88050cde3b0433b8ed70cfa3ba449b8820894b200c252499f90060ad2332c8030cc9266e4018242849f200c127428790060a1a4cccb6f03ce0cdc18783f889eb13d40f345ad91be176a18fc31f0b59265e2428b6e87f72b0c54840cd96e211bc22f404d819a013401842f187f60fdc18782f0932717ac2f8894c932317c411940f7807603da027cacb150d012e025804f051901662138059083d1ec677c8f130cea19dc33e868504621ec41ca86530c9e3e647c3889911fa3c94347898f89d23c123b9ce0d09b213b43b9498d8c962d0c2e9498b8c1209824c4c5670aba114a4c3cb670d82237c0c149859d92269c765498387663822471c74511c6163a3bac5f304651a0e4018f7f0c56382470f828b1d4e3af47698ee71df23c3479088ed07363e1c341862f0c6a129431b86390c76195c7ba8f831f36193c1ad82310eea0e5428e84a313033e547cb83c91ede1a1a4bfc8c311962e020b3c97302cd25f602d824492f7020c07c4979853a099a4b5c07509fd25a6381854290670a8414d8b7e8f531e1417a40db90661ea206bc0db01ae0e3a2bac5750af22dcc54f8b6492cf028424b841e900738b41658e2a8187200c06189631b45030e0618dba92c736b46d78d9b178e36624b0cac316d9257e324874c92bb2dcc3b7890f07a5256e3a5875103d1256610f84cf1001255e04582c304c2097e5e4825e85ef078c18b82f692a72d94462882692a3157418583888967121402084b2929f1c7c39081e4929b07fc0fd8b7e92970d3457d494986b20dc24a1c1e7079e0224028c05b00be014405d493988de0c5411d49379dfa3e647888f871e4a23f444c49359b0e18945b28db71b721e346cc84a69267294c7bf4931965e15fa497cb670d8223a2496c8ed12573c8479184e91e0a18ea494cacb1525249e3c38ac514a9249623a8b7e91d32d9c474813692433e54256491d96de0fe45d083fa9237236c152466396ea17dc2a7465f8cc6197c6ff8e011bee37ac5e8491796e62c241e9491586960ae43258b748df32d9c56883388def03242d9467b96c61be437b467996e60e4c5c08b130b81139e5b184970156139a177c2ef0cf50b46177867885170a2c1684285850a36ea401c0c31b7919ee401867a8737200c7bc42e387363c7479a42dd85ba1d3c1718eb0903b0b74756480585ba3aaa1cdc39b10090bb679c82ec90370e845b783c7103a206c25a46e18dc22db247cc10711f1244e073840704f617423ecc7d916e51a765b786090d39146e49c851a907715742ba848c8e571cac5b5472990722dd441d87288d5b1ab45b54549906e1bbc2a4416d831205b2367c6cf16d524465ba8b0715e10c6618c8b728c1f10ec307435386a61334415490b933a11444d384f490ff14c443f45ab8b562dba25ec4bd065a123a312c6590c4915be2b7856916fd242641c8558920b16b40f1490396ea0f5c2a7490187ae16b247fcb0716e923f679b82ec91f71b041e148f996e61b643b685c091ef1da417a48f5898e13240f148bb91762dca088cb63021e2e6408846778cee19e2479c2d7100e0ed43c68d9880a3014402b8264848b020c12248f195861b52477cf2111db2014799839a91d7239c152405f80be0194132405b80b60184132479f901e1e7a473c841107e0792471c19903d1234e010801f0eb11f565b98f6d1ee63e24341868504621ec41ca86530faa193a468c8db16c50b1e5b582c70572309c2d943e59d920f9476543e19d960f8476446578cae0baa467c7910fe11f0e5b588d90ae11efe7ba8f890f861a0c7b686850d1208c47cd864f0f7d23361e48f831ede3dca325c64b16e123265b68923066122fe5b281c1172e06fa45ecac5151d09e6561827891771dbc54f83d282531464091812907d922e605981e6916f098402e8266916b37cc704426b8c12022c13542bd9a020af2459c03b03fa070a1e7c29d079d22c602082c301d922be2fd85e68de311cc06386f0915b2dd431082230bbd22ae5b98b090fb1229e36c8a5a914b13343644483828a070a1d5cf8f1f22120c1d548a3871a2f541c5440b8aba102a450c02f008a03b243fc52f03ce29bc43f4507815a141c0f3489f9e4a3e6444dcf371f0e0bb444cc8031eed225e5b28191111d042e5ea83f6821304245d5810a8293051c0a485c0912b2dbc1fd8b9f07e922264448b7291270284211489196e62c1c444488f96ca1594441440b8dce00f4205488d9072) (ReplayFast.packedGroup 6 0x436099810d026203d24e4c49713912c2e5478b0b150d2ace0fd8ab296ab0e6c7c3428380aa0a0a5a9c407150d2d4676489a11d952d3e5728634956320bc558498591ea123a401cec91d9626144014b4d923e10fa5a5c61506792d266c38b6516ce366c3c68afc90a7292c4294b47967a03044684b4592762db259ec0c905492ce61d98e08966f17642e3826088830324152409d892e027221ccf191e3610e42208b7e94272d940208a12835f2dd430f8154834706bc0d14127824e04a259ac8fd09ea3c920dec3b505d606f46d64b3385a608da598cb7108ee1c6c22e4b2f9c46267a595cf8f14d23e4223ac64108ea0b12592c6a51159276e0a989da9643010454048b9892e16e202cc059009222e258fcdb714892c662ba8a8e962f1fa43644b158bda179a2f0c5fb0bc112862508dae960b0d645824b139da6292a588c21112b52c3e5318a6116c6237c360850f02ee09c613886d896170d642ba8b0595022dc2580c3d910652bf625383b48a5b022c2964af9844e08a40f14af785a6001a445c0c500f10d661ac8b70813b027420f477f97920a3a282c16b0a0914be2978f908b431dfc533876d11161682117c22f049210d257acf050fe22214567ced70cde290c33b8efd0cfa3c44567426384c62ed41324af38aea114a578c3b51bbd2bbe46f88fa95cb0ed431744f59e323c6c3c584f495c3128c56fc51d07291d96311876495bb18dc25f863895b73aa475e44f593ee13d256ccb67080e1e0c1e14ad78c5e279a56aced314963be2569cdad1b5e21241068818959f227c4104ac79e1a23ba145ce1f051501ee04f85f9015601ec0f34775982a2cbc56342c5858a1dd2564c391172e0e3a3b2c8f50ec92b1e54d87fb07262c8452d49cf96e617dc0a9857311ea13da39fc223139d14c633e88990e7e2082297c52f0a62079a55fc24b083d11b6561846c957b11b45b94ab996ea23d4331445d88ba2dc20bdc90f160e05ea55bcf8f14d23e4255acb7101821eda495cb430da91ade35b85da8f673bec786892b0f663c82559c2c10b352ac63c288f6812f025c0884aad929e079435d80fc90d32d0c43447618ec21de417a46a784561a9a555c2e50d5d036e58680da955305cc1474489859212243ba486f96e617dc437470383ca152638185489523237c2588c2505711e965b18b6716da1e943608a0712d111ee4a78176846711ec1194a8b96862c9c4464a858c6e18e24cec99d11e52a0623b838894ff24345164a7b8e5e16a2484cb75161a2422515c40714550e5e1cb8b7494ef2dac5a188390b651c1e5b18a070e0e152a53ac70900dd15ae58e856a8df32d9c36086f894e73b243978eca88cf11dc2334869927621a2538c78105e913ee27d8b728a4f14a45b381e90d66149a537c919133a169a536cb1f170128c660a8a3094d72dcc0f486d9031e114a3d6cd990f5a2d9a483c78111ed1eb640587ac8d23241c3484a65895a1f023d2c7a516d9295e5068a03072529565b58b43096129363c581e7087b3c6421e8f1a94172a7449d8a928f5b0ed43d682ea8aff282c2bf4a31821a04c41d449219f323e0c49087c0910b3c6478d878b110a0f1a40fcb73121a1c122e8c907123e17420d1c1a311e5206640c881f03d125660a28958934f269c3ad43a98db229741d489190efe07a23d2c4070f49168e0a285a282b7056c0af85da8c1b18345ba49fd8f0a17f23d2cb6d16ce1b0450381770f49272e51881e8849f093c31c498194d629b45c048f396da0bf460285a8900726740f447bf8cae02343d9c3a11ddd194e7bf8f83130117be32983948bd317a42f78b7e8f630b2c2d9474f8bfe2d8a1ddc3bb0f611a0e1dd8edf0d050bae4fe89cb11e50ba61dd87be811b3b7c4e589fd10060bac3a7808d0f660ba479842439dbe0eec12147d587761f5226fc3bb09bd09f676f83bb04f9126e4e589fd09351f364fe89cb0f9920861dd88208c733b7c31c466d9dbe19b21cecedf07390ac64e582b0859b3b7c4e589fd10060b32127c9cb13fa093a318c9cb13fa18c230dc9cb13fa186a405c9cb1015201e4e589fd100d0b5e4e582d68483272c12043b593fa0ed2272c9fd1396139232ec9fd0cb9002e4fe800b1ba2379a118c3bb04610e561dd839494973b7c7734a4993fa373a522c9fd1b99290e76f8ee8924b2dc44928b7f091611921ccca9d168624ec1cc4a359686212c4268407152528c65b689190dc2301417e4a2b96da281c35d85ba94532cc44918a5c8ba72dd42e98bcd0a9d289e1b88baf08c9013601c804c82c305842d14a2588ee1c8a143c9fd1dbe272c75982868f830eec32a87c0944726fc3954a2181f61702441c575153e220c5b24a1f960e022c5b749178ed2245a0d0c6c102ee068250dc9fd1396202c1da87b5100d28665b386c11596176a319c6330515285e5b28041028d28565ba8b091211051e5b28147142715cc0dc498b8296262a508ca9d151101ce0398296941f15cc1c34a0982a6262a26ccdf909b128165ba8b430b052806064847916d9249e30f8b33124d27fe32585b28d4f051c35349fd9b8608946e247fd9bd637dc3fe49f996ea188c27f49f5807e0e2a4e0c38308b513fe5ba89c10ba913ee27f8bbb09f500ce01981e693e712840db49ed91be1f124f5c623138527a644c8f868e0b2dcc53285868327064c38249e3882a)))) (q (q (ReplayFast.packedGroup 6 0x8e60b882388593082402842338ab6190c164823290e3054c4384c3382960f124b5c96b09ed27863a28372921b2dcc48689e087830d342ac40a5814a0f02618c2c3175130be5b98a9f184d18fe1eb812e891318fc2444c2d8446185c15082929083236c42082a498570c5c1b84c29918a1dbc2c74c2796e61dac53384528f3f1e7c4044c19859630623a9cd290ea6349a557c0fb0db5257658d895c86e72dcc36c8593103e0dca471c8e30b2525765b98aaf12b91b5620386d498472dd441c8b0d0ab13086287817704e101461e7805103cd1a9e48f86a6946b2b0c51a49cd9efe0eea2a0c21f139914fe2a08c0d0a7d02ee04180ba983f078c20d89cc86872dcc55787670685307610381e698372dcc54f83d29833097c42f4c17862e16e215fcb7f10660afc132470395322a4a17fc35d1f29065e17f8702832b065c0ca43bd918a217a15bc8c507790ace15b82b303cd30560b2829882db089c0b64c138f32303e3da8b1e80ef08a403b4c0b96e61dac533859680a3020c0284c0196e2192404d84d718012d7677d8f6d0f663c344768f2711fa0b445ae4c098446188c19e427194c2298c1384c07857e03e245ac8c5137e16ca2b0cddd116a0a2a244c56109111e663128b1f0f322912104c29d04111d763bc875c96ef3c143d9868f11da0bb45bb4195832a078a104c1510789080e101820903cd300618b832a97ff20e44628bf497fb24ec54e8a9297f7192c5a18b7497ef28dc479402796c603045b182d90142125c0134bf58b6630342b84bf39c12267a5f8c14d03cd297e3c287a9143a297a5d8c57515192c5e58b81e2847b096c11e833c969717b45a54a5994ba305452c4aab900a2ec2141caab05050ab6156818697df2a7449d8a8c97db010423b80f097d3017c0f34be796ea210c5948a0497cb2bac28f47898036006400e87888f7f3b5c33642cd859a1efa5f1cb750976187c19e4be189723a7a5efc1f9117d2f765b282c3111d2f6e3c9827c97b311dc49e4bd586aa119a3a7c0c90e9d2f4e07f83c6957b13fc55e47ab892e118a302c2c30f550aae24b80c113a908ce3028232837b2d8c68881bc846308c41554bd184160c5a5e7c7010a852f3611188ae887f2db44918a07087d2f2e125892312cd224e24b889291d304ec47446e196da0ccc37086b506692f1e79082ec954f2a9c530858696f32d9c46f8b789323207476042cf859e264209bc13716cd25660c88958978717ec1a748938c46224a518c1e50ed20f4a282c6230456141209bc1e50d7e236409b4a2580e2079a173c35514490aee15d82e6821b28c40864bbf8c3e05525ddc15b03d1205e694895b1a4d205640a8817170115165b18b6702b615125dcc60d17ee0d82288c5110a1617525dbcbf70a9d1bb61a883570dd92ed63f48370976709042534bb19d822ebe76b8a48975711bc49e4ba9808211dc0774ba78bf6022c1324ba586b21172096cd29025a349a496c61f0ba918f631e892c967337546ee862b16712e8e5b282c304b6223a5d0cf131e49044624b80a10221085e6d682171b5d22b625d85f711592e7e5b180c913d52c062fd88ac94872c4c1dd476190660f7c58046ed8d4a1bb2235c46b0b7202f456444a1894236b2178cb6f090a0bc2332c8350ec10b7633282dc9337266c16e46678cca199a16ac99b0ccd08c611882d4857708c415d466d948619b25adca431dfd29265218efc850b0a1452440c3818629224cfce25133d29166dc8a448a5b11cc296476584461d924a5cb431295068e0d18b6c95b32b0c56c4b5996b22daa582cb5b16d522e645c8b7095232e2c5b5427784ee2dc24e4c9c916e126764ce8b6c944f24ec58245e18bc22dd24f5ca9116d521a6561886882f705ec5b74691935a1a424e2c9c516e9257e11189ea9227257c5b845ad8b5a2d9a47cc11311f11a9e07289128aef132435344758aee11d2483c82f120d24f65138b70860b0c1418f46ab927a1aaa5cec83f0f0a17f2140c05505011ece3d9879696bb22643ea416f82de2d7440046359d52129631a84a4973717ec4ab40059a52349c0028758973303ec5c348d18182234429d498193023e424d5c9ab0302114a5cbc2cb0b6501361ab804c972b08ac11687e897272d940c486989723062c0c481e2971f188c149404d83160132297c52f1f1d015e146805705292e364e48b709717236441682a489db13b44c14b0196020f3a3d2cb6716c6237c3d24b8981f609825c3cb73153a243c1e94a2b8bee23d42a7494396da248c5154415882a17ec4a14b858c4629d25c1c66f1e2219dc79288fd0a633dfc5b98f6d079214c25bec8f50ba52dee1da862a95a718bc56983b48c6b18c41d9863496f31ae41e14b7791323dcc7c38f831f323e541cac64f07291e563ca82ec8b3306fc5c9859884a309445224935926a29125b4c3bd181a27fa525ced514952d86190811089db13b4704405980b2109a5afcb7108de16e2588cb631a261e9c17545458d6615120dec3b5037a36ba28ecd291a4e2c443ac439586b6128c118851d05aa0e541554b5d81f6164a5adc82d16b3253c48d4b579a52349c3a98755070124265ba8b431211221e5a1888689db13b46f541bd9b0e06f45b24b4f969e1292002c00512b5068e48c81a314b9267648c899c8d4f062435346dd8dba114a4e8c49713a1042605082d90211) (q (ReplayFast.packedGroup 6 0x2b1454348fb91f62d9a18fc43b0bee1562039c16500e50c1e24280410d350586183831e8287050c0b04bbb930e2eea62bcb6f010a315a0b1c1770a1e058c0f442f185e2166a63ec27b062a2dcc63dc6d90b8131e615e8b4897ff2ffc5b5498396ca15940fc81ba916b2ab45b589dd130622d45a44c779b360a145568de30ffa1f9a043cf87010d28c65b280391462141c2cd4a778706275245bc14b002e2be42fb88b68e831d045b748eb91b223aa34cc69916c926c65b589b116860dec5b649b196e229dc3268b6b107223144d888ad16c611dc56b4a7796e211dc5b8835506e22dac46280c914ed31d60638317083605ac14b480f915a2d8a359cb670d66203c19145b18de616c2639cb6b11b60a3a15bc22307890a3e41682b680a7014c030828e98e32b145474c6f9586101c5464c6d909e148c373426d844a20e41364b5f96e2125c5af4bdd96ca06345ee435f96de11cc1af455b96ea26cc2ad4c6b96122fd2634c57d0b1a2dfa4cac99506691aa635483f698cf07e40a781c298cb192457e41ad96e61dbc54f81ac98c715d45494c4f98be1fc2410cef91e2619d433b867d189e20823b5c76b03d13116029871c987f03043e5477f95862a1a146c77f05192ede5618a868a1b14340f64771844a20e43b84691928a1a425a2cb75176e10d2508cb4514211e165618b6c8e7f05cc3c287830e7e2d9a5c2c22317090ce65b386c115a20ce2566c2cb0695002656680088eaf039c07180fb0ead094e3238252978b0d5449c4009941a00225c4c24b12461092129c49504a51dc616187708f9b2d940a781f90b31108615e842085d71f341758b6494632d9401c807093c304c408987a7102e2d8a35cc1e50d721c62142c2851b5a030c4088d871b0a2f146d7427f808609fa376c9e116c90fae1f58b88844305c4376407b844201ea4efc0df13bd208e5188b72900f088c41147d989961f621dac807076928ae4038c4492e328ac5ba416792e2059a5dfcbbf16e911ae2358b7091a30324468494381ba250a612c84b05e929c65388b6698132ffc5b5484190822daa5d8cc0916e92d2e5a58b74890f15945d842cf890e0b3a5dccbb916e90d861b08b74954f2a9c5b9492d925a2dd25d5cbab16e129be5378b6c97172e2c5b54b0196022dd258cc56516312a2e4d78a8a97eb2dd42c18c3f0ab115066128b6a898b13142a0453f8a7e2d8a4d8cbfb0ded22b65fa8b6a8a3726cc28d4799915a2dd2220cbfb088115264d885488923124455640898f3224d2032c08900c931865b8864906aa2eaa62fc023003e083a34cc0410d31247602086a08d7b2d945c986bd03c510b65b7830f085a24725fec2cb005518665618a0a84af2b0c5fe41bf8c4e18644a6402d89fa00b40df40258146009412b46a18d422d921f6c3ed16dd1eb63168afa88431eb42104c5d86120c5a1e0c3c116e90dce54f8372971309ec1f48b8907a50ede5b78315076d316e181831e979b237c59e49ed93da2daa202cb730c122dcc186840494cb3e547e68a64810f2dcc7b68086941309ec1f94187853a07e40c3491b82a6182412f8a088fb331243108bcc8ed71dac3ec40879ee6246a016c02d010d24865b783150d39246e7bf83c912410fb618483f282532dac5a188430192246a093c129024e04841f6494396da2b0c4a14c598aca228a599c223166520ce111883304cd00a60fa802903d9309615c8c25054918165b282c302a618145e081b683df2f040f74c5788620fda62aca9f00822d9242ecb6f062a022c42e4301865a0c02629c3170fda078a556caad1269240648081e293332dbc242803d133131465fd8b6a989f3e647c3889911fa0e847924c4d96de0c241fc4c4b887617ec2c1441f8c46107a57ec43b1612174a248cb1f0a6624d2210cd9916ce2d946c2853315f90e9656283a4823b092c4918420821f2d8c08e8491021d31263248b70864b212c1924c4796d620e4346449f8d0e127a622c3b505150bfe56f83950d120bfc2514c158cfa2dda609cf2311d921ee41c887a8ec30a7460a46a980560cda036c04900d9098e14e829f0ec20f6c1f181e680bb022402e826285e31aa41784a7183f205940fa489194d222424efc7830ead194e16183cf00a205341e2440596e6054c20243959efe3dd47c186531f360e52417c30f13bd11fe042847f024603b2031c06300a6108a1facac5150d042e4178a7080cb2dbc08583f480bb2dbc032810b00b92ab632c8b671b36368c60947739bba1ff46fc877280bb019402e83f49027204c1038b6689db0c541fe44e5880e2ab2267cb650082213c38740938126078a1dac2bd0cb2368c58f8ddf09ca13b41da44cd899e133418b4ab395662d92621cb71018211dc56b47c18c9e1f02620c64d0c92112a61cca3b1efd09c65b186d904e21ad4287409d8496027260fc4090a55025e5b18117012d26064c08f8e8b3316645b24c1d80fa21c2424c71f054914ae2958c1e8f8319543e085ef17f60aea107cdad1b5e21245b2853316ce083c60e40338e2601c40194c3796e20c5c2398370912b0cdc44a4c2b98562dc2302c60516c900d65b282c300692ce65b68923140e16ea56bcb71092e2752259c08b058612ca30dcdd51bd60ecc56b43b5857a19646d18b1f094e0ed459c8dd50c360ecc3194c3581920d2a4aec95d16e5156e5ba8b070ab1) (ReplayFast.packedGroup 6 0x109c53e8a7b16d901ce0588b71172e11dc0208b6d1586173c58c86b10d420a945f6884f11b60d3c22e838b015a1764022807303cd1a2e2588b668b9f2d9c23cc8df0671119e5768b7115d61bdc3118c3d044621845c389c317ca25821d3cb1314961fc462f84a486eb2b0c3d74343849a2bb45758b71187a0d0c3fb8b6d06ea0e9c5b5437596e22d8c1ba8c4901821eda1d3c6ab074e22b21bac9b516d62db4650834396da2bac5b883750686257c3054375849a2bac5b88c3d074e09345768aeb06ea188c2ec8c49091a1a2c3f087e502ae0bd4456817310ea21621d3c7df0fca12344af8c9305cd0dd6456874f0b6509365b8824d16ca2bac4da8aed16d62db4624837b16e6182c41d848d0c8219142e385cf0bae17640588c830efe1ef44ff820b06b2055c3ee842905ea1ea4204817300ae0a5c20c826306161fac0f1434f86b20d543bf424d96ca2dac3f1820b16da2bb45758b71187a2c541ac893b1876280415285b302ae0b2c214846708f230ac5b180c5018e2f34094822316ce1c24311876516e60e9c1ba876702e60f5c60d86e5052e316c1a7827b03ce09343ce4b1596ca2db45758b71162a0314063876511e22dca58ac7b70efd1f8e5b68b6515da2bac5b889b513661f8c5b180c10bfd1f8e5b58407115a13943f18ac31525185630a8b1499bf3acc75e88528eab34a43aa8d26941f11cc1a8804105ed11462288a0e90fb251443e4cdd8f060e9a66dc22304112b6662484d519692a6604585fb10e7089c439486f899221ba284c5d706e10cae5b8835506550b2600a800d15f23072078ca990a1102c656c80b116c630340648b6d19b62d0c5618cdd10962a1c28f848d06b2280421485750bb2175c2e38b6905960b241bd8c5516ca02b41c5884f01e21a84022814d03cd337666d80b116c61c7c5a18b6d1905336e0648c490f6d244e62487b68e2f2dc44898717148d2b660588b630e3e30340648b6716da1b043cd8b4316ce2b6463f479b98921eda058c0b116d90f1604783c485ff2dcc7b78f730f36193c1ad82ff046102c65b880b11586032423b8cdb06b222e266dcb43150d33661ac8b5e99af2dc424b84608163312406487b6805b02c4016413796ce2b4409b4365989210ec58383650bcd13de23989c8893f127c56f40b1816213da5ffc359085222e24bcca390b250b265b98cd716ca2ffc4bc897d18da106401e83110591335e020868b19ab31b40a786a0923b0b2c07d87dd1239334e0ab82a4925f24bc5b34cd196863022667c27b121e0b9a666c0c90695225644a8b6e8f2f3c143cb4a2596ca0c3c2b28a248b17010c020858a8cb72dcc58d865a99970ecc4f341998f1a2d9a0c7c18f0332114a654c017001e004c5ba83d71951332662484cb0bcd292e5258eb30c6d331e2c38b9697c7331c5b7492196de1214490499796de331c57c437f932e0fb21bec37d06fe1a82436c22502ae21b40374aa796ea17dc5f14a5180fa30c24e7cb73002a0c2c4e74a4786ce1a4c18b807f0bf11f5653085c48b53291c52885a889bf3db47b987d517f6137a54bcb73160e2a9a2aac3550c9215522d1c4d70b4527be5b5884b14a9247648e8b648dc72dcc3b486e28bab18b459385d493032aec54b8a92917f04ec19143ab96c6125c5a38096848f3c644f78f1a83df091c45f41ed83de07b210ac223079226045b9821513b60a6c1d54bb18622079a08ac5f71761021e7bf867d010d011e0238114998f12145604119823200ec07c497b844a27640f34117822e25ea662c0410aca11dc1aa80ac905f00744174cc396ce36642998cb689e31dcc5974385870a0dfc27b44eb89d613c45404aef95de2d9a032c33700ca079a210c4210c5d22264448b648bbb2dd426885dc922f245c5b9449b9a262d8c3d3849a82db134c0b64cbf88e630aa334c6691d663b02418c83116c525064a08cbe94f70e0c53d4cc18bd617c45bf492f95a224ba65fc383084d32f615e84a6997719043228b7e917f2d9423a88be959f20143358ec1073a2b3a65cc20110112f665ec8b70884f2dc4349845a814f029c0578426969b2d345b64cb79b462c7a5e7cb63129e2f3c0f24cb596e21fa4659c477185518ce3198b7289b73e3c1e484db16e532c6324831a8f3b228401e879c98db03c40568c6c96a72dac5c5890715961c7c5a942fb96ca133c0c4818b05f520f6451883d007e1052657cb430a4132b659389af15f5196e32d8b7285570aac5b8464d8c9a0a92019c0f1109e00ca655c95903c50ec65b588df076132a65ba86490d8a0c6a653cb6b11b614ea652cdf71c19328e56588fa99432d0c6414c9f87ae2f0a64ecc2f03d1210e42185828a1b10ec50f83f28a17142c2864c9b8db2296264cca1d05e9325e54f8a8e984330845b14375953e0dd2457c61f115d32565ba861f0ba9297e5948a5e992709ec1e94c918c5a188c2c14c8f852e0a7a646c31b16e9265635a8994911300fc0fe859a8b0f288444485870aea1a82645c1810b8132265a18b74990f2d9c3be8b78990b2dd431085d48dd705ac375426984ca09a421d8b9898d70b941404c118aea2a7c36b4b2d8aea31541c44ac196de022c2fd83ec8c67161c60885968c6318c41d986328aff2cb44728ac10afd0cee6358b74853b0a7419d48bf929a22fa641c4070efd25e60a8897899032d940a98a1298ff))) (q (q (ReplayFast.packedGroup 6 0x32456641bd81be250a065c477139102265b88b6d018a031c0278bfb00f62dd404f8e9f044627e418d8b7307ae11b2039c1771775013e68082bd0cb2030c70a804f00e60af403d8b75013e3a7c0448aad126a237c462868d057220dc41a80c901962dc432487b681972a9449f8a888113385415e8659018609344168089118a22b2044c2bd0cb2030c70a824d037a027c74f81090d462dcc04488db17ba09642a080c918622dc2044cb8b120e2a7438f829280e72d946c288c50112093441688ac809f385415e865901862d8c689804f0f4e1244039824d133620b459780cb05160bac42a8d86852724fc54441bd9a020af432c80c316ce36646d1849100e63854126899b105a2cbc42a80cb1b0e126c25381bd16ce20b422488d917161c7c39b873508d10936039824c8517366c5b38b631a261e9c50d41ef84a2366c14280cb057a2d2203dc07b021201ec6cd8285057a2ab403981ef16d601ec6cd8d0116ce0a2c3d38a1b19a2344a145cb6b19a22d8a0f7c0cb05ba3854597410b96862852084cd9b050a09440398e1513362cbc63c80ca8207125c084407b96d6385441c8103118a0af432c80c319a20d0446c807b13362cbc0f784911a02013a081c103057a24d2081c10b1b0e20440618e1500e6266c59781ef0196040c5b58b4301922e2a081c28b16ca0b0c1498b7108ee2fb408189d485272d941618d01057a361c0de84a71b322f7412c8ba916e10a2e6c38b631a261e9c68082ea8217361c40880c316ca2dac41c8e15013e3a7c5a182bd126a01cc4cd8b2f03de032c46c8a911a0215c4064886510c621843e38b1116d62d0c548883908921c7c085893f07aa25b454442158cbe0852126c99b03de2cba11bcb2f13350856278899a83df378c3fe409f813e385416a409f813e361c40880c300e60af449a409f813e030c15e8658835337ac1d98660813f002c04f8de10cbe385416a419b99462d9a094c2410cb1032e6f18ddf09b1029e5a1837a813f2db470a82d500e601ec15e8b6b1baa20b44628aad11b221543958b7117f6032423b809f16ea088c56587b7014e2e9423e40a793f22dca04fcb6b11b20d0204ecdeb0766329203dcdeb00160ecc33040738016378c32f40598ae6319a027cb631a261e9c158404d8c5a281201cc03916c601346248bd516e101365b58b6d135e2dc401c8b63092e2b9c57589b50c46013c3118aeb16da26d4246803916c60d0c1268ae715da2dc44d780b1176e2b0c6508359128e082c02685b300b202c42d982cb16e201341058575092e01cc0608b7080e70b7c2dc85d90bae171c39887a901f61a841be8385162e027452f405980b2032c39f89cf1932296a02cc2cb0aea2dc424b82df0b72175c2e3873f0eae296c17a86a1143a0e12027cb67009e0aa41ac820b00b2259c19680cb08ee16e202cc3a501422afa025c2cb115900fe1ab8a0e80732dac1a1824d15da2bac4da89b3007200fc5b88b6d190618645b9895e807f2db42038c831586318c5ac8b710162188c11182a502ae237c5b3818d0dae331453a403996da00e401f8aeb176e31243db4039935e00fc1a18aed16d609345758b7106b200e403989af007e2bb45b5824d01622bac1a18f2f16e230f402c8c490c8a19045b487bd1c2a29540cd815711b623946c38811018637546f082510ee6002c32f8b2f05ba37ac4ee828b103a19a45b382231f420d6431180b10f623c145b68eb307220af42468e9f169215d40ea8ea70c36085424e8ebd10a618dc3368b5b1e2219d434788fd05de012c02086a080b30d645b8847708b900e609483590446188c05887b104162dc42eb8c490c8a1ef452a815711b62d9c3848b6d072212342ba86d700de008462d80390916113451881e3013e17e461681ef052500e603d80a703c600e40dd8059071904a623b845c80b302a402c404b9e0a1a3c47e870901be06a40a987571eda05cc3bc8899052a1fc433f82630c722ddc1c68f7f04f629042c3403f95d62bb45b58073049a0d0c5b889af007e0e445b6403f8162385452a812916da02c434586b104461ec406f8b7115860d3c58c84a904a237ac4ee828b1d3e361c40880c31baa37843fe8b2f100a3a9c24e800b0cbe0b54334866d1bba1c245b884750c46082c7978f0502e61de439f804b052a08dc44287f11a220a8433782411692186c255885316b63c4479288fd05de2eb401f846508ce122c24a8fa1129a063463481f489531d5c02086a087232b0c12b851f12be2dca01fc4750c46191422b826307160e4401f80a700dd119e6f58b7108ea3a7c1d986231baa3cbc23284951d66098c41e838b1dde00fc01c868300de078c3528c5a83a31a94364407396d626cc0588343049a2bb457589af187a01cc2338aeb16da24ec4898bb680e701cc34581d10af215cc58c8b730ed212a4519845283a33c143c68b71168e37ac74f820b01be02c46c388110186002c7978d010dee030418b8b97167a03145d68041057a231c4608e1514aa34441a886a111ca24d445a8c771b362c841c580ad01f6378c4cf828b04f60c2418582f50cbe0b744028ea71dde2dcc7b689170b820c64334849d073a29241e481d11482298c5198a3d0a3a3c4425a8f7f094a19d479284ab10a619dc47e8ef90cfa22647868f871e423e644768f731f063e54256835b04622b7c2518fa11892) (ReplayFast.packedGroup 6 0x10424282e706aa1ebc62c827b0612300447185d515fa04f40c280fb027e0f4c1ee8a7d0e7904ee5b8848500aa05ec0bf8c8504da02c45a189eb03b21ac43c2813b03da09dc475891717a101fe5b78b71090a2d1428885dd192a17c42f584d30a062cc438d8cb506b200fc2db823f00fe121c160848b092a100c5bf899307f20dac2ce41c98392323c283428391f226740f4820d0d3e06ea042c135050609fa030c59b03fe1a7c042847f013203b4369806105310cce0bf8c8483b32584543417f96e2134426988e282f7162426587e081d303a42368b6c81d720b446840e980aa03a45b686b502062dc2074c9c500aa2dc45b681030d7627745b8810316da26b40748b7101d6135426b8a4707a903ae5b6834f12d503a607489f912d503a65b88b1b12ba05ec26a84d707ae0c5c2fc8b870aa214f407d845d01d603a4350417b921e2c6c1a78729007202c42e88a9703b20ccc379860302f616ac0f289fb02fe14943b486de93bb2d944af895c8dbf2304433433391f22db419986df158629f44e549d5997a2bc24e2c9c516e1273e5618a28938b2dbc4e28bc316dd271626a84d7148e30da0cbc691032d1f860c687e0935b0da4365499f8e8e152a471c6eb185506b65b98b65153e1dbc0d688e28ef3134c3758b308a172d946c287910ef107c628581f11326179a081c10316c50a9e5ba8b43176d001e153800687b32d8c24b83d89337368c2c1433b96860cea3bbc83916e90f665b182d90eed09e66f583d8830b248c5618a5d030a09e24b6c4910f6a2bc20efc12909fa0e9c3c68d850922077a11bc4fd046e2cbc567482996862eda1b9c37316e51fbe3f7858e874f2bc40ef421184220e9a0ebc1d714d908466f98336840f0844103882892d72d0c30c4967962615fa4b1c633087628224a1cb750bea2df249fcbc50f0a24e249ac3550f09227e4b9889e922f0d44366491396da029c1ac8b950d151d5e75387568e6f2b0c39b41978d76065a43ec9ad10f90f6657883d8920f2bc45bd48eb96120d22472c691032d22de06d8534904306343bf46d595861b52395c72b16e9036e5a1803901b50e9e7788ea71d7a1d5c4108853074e1e4425247578a1a1d5a45ace15066d22ce5ba87f718450f6e33e83da90432dbc7788820913f3b2c7598aaa912b31ac357451584462712289cb6f062a17d41f941ed8a2614540f6478586b21e14543487b964a2dd2037c62d07a201ba08ac11516e921d629e8575091900d65b281e3032600d2432c49b13ce3a7c5428c4f050d13b630484ec8e77237c418468d91be1a346c382bc8b2b112c01c8afa8ac337ac1d98b4e872f19241cb44e9876615821edc89f0f810f666f98337876624da187c4e91e0a3c3205ac08b0e7502a65b2855f0f99011e19b8321008d0076011801d17de2a342ba8c55061e1214559838707b20f6c05a80a90a2e1654660889480a3008400f801905962314028486380c23112278cea709e121662fa85d290ab2dd457c8bb881cf0b0c0a9855f031a22ca071c0e301cd20f60f287a8903b2d8c24b8b608c5f18bc5b744ab9d5212aa402cae315d222b23cdcb7106aa11dc40245d18f362db45b88c491786257c5b78b73007225142e848078706169a3cdc4d70f362dc400083168c27184c2f68cc8900b2dc43248c2a90072dc418b87b680e72d8c360807310611f8e5b8835517b11b5e5b2818d0aca1b5a3f0c5650aa91ec64018b6c8f5f0d54183474f8e9e15e23d3cb710e3614223cec2bd1986361a318c4770c611de65d98ae48ebf0b0c020857318d908566cc82148eaf168c3a7ceb31d791cfe000834c8a4f2d9c46f85268e6331b420c803d1761102e131840a879711cc1e5462981421cc45e486288e6f101c543472b968614d215ec2bd163e29144b18cbc84ab095412e80ee83db07b45b346eb88121fa235cc74b0a951a765b285730375090e7828023087a2cac4d282430ebe2bd2345c4ff08fa2dca341c4090fd119b621d8b09086919a620487e88cb318b43108a5c8c732fec3248c968c6f07a436c8a7e8c6300f4373462f88e61a722c1cb1f0f6a0902197c32f0702160a315cae50f6a126a312cc1716e1187e5b78b1b0b5d186e5ba861f0bc114ce6148b6489fb129c3fe44f9950a2d720f0c4fd17ae13e205bc9e512d602da0efcdeb076637cc5f941db86b210a449e41d9967e077c0ed81d903c20e0443d424184822c7c5228963176508560948da3148a330c6c38bb2833312445788d870a6606646c240898cba0852027c61b16ca2dc4044807b009e2fec618825d06d9186e027808916da027c74f8bfb15862a9449d87b7151908de24e84a70cbe1ff411b42b182520ac22d1ced9149115fe76c8b5a8af33b643364571903a19a2286c81d1d851406402866889e320147614285850a3782254c2851bc5002e142800a8187030c6f044a78186378a24ec0c300150bae175862a89370bac317449185d6377a15ec2bd0c49119e15e865884830904312406580ca2dba134c50104d10ed61da863083a300540e8444d89ae2b621eaccbf16e10a3e1478b6a874b037c3ab439191d62daa1c6ca2316d50e164a786b881cf039c4ef404d8c4601321bec1910b450d3e6588b7486872a74596431b960e143216ac4bb100d042e0858b74857333445b54295843e1baa149cb410afd0a2e00788b6849b)) (q (ReplayFast.packedGroup 6 0x9e41ce8ea70eae19bc75e8f111e4a23f4177808500822dbc5b68573062a1e3c0338a270b5102167b6889909be23b43cb8a4b010a03241e5419790721fdc47b410b803a042a0bccbaf17c21d5a0b7c20d18f905262b283550f6e13343d1413596ea20e419d40eb9eda3c141d08b8281d3303c15e401d803a088a06dca6b0b4101fe0c6804116da2b0c5a1807f14fa012c4dc83d280cf01043e6831508a101865a1848c803b03a45b88477003a2c6c74f81f304223444030806716d901865b288c50ede2a7c41387450fde04d413f80610d5e0e8c0a48b65118a1dbc54f858b16e211dc06d80eb04aa0db20a4c2b90292065c10588350cca1a0c31b86f3063a188c23284170e3905267e78d011b0a366c65e8b65118a1dbc54f858f0b161d1415e83c916e211dc7978b1b009e08fc3118c8d13f23dfc21a8f6d035a30bc229865b1d661bcc4f08a61137e219c0ef85fb0812095444e850109823bbc0638207073a0f5c7d08af480cf05bc7e780e9003a07cc03381491efe013c74f8d0108ce084468886c11b36368c2c184fd16e238545978501094e2b0c60286bb0d6a1e3423b8f2f1636127431189f9086a3db475984c1039223143b78a9f185e0dcc48688bb0cb6205c10686f304f6333c4df880b10ce0c742fd8fa112261a2c57882c304ba05f40bc871d1dde11945648a011142152c20b839d0486055c53a41c981d23a7c233801d03e6084468886c11b36368c2c1806709fa2dc470a8b2f1d6613040b789f91eda32347e781491efe013c2808ac30d7601043c683c908ee3cbc6c38cbd04f23a9c3a78ebd0392082c0078017195223947d08f0504fa3b2c4b984870d7907267b6862316e23dfc56186b5079211dc7978b1b0d06238c23284d501363e841a1881f151a25cc765827d1e0a065c1498417151e1da433289ab0e3a2cec31b832914c2298c3fc86fd0e8e16c20b7c0e9003a07cc03381491efe013c74f8467042234443608d9b1b46160c27e8e15165e14046f58ac30d6a1e341e48f2f107200e454580b11686002444682b91e0a1ab458e8d87197a09e47598ea713221d3c75e81c9002615dc7b68085149615fc78886750cee05bc2268fa1182a2a147658b5112e607c20b7cb71168605bc1aa878483932dc45a18ac308ee1a0c471801502de113404d8343151d05be074801d15162dc47598e9f0f1a07cc1088d1108ce1b046cd8da30b06019c70a82b91b0e32f413c8ea71d7a013c27e8b2f0a0226443a78b430072223458e8f0510722c6c3d68009016205247bf8deb15861ad402083c908ee3cbc2f384eb1eda021403f8a4b12e615fc7658f11150a19d433b8c151f4215940c687e1037607340fc81c88293301402a823f16e2010423b8b1b107200e40588b43001222343568a3b163a1de43d081d1031220040b781490aea2a6c13d8a27070e1cbc2d441d196e22d0c0588839008211dc34188e30d9613ac0e8827b198d019e56181f3003a08445b8847701b6019c06d823e80cf188c6468277001e005c0c48ca900ce076c48988c501d611720edcab11586010423b8281180a2b0c46d826d105a1ad438f8701194e152c16588c70d420704243820112e625dc0ed8c9b14b2298c3a34281880e121c35e4277980a2b0c46d826d0d6a1aec5588b7108ee1a0c471845d0002135404d80c901d607941a188c1118e1c04546854b12ee326c52c8749072509b65a08930847f2dc43bc892c84232dc423b8b8c83e72dc423b8b8d16c507c63fd8a8c83db25cc4ba8a8683b72aec54a87d4830b3db47bf827d0cee3b24765853107ce2cd205ec3090685021670a8d01094a34a44f087530eaa1cb43fd853b10c222aa030cb65118a1dbc54f87ef00c2254a00ecb6f003a12145b686b5171a2d8a00ec3c901d22dbc2428ef1009e3404233801d16ca3614462876f057a2dc4797808516de2dc400e805518c21a541798b63018a0f5c5b282b9191902167d08a9f0fde254c6cd813504fe021435782e505022b0c053847d1f9e25140ed894912e626fc68880c9018a031c0758ecb1d66385429d89431bd613f4335872d1eda2cbc1ce8d29017a0ccc7bf417f98be001209dccbd15ca332a05ecd85057a2d9474f84910421018609a889504fd0076074804116de12145b8862316da19b45618061003a0d641a883571226121c35e401d80aa03a45b7813b0c462dc433680611f42040c5b686c1003a3dfc68084670f1a366c6d18b1f094e2b0c2428b8d1a223acc1d08f051c2a3cbc02083c91de2013c74f869b1eda02f45a18c091b0e32f457884d9165e14041ce866f0cee19f403f8973113e3b2c7888f2511fa22647c38f990c9e0d6c15d8adf09463e547c18f7311da1e5c5898ebd1d4e28ac13c842d021a147205ec70d16dd01fe5b6848710420e241c580ad04f60a0a030cb71008212140c6856505ce0d543d78c59059e09ec6008465017a22ec3f085e7092a2acc2be83ac803b2dbc5b68ac30c462dc40818041090a05ec0bf87a102e201fc13685f10bd602c45a18c09030a0d642438821003a01841658538830b12145b8817f0f4217ac2f881710c46119413b882b091612540628b91132607c40f985810da504ee5b8805502062dc4074804116de04ec5b68ac30d7630140c281ed10722c245a183491052082c5858c5d019907b65b7870c83b304fc2cc418596e2) (ReplayFast.packedGroup 6 0x9c0fc820106b21a0c243818903b108e65ba8b010de21024352422d95962a1a108c40908ee0264041884f18a6115c196841e83bf3db45b9801b01d62adc0ef41499a0206b458981490949081e40882bd094e1ff426c8b531b362752100c47703d907ce40a881a83e30d4401d414796ca0b0c0a341ef96ea12f457c8aa683bf13d41ed41979d662db44c8817880b31d0c2c2403b808215cc1858a80806700cc5a18b6d15862a1c1ac842903da30245b1403396ca2db4561805910722d0c0198b73161211b4020803b031606244108b19091a065c1ac842907162dc454d827b03da2d8c456804b1182161c52b81ef030a16545b7403b96ca2db40198b7308da2d0c56180590076077c0a78b1883df2db45918b1d0e5e28dc2d341ed93a22dc20e4cb71018233620a7c359168620e45b98b0916ca01046488b6d1586289c451827b11f2072400f809908620f740a741c996ca0104242835910722d0c38782cb00961bdc0e441df96da2b0c5a18a8680772db40198b7308da2d945618059168600ec0b78b1883b72dc406088b882df2db42148359168620e45b98b0916de16545b280411922289c1c5827b11f206ec0fc850707ba02640b788f703a328e4645416f96da251c5b78ac3080e1fdc37785af0886053e08e8807084500ee5a18b6d15862a1a019cb6516da2d0c0198b6f029e20840198b7116ca15cc3e6816f007618120a7c35912760c1a019cb6d16862d942b98ac310722dc401981891042147c1ac8429164201041858625092e2d8c025814f0d4100ce5b88b4310722db45b285730f9a076c010809903a20d6449d8b21061600cc0f6804a83a3076c04c8b6d16862d942b987cd16e220e45868595163a2c8c648805907f60a9c05880270d5a07440ef41ed96c6030440e41df96ca15dc0588021168622dc2b988390d0611dc0208b21061600cc18b82cb0e4a16d45c7822d0bb232d20edcb6d16ca15cc5b881db06b224ec590831100821a7c34e41db96862db45618a8683a31c5455083471702280c19a41b388e606cc03482f6839b236c5e741c999b22d8a0d6cea91d7a214a081cbe1049d01660818b4300b230220b7cb6f01160d7a02ccb650586016203dc5770d0501665b2804116e201545a187850d9601ec5b78059031206140cb8b6c80b301ec5b78b4316e21e14081847700aa01645b98b0916da2d940208b430d6a2b0c246896b16320d0c441870f01f605ba0cbc04115861dfc58c8a2680f72d945b88b43020620e403d8189115a2db446388c1168620e45868595164601545b287850d96010435d86b5158612343bf851f1632289c350891d04f606140a78b73063223e42c38a9503d228e43798525032e187a03dc07b16d9053e02084770616053c18b8c6c80f734042338d87057a129c5a188b70ffa37ac5868b710f0a040c5b2804100f611dc3c688391f423c1436086b515861dfc6cd851f16323cbc4b98a27197a3a7c350807111121c3c26780ad1d963acc57883a701f629343ac820d01320304064866b1be613041cf8c7d1a221ac470a88b50f7e3bbc25281791d4e19bc5428cdf1e2218ec3d9868f0cae0b8c1768f7505de0e6c7c482e90cfe0bfc1ca8fcd010a176411c414796de2d9402082f080b32dbc5b2804108ee051c3c48059142606b401f87110d96138418282f683732d942cd81ff15661c3c2678099086e115c21141ad96ca1b44389418588ee0c2417b414981d203fc28e410b96ca11dc02086eb19a900ce5b28477008215cc50b83170065040e02a8b710205042670082a31bfd03fe0118021134903ae07f81070f6103a609881330f61006e00c801b1349021e5b88461018a109a042c01d16ea019c042818d16ca26c2042c01d16ea2d0c5088067003a04d45b8808516ca38545e0878d1b0e3c145ba8b43161220e47d08fcd1a023a7c0278041010e03042ff408796c634440258f2f16da3acc360848d03da366c0f785751d962cbc0db866b09821efc0438d2914563a9c75e8b130afe3c4433a8be70efe37ac51384a509e613e2043c7270e5a1502033c01d16e2019c5b2805502060ae45ba408596ea029c5b64067803a2dd403383c902163cbc680846700aa2dc40818b6d0d82366c6d180e90d761ad4759878d161220e47e68be7168604d45028deb09fa3c140428b6f1de211cc27b83a11a2203ac70a82b902122cbc6c38cbd04f215c44c88179073a19c47888f2511fa0bbc0a48f6d1132021c4768797030a12e43998b1313c218d475e40eb803a2dd47e68b7100aa040c3c68b6d1d661ad435d86c11b36119c6d180e90216019c5848be71072281409a8f05010a2dbc77884fd1bd63cbc7d080a708da361c74f8cbd009e2bc41d38df30a020e743a080eb116a1d5a0c2c83905ce0d5413d807e82932dbc30c87ae810b340423384fd1bd62b0c5a18f2f161220e44d887f7032e361c12b87690cca28e465e8e9f00962c641e383a7009e010423b80710372140426089c90fe200143df8d11076a19bc7538ebd162615fc7888085199e0b9c27985c0810b0f247d08b0b09e60612033cb7102922dc400e8b7500aa040c5b686bb02162c2441c8a0514a6065c5b784f71a220e842398ef1163a04d478284670d82366c6d180e917ce13f46f580091e5e301435a8eb30f1a3f347d080a708da361c74f8cbd009e01041d38e150a02))))) (q (q (q (ReplayFast.packedGroup 6 0x2ad45b18a07158616ec54188ac827b2d8c37986fd10ce05f429f404796e20d5423b8ab516c6009c5b7813d05ce01043d7827b061231640428b6d026a25844918a0718ca23e43a685a71856031406383dd0456011a09ec027026a2dbc5b8847718ca2d9454f876f027a0f4c13d80b4827b2dbc23b808b0a2504ae4b18592823f1e44432411b96c606c424086fd0a7d04065b188d70cf6075c52e40a9928e2a1a03fc85916e9019e37f871c80cb0b6c12940278236047c15c811b16862dc403f806716ca009c6628b65008206345d186d700c901fe0d48b6d0c31019e08d8b430256046c0d48b0916ca01040138565031a20e4648806701922dc43db847706aa191c32182c30371019e0138b7108ee0d540338b71004e0d5408d81a916122d9423b8839025632440208565027a16ca033c465004e2d942b28b6d16e20d540c680a9023606a45848ccf11f2010409584770716047c41c806700fe04043ad814f02dd04f601386430c8e2d940c6816c825702a408d81a91612009c08f8839121e2dc409580c90e3e1c8405887b717f631042ad88b310461b8c4b28955145e2fda095c11b1686009c08d8b65015206a4584818d10722e1c2d980fb0596223a054cb650082009c2b2818d023e046c41c80a916e211dc1aa812b019202c43db8bfb16da04f40258c6c8257009c08d8b7116ca06340d488390366046c5a1811b023e2db4095813c83670b9c2798b4314260b2c2d941a98d462dca0b6c2cb0371050e5a6894e827f002c0d4413d80122c3441c893b1586281458e88ad130223044638493065e0d1c5018335132a1aec459866513961d1c2f2412b804e2dc44af411f804e310c5b140659306019208dc11b16ea009c5b887b7018e03141eb812e82372dd4013864916e1043e5b880c119ad04065b2804107ba07e40dd40f38d1a094206dc64916e102ae16c8628811f1df43cf405596e62c6c40f86d90db9011e0f183d7027e04f2019c44f048e07ca013c04716da00cc5ba802700aa192c04788c5115a20d441b8736811f2b0c5ba864b16de2d8c0e48a8680ab00cc0138b6f0e19009e0198b7501b6192c0238b6d004e0dec5b9402780662dd406d864b008e23145b68b710156036c0198b7516e219145b68ac30c96011c311882d168e0a3c63983ab07b2055c43b886b16c6009c02a80a1092e224c1008bcb02ca1fd408783590cd22e5417e811f0236318c26481430bbe0a6427781c503ba17a4047890b0b3902ae0558b6316d220d441b873681b7011c4628e151d662db40198fcf1f423c14680804f08ce03cc5b98f6d0ede2a7c58d80850b162b0c4ae80db185e11f41e483d30cb6243474f8b631a222dc47978359128e10a41bd845304f6205c232845d137e2d0459d8a63071e0ac4500838311a2160c1d8853b1bd613f46cd88d7165e202c539872f0a0213044b687bf0b4e37cc51f83371efe2f6a079c03316ea188c11184fe81b7032c5b8404780662dd4023864b025604047bf803316ea011c3258b7116da1a8c5b9846d019634446c38d01009e036c74f83c91e5e2d943c68e151f9e3e840798b6d0d462dcc0238b7108ee00cc5ba864b010a036c558816d0192253c16f845d123e0e0c198416d96da1a8c5b980db11b620b40198b75008e192c5b880cb010a2cec5a08ca71182051c1658b65008200cc5ba8623044610d412d886115e61a82079c0f30e1a3bba095c70d16dd03ce40882bd09fa2cbc7b68eb316da3c14079827905ae34a469388d313c21d4409584bf09ea08da0a3ca57184103ce7598ea71d7a3c1428084c1032e0e7478880f2820300cc5ba80470c96088c11f40f39eda3c14339867703be09f206dc03316ea011c5b8864b01962d8a055c5050d060802023c04716de2db43518b7316ca00cc5b880ab03162dbc5b2804108ee2dd431182230bf61bc421682c3158217840a38c570d3e06cc0e040ab96da2b0c5b181c9150d011e5b88b6d0d462dcc23b803316ea2d9431181d90422366c0b68eef0316036c68882d90142125c44980c101560fbc02380f3020207da06dcb6d16ca1a8c5b98b7103b208446cd816d1dde062c1d08d871a0232f40198b751e5e11b474f8eb31c2a1e341038b2f0982013c2808b1b008211dc1e48ac3057a3db43118fcf1f423c141108f7f06de12cc3e3847501160b0c32280c908ae116445881b900c615d4243881f047228ac13c8d2913c2205c3a880da84733a9c75e874f0cde19dc33e87c11f323e1c44c88fd1e4a3c442bf8b1302923b2c25f8deb12de25cc3a588468317010423b8ac303160624543848d0f0a25144a38343137e012c0c2422196da1a8c5b98b7103b208446cd816d1dde2d94019823884231ba44f583630e3e101a0b6cb6516e200cc5ba804108ee188c0b68d1104022e5416c80a1092e30fc3b0876282db361c6808cbd16da1a8c5b9846d009e3a7c70a8b650f1a2dc40ec8207165e14041ce80331e5e0f2456182bd1f9e3e841218b6500661a8c5b68b7116ea0b0c20482230082188c0b6823f0442084411e8b6d16e611b45b282c3008211dc38785750919090e7bf8243145609e46948d2713c21d543a9810d0ea2256c36c83a90eda1dd422942439eda3acc7828ea7032e3af478883bb0ce62c4c33b81de847b2d945ba818b091a1a942ba823d0d4107665b28b6d158600cc5ba862316c6) (q (ReplayFast.packedGroup 6 0x3e6c25643299f32077a18ecf751f050c167b9868885ff3aa428642fd9f422b820a3cfa1028d05b67d0816c85f73e84328418b8f7e062a17bc57903150bc61ce818a85db1efc33742eb8af219ba174c5790ce10b96525857e85c7292c77d42db96263bea16bc2cb0b6507860f08b6285a72dc423b88e2859f239c41e411182222d8a12ac25516e909e63158420843b09e45b54199809e366c4058199043a2d9a160c2dd03890af65978089038908765bd87b5004d085e6d68daf042e087208fceb3023e2db2158c4071251047e08f8102809f013c11042a78dae079a151cb731eda0f2424f42999e0a0e842cf418782ca061a149cf0507421e52147c93b06e90a0e3cc8f6c85030e845d04187829a061a0e6c1cd16c509fe00c80210dca2ef453a427d95462cec246403f954a00fa12dcb4313de096c52a40658b1a019213ccb43109616ca080cac3141a040213bc28d02ca139a13ac8d3004d09c655d870284db37546c28027126e0eca12ecf0d00362b5212dc84d055109665fd8bf90a41095e47088d50969095657f856a84a72d9c1e3803304e9093e07f8ad2848b24ec11641799d662db459784c102f224dc084424397e60eca0d6c1ad1df108fe31686230895081e7cc8206847b2a7c54741039d662db4081828683432d9c5b681a116c508e624a8924846f23bc609878b15ba18ea110c4670f39086625487fc84233e647b98f83040f06cc532409796c6125c04b4201829208c20ebc9e91f42075a0fcc38308c107865318a6103c209c20fbc7cb048a216a0f9c439043212d20eec1dd0579078637d899e83bf3e84327412d825a08644e941dd8f6a32da0eccf0d01d62b52027c2410f6a013a0ebc1471f320aec327813c83931a040d9835d1efd06c67b981b0838b3acc5b6866b17c214020e0c6871f2d06e61cd867e8367226433f41b191323e220d4cf131e4d062e7888672830b3c44793417d8cba19820b7c49d0cbd002e005865e82db3f34342414f9f9a19520a4cfcd0bdd051e7e78684827b3f3c2f74139828e2d8a039c07316cd04d63548b6e824332cc5b840658c4e0192085c20116e1040646e826c81e71cec5b140b5816a2dba066c51516e9032e1cb8b74810b21bc5b9407b83c22dca013c02705d5015e113837c80771eec4a44027857a124200ec03b004e00745ba8a8b12422dca01dcb7100ae021403d864b0c9200ea003c1fb05820b4c090800680f7015c0138a8b003a2dcc311822309fd00fe56187b88077009c2a48b6d158600fc01d851e807f00fc41a8736807711dc00e8b7316ca01ec2b98041071209ec01d8577004e2db40de887d137e012c085408596c62db45b88ac3027202143258649150d02165b88b6308ee2e3202bc01d12422dca027c2b1163d011e5628a8e807f2314456401d81960d640138047026a03345b88e1507921e347d08b6d1d6611b45618945128e3a7c79789bf009e010409e80c1018e032401d8b631a223db400e837b13d6361c0798d9b040e32f45978501098200fc58d8a8b020223947e78b0b1bd609e4105876905ea012c13d8ea7030a17043a78ebd1dde29042d18149139900fe065804716da25144a389bf003a2dc409e80c116c6009c09a80cd06f603242368359018e01042148b6f031602142ba8343007e012c3588309030a1c3c362816b0c46015a042cb6d008e123400ec02716da2dc409e80c116c6281c0238135019a11b40658359007603244a3892315861eec59d8a79003a169c042816d029e23920b6cb6d004e04d45b8813d01822d8c5618a0712461eec00e85a701922cec042865916860dbc5b7414f8ed2114a09ec0cd008e2db42368041009e032c4a28947137e3cbc74f842915863acc1ac802716e238541e4878d1f4204f41bd8d87057a053c58d8a8b1f9e05b41498207020223941088b0b151e2cbc105876905ea366c456804b04f615d454d8a950a0232f4460810b0b0e0bec13c86791eda29047778ea7032e2d447bf839d1d7a290a0b6c0cb06b210a40ed8b62829f03343e38b6e827b032c1ac842916e21eec22e403b8aee00ec18b40cb808e2db45618027026a032c3258a8681972db45618027026a2dc400e8b3901962d8a09cc3590852076a095ca9515762a3208dc0450dd60e2a080c047019a2dc44168b4700960dec246857518aa1a8412c8ba881af0e74338403f905a2dc45a380cd008211cc582804b041600fc17d40cd808e2d944a98a9f0ede2314013813516e22db408d837b0f762cec2368ac3003a11f409c8945137e033458d80d7018203140638b6311ea281c09e86ec81af011c5b28b6d158611f45b8837b0f760d6423b845c819b2db44a28b6512a604e44df835908ee248c5618a9f0a661dbc462813516de03345d58379018a031c064871b0b4e23d429d808503a60404319812b134209ec06b411b96ca011c5b680a7004e04d45b8837b0f76088c646404796e2011c01386490269011e0238135004d011e0238b7109aa135c18b87b6810b2d8c5038a67023619ea023c047156a2d8c0138b6d12462b0c042801d026902165b68a070689011e55a8b6316e2009c23b8355008e2c6c5b68a07029e063466780410aca0e2c04281bd15861a4449188e51672169c4df87690cca29f454183dd07a6012c633414f804e04d40a78839044a32320a7c02716da248c00e8b65118a) (ReplayFast.packedGroup 6 0x2a7c44881710b121884265851707a60cb455740fd83d61aec07e825d183d025e5b180c10142025c13b432182c20f82088cb6301820c84088440596ea2dbc4cb860c88070d345ba43fb843e30ca1fcc2e7198a159402083091146106c0f18045028a278a1f7c0fb02a631ea1f3c649081218fa162c56305890a9e161818d054e053444742a7998a0a9a1d5ca9f075500be017804501f10f963f4810a85331a8c5b983ab00c1061614c8184816b2d0c5b540af815e02d21f0c47703c61fa401b80ac87b72dbc2fd83f6821300746ea8d1106661ce408443d9973a073202fcacb151900ae1fb802b00be1fca0bfcd1102fd0f2e3f4870e878b15d434c435f8dd6241216fc38305bd0cc6565839f15190c6661c8452804f36646c38bb3042a2d9c6ea83b3004d04165b186fb0d7101ee40f83190ace041203acb7300ea054403d42a38cae1dec7ca835f05460cc411843b987722dd21ddc77305790ee6594884286830b2c1a042ad965e3acc2608179175e233c48342038046007c10182ac876b2dbc242842c861b2dbc186862e821324dc08443b186ce22921d7c7f70d2d0eae5b282c307550eb65b2818d00e10eae2ba8c550d41045e060811687472dac5a182a4864f2d942b28041036d01c65b282c30082159434c8071064e06ea013cd87004e2d921c6c57518aa02b41bd87cb07162d94350814d0a450be65b98b65080a00d2164c5f7059101d603a83c485b72dbc23980b4803b00745b542bb96ca0b0c020870a84eb03dc47e41a1929e2d8a0adc29901ed015616d8f0c809706845b5801d16ce2b145b88b6d04ea2dd415d85cf05f231440258359172a1bac3118c8d0d162a3403585750d31012e5b5801d16ce06845b682bb0b9e0be462886c111be2b145b88477009624f41b8846501920e0c41883a300e605dc0ad8a79128a251c5378055071a103437342f996d6237c2a0871f05510aee5b8847716c60aec6288b8c85770aec5b88b6308ee07b215dc93516e109d65b5801d16ce2dc423b8b430efe24d40f68b6313d61c7c1bc41a180962dac00e8b6704ea0aec5b5801d16ce2b14025827516e20d5423b864908ca1f8c1c18b6311be27ac54181a085772dd441c8c4314aa2d8a149ca6f00e509d65b8835508ee2dac00e8b6701920dc4628864916ea308c62189b316c6253c23c8b6c84630aec628823081ef1e4c782827480972dbc5b5804b18a22d0c386404b85f22dbc0258b6d052603dc5ba42f996de2db40258b6b003a2d9c2428b7306c608b41548359128a20dc3ff81ed16c50a4e5b884850efe24d44a2829316d620e400e8b6706c61ffc0f68b6285270a4c5b9404b96de2dac00e8b6700960be45ba404b96de2dc41aa8b6b1072121400e8b6705562d8c46f8c4716ca01041738c590612012a17cc85118c22e7a149c485060e07b45b28c0916c503de5b785f510b9012e5b2804116d600745b388df090a22b459e804b05f2213c07b81931449080614982008753054c0db43a796ce0f1c40d86b687472d9c5b188df03410e7e1ac842908b90e765b18b6d0d822b443708b4d08f50e5e427850684eb0764083818484bb010c4a84027926e09d449b8337072e009a127c8ef1e1a2b54074824e830b3c147778b6f0b3e061412e84f4864f0c9c28341d99dde1d5c3c98eef16de167c0c281d9078d0e6e5d98336805b2dcc2af8153005a0eba1cbc9e109410c3e78283a1158d06a65d0830f035105fe405817e872b34446c28bb30a1605fe6888b6315ca05fc13c42078362081c0a7431d880e24aa0e0ca7d0341053e18e8681029e0704118432f9efe0842127c1ad15aa093c4f342379dde06b4786823684232d545b98f6d079208420e0c149065e3e540e083c91edd002e142800a821b2b0c0868c9c83bf065c3c982f115aa3c340d48bc703bd0e4e4f382fe866f241c19b435d86d63c3217bc8fd06b90a760b2829d051a089464842379dde08da141cf2f11fa0bbc14141c987c20f9407f801b0da62e120dcc1c903723dfc0a3879904623db417b42838372051c15d813d06522d540d882831efd0c167b680d706090e265b18b6d0b9e1e921bcc5cf080d0d7617781c885d73acc5b682eb05da2f843c943499d662db456d836e83af3dfc0eb43058cee0de217dcb731eda0f2417d42079efe0c141ae820685b72a1416d433b87722d9a11ecac5047907261a481c916e5077e47782ef16aa1a040b6823102920ca446681de83933dbc0e442f783620cea174c2e9131e0bda1bcc59f11fa075a100c9e90366080211bc389022608da0e4c1b10392051c1bc8230835b3acc0d6420182da0ca4100438f830a23f447781b1039205b411881490652077c7c88c390ef50e267778b6f11de2f4c11bceb3046e2db21c3ccb907850df6352892c86f304f419481df06ba3dfc3bd43758932300c29441d796e63db41e481d686e72db40f2840716990d6e565898685f71dec7ca82fa868f2b541ad8281068d0bee34081df05f50dbe4b38be105c90dae16d8be105c50bf61e7826313e90bee17e82fb04610d7e7ca832e86b70e8406b43478cee0d1a0ebc67d03ad0d1e33e834686932d543408147046204f41e48328868f051c47e82bb13d20cee194813c84b7096c5b54221802200544c241dd88ce07741104333842a04a44cd414f9f36053a198cf9b06b5077e7cd81de865f))) (q (ReplayFast.packedGroup 6 0x32bc02540398112014401c85f700de01743518b6d16e2015c23b850902de25f45b58b43014e182c41d80750e6101460448b7116d6015c01c805d0d4617dc23b8b43018e031437b88f50446082402880b100ae2dac01c805d0d46029c5b640b196da182c41d841906220c2c0f383170c620fec1ef83e305420a6c65d876481132dac02b8b4306b21dfc5b6406f96e211dc11482270bb22ed202ecb7116d62d9c23b8b43016224d452a81db16c500e65b8805708ee2dac5b9803908762c1c50f8b6f15822db40538b6510e60c5c3e3403980722d945b5805716e6029c5b64039819e015c5b88b6b168600e457d817100de022c02e84770162215c0f68b6314aa2d9c6cd8b711c2a2ca46ea805716d62d0c0b78b7302e211dc0f68d110252030c04e8b2f0f1a32dc04483b31bd61ce449b8571052a3c1423a80411dde3db47978b6d1d66065c053828f05e2361c74f8677176603dc2b088fd046e06c417d8f7f1872161c13d83430ada1b2418c82d3062e03ec2e3864508d620ca067c05716e22dac5a18b7300722bec594817100de022c777805d1bd63db46ea84771c2a3cbc2eb87a70a1224f47bf80c9019e2d8c688885714aa349c68081291e0a2d9c6cd804f02120664061878d10161dcc15e824316da15840cb828f035a0bc474f81a90cee08dc08d417186b22db45618a8680df015c5b88b6b168605c45b2806f0dd605ec2e4887280df2dc40b88b6508ea01bc02e8039044605bc23b819116e205c45b2847500de0174111816f08ee175c2e4845b04c2099407d82a105362e1c2b68238832306442e38645166e099413180fb170e2b220c8cb7108ee2dcc5b2837108b624f406480c7018a2d8c52a8b67052a0d7c5b8847500ae2dac5a18afb1652088c3168477082212545b6871d04c60a3c564417180ae2dac5b980a716d901be02b8b6b16e6064401c805716e22dac5a18afb0c5a01740b885c70b9209ec23b817b06e201bc60d87df0ded01be01c805716e22dac5a18afb0c5a01740b885c70b9211dc0bd893d16c60dc40648a5516ce0a541698303044605bc209827b0456015c0b7804104f62dc423b85c716d62d0c57d85c902f624f45b18371019229545b3858703fa01bc5b58b43145e2c62037c1b7173201ba115c1e7079e1f2413489a90aea01ba0c8cb65014e2db20bdc3590dd62db414a822d16cd01be02085c716e22dac5a18afb02de11dc056893d06e22d8c0bd801900dd05ee1c580ad1142079a037cb6b01922ca41118b43167a12c40ab806f16cd05c613d822316e605bc5b8847704c2099407d8c1b07a62e1c5b2857518aa11d443986eb015a0bf432285e70136048202ec03916e22dac5a18b73044605bc23b8b6f083a022c1fb82db02e20fac5b28575153a017201cc16f16e211dc01c8b6f12422b04045817116ca010454c831701dd05c65b98b6b00ae029c5b6416f96d62d0c0b78b6b059602c410e416f82de213405882d682df015c5b58b6d1686320a096c84f0719046e44d82fa80e721145f4405d811617ec161884510e601cc1bf805d0082079c18b811b01f102be5838b430b2901ce05783f680af2dac05882d516e20cb402b8b6502f62d8c0968b6711be1b3c1a588cb04462db456886c100e6176c3eb87cf0c46270c229412d80ae2d945b5819100ae3614408817b1a220904253816f1c2a00746ea8773165e2dac1968b6505822d8c0b88b6d00120ecc1118eb306d20d9477782d5160e00e47978b71079202c47bf8c491d3e12245a18887153e28d466987ad0b6637ac1588a5515f634041e888cb0e723c146cd8b1d197a0ab449b8065138618541ca80f705e23db4613812d13ce23f41688865110a08dc4f4867d0c760a8a0c8c86916d901ce5b1800914ae2c3a02bcb7106aa01cc0c8822b16e210340258cc508ee01042b2838b0586015c0a2848313ae01b2039c3b116e231241ea840d08ee09740208565071601cc5b883d5081a012c1618223008211dc2b2838b18920b1412e8cc507622d8c16a832d199e0da4583803916d61f845b685d10b1a250417e89db0b0e299c534818707ba0cd416a8b710082012c161832d160e333c624822313b6161c5b58039110e25840c6825d08ee0ec45b1862d146e1c74479809914fa01c440287df07a50cd64a586bb128e0cd2039cb67158a2db45b18b6b16ce237c05889410d8201cc537440d96da0b545b58b430c310f565b884090d250ec65b88c4908ee2e321b4c4d509ae1e6a1b2cb71189200442048c9e86572d9c5b188df00e50046007801106550cb65b88b6f189210245e18c9f09aa135c195c36907a900ae422802a85ab2dc44af8b72854f0a9c5b2402d96ca0b0c01642b1968632b20e0cb73160e2434359876a82e307045b88b6b02e22d9c19580c116c6237c61a8b6d01922d9c5b586c116862b2c2d68a5513de1f5c42682b083832db40b88b6716e20cac0608b630d822dac46f80c501921f645b782230c4231245b2895905aa25041b281770a1e2b2c0e0847117750cae62487b684ef253c4b481e482f7312455a417182f605c212ecb71018a0caa0b8c22302e218842658c4916e2019420485e70c260ec42f9819516e22dac2c484cb18921edc3f183550aaa03245b18b430aae1f9c599892482f7132c6248223115e2dbc13d862116e2257c2048b7306ca1edc0bd80c716ca) (q (ReplayFast.packedGroup 6 0x3754688812901860274597850100ba2db446188cb08962c745398eb309820ecc6f580591b360ccc39c89370f26259c0c58d010596154c2a6864716ce08cc1aa84771e5e30f422082a5011e0e544f38a8506d606a447e82ef012e060451c893300aa08dc31d8f6f16aa2a7c516814f137a3c6c32b40cf80ca200c026845b06e2102c26181f1091e032404b841119a62aa2058c35508ee253c05881e480df012c49f860900dd025e02b89af1e0a00e402780ab1d3e027c70a804b0e5637546218d110252030c04e8b2f0a0201745b18b6d168622b446188cb08962c745398eb309820ecc6f580591b360ccc39c89370f26259c0c58d01072a279c542836b03523cbc47e82ef0bfa30947b780fb04de023202cc04f00ae02ac6218b6316da2b0c5b889b3136a2d0c46f89ed0d82016404b835508ee212c1a688a90163101c07e4059968627b446f805914321f5c51a40ab90d22db202bc05710d22db202ccb67158a2d0c46f87c50ffe178c3c187cf0675015e5b8805716c6013c1aa847703d9015e02b805d16da2d9c46f8ac5168600e412a86f91432203402c8a930fae1d0c3e28a03169901665b38b4306f2251442687fe80af013c5a18b6d158601646cd80ab16c6237c3608057128e25141a680970f89015e02c8d9b009e02ac5b188df16da2b0c3608057168609c454980b100b2366c01c804f01562d8c46f8b6d16e211dc5a1825500ba280c4bf8ccd14ed02c65a685bb0b4a1f1448c87dd02c60c944a740978ffe178c3c180758f9e202202cc04f16e20d5423b80971686013c5b6803900ba02c403a884d1096101c5b883550aba016423b8c1f01fa1cfa04bc1ed16c501d67598e9f1c2a24243958dd5050a027459784c1013e14045b684c516e20d5423b855d1e5e0ecc12a8deb089616cc2198911063e0b5c669862d1196230c7828f6f1a02025c5398409015601d40848eef032e062c07b867711fa02340f88193062e023a046ceef1a223acc6c2839513ce2a1411b863b040e195c78c8f1b0f1610f44f8820f0a3a0232058ce15007224243958dd5050a0274597804f1d663a7c5b8835508ee15741198f2f1686095402e8deb019202c40278b6d16e20d542ae884b00b2033c5b8835508ee07b2067cb63129e000460f40b18866244418f8f051ede1edc032855301562d8c60688ad0682340403a808f02123bbc02a819704e902ae5b8835508ee07b202aceef1d3e027c3958285013a2cbc2808b6d1196230c5398eb309820ecc6f581dd0e7224dc3c98967031619dc5618b630e3e015453e84070eba0e544f38a85046e18ec10386571e323c6c3c58885048e0f1c25a81f313ee05440b283bf1346171443f820280ab34445b18b6d1196230c5398eb31d3e1cac142809d165e13041d98deb03ba1ce449b879312ce2b0c1388a93096a274c3eb87e50b3e202c6d78d8511fa158408f82cd06d60152047c75f0082319a03ac93f00dd01760278b6d00122d8c5b8847706aa07b202cc1eb006e0d343538a8080ab3c344778206809f01740278b4300722c7412a844b136a212c6418b6c809f013c0048b6c809f2d0c027884d1096320c5b6404f8072023c7b7805d05721cac6ea8b43115a340423380c3013a37ac1d9817d1c2a2cbc16e844b164e3c1446180f1119612d45ab823f00b21c7c0278c0d0e3e2d0c39a805501420b641468b6d02e6123439b87dd05e901565b383230fae31c2027cd11009e1ce449b857100aa366c63887dd064a320c5b64059807201640478f6f00ba0ae43958dd5168622b423380c3013a37ac1d9817d1c2a2cbc16e844b164e3c1446180f1119612d45ab8f2f14aa2d9c6cd81dd0e7224dc2b880551a2202ac7bf8b6d1d66182c3bf8cd914e63a7c03a40559baa34040ee8739126e202c02a8279072501566ea8d01101609e44f381dd0e7224dc46188cb1e5e0152047c0a716d901be04583150a5a054460c405980ba032436780390e5637ac15c8dd5076605f45a180f11c2a2dc479780c11a2204a4061809d165e0b7403789af187a26d44d98f0501621ce449b8b6d0ae2029c305877f001209f44a3825b0e6e3dbc74f8059069a366c10e84f10896340458e8b57011d016678d844f048e12d44dd897f00b102c619982411b36361463887e513d901be02e82b900721cac6ea8b710182344409480c3013a37ac1d9817d1c2a2cbc16e8f2f01921b3c5a180f104aa01bc5938b231e0a02c406e80e5109a0f0452a89111a022c0c5b38d9b1ede04245ab84b50ae2202c13c89e705fe0152058cb7100de2c9c7828b23168600e412a805d05721cac6ea80c11a2204a4061809d1bd60ecc0be8e15165e0b7406280c71e5e032436780f116da3acc0e280a70c161dfc13e848d04b61cdc5398f6f1d3e0d645ab84b51b36082c10e84c103c634043eb87dd0fca0bb4180839504da36bc6128d850cee3dfc4f387931472040c0ef83491f220dac777859f0401023e405827913ce182c2468a731d3e1f5c3f282ed09560b946d78d850cee0e3c143835c80ab2db475982eb0692182c5398adb0cee0e3c74f80548113055c46f8a7516cd01d677781de80df00e45a1857b109a212c6418b6c80bb2d0c02e8a8716c60d64085405d95862db202bc1130266023a01cc05716d62d0c01c884d10962db439b40518106218c07c403980ae00e400e8b6716d6) (ReplayFast.packedGroup 6 0x2dc2058c29b15ed01de062807680272dbc239808b07b5002602a8222800707ac0258b6715a2000c5b78009124217ec5b9899717c602c40098a9916ca002c324811a816307ac06e80df062e078c04b885118a20aa2004c0dd01be00240fe8b6a8017037406f840708f900265b5800316ce2b4435d81eb0e42237c00485db01620b2c5b7835508de012c045874103da10240058b73033a1f5c46587cf0272164c2cb827b03e1002e5b2804107f203b2001cb6701ba037c0058c5100061924154400380163144001820d08ee04345b5840900e301342a98070821b037406f8c8280172dac0018b670d76037406f872111be002c0fe8355156a05dc1c1845a805700ac1f940fd821a2dca011c023105d03865b3835a81a704f40a3816c8103069c0d280810a0d00e62d18039068d033e1aa81708113236c04440ab9912282a04bc013002a0b4a008c01116e102561ba8b66811f2634644406b80721c3202fc4c900721b0a005cb710446015407080dd01be139435d8b6711be0c8c5688721000604c4005805f044615d43ed869900d607d202fc6eb08b62f641c1832a8017037c06e840700bd000e0258b6715a21aec07080dd01be0254001840716d61c845bc871903fa2dc42d68a4f0086088c63786e90aea1f6c6288b650586002c0a287c913e5002e37589c10b75000e5b58003012a2d9c56886bb01c2037406f872111be2de438c8c87064628e40ae81e90016159406989888017002c1aa8b708017002c23b8b708017010c1c5899c800702545b38ad10d760d640ac8b71026e2dac20488df16f2321c45f80b1149e023c00182250c9a201c22d4003812a2dc409b8b6b16ce2b44474840911be321c45f81590162023c1658b79149e05cc31686bb0dca169c50180030016024446580fc801704dc5b988ff16e22dac23b8359121a07b4005400396ce149c0f4881916ca000c1938cc517e1023e0ce80ab011e059c24081d30356033c4bf809703aa0244382413796e2088c02a409596d62d9c56886bb03d6038406e80df11be0c8c0c18095034602540f5813716e1068e20384e516e205740f4822315a210243748c5104aa068a09bc03907cd034e3e88b64812b037c06e81fd16e2102404a804d0121025606f80dd03fa1aec5b388df06461c8462180b100161f5c0e08b7481232d9415d82e680172d9c46f8721037a037c07080dd03fa02c41658f2f16e62dc41aa8477026e102435d8ad103062de40f58b65008215941738cc5199e0e2c13a838314ee116c2208c510c8e190c17e822516ca2dcc47f87b102e6012c14b826716ca3db474f8d99009637540058285013a199c759866b1e0a385459784c1076637ac68882150e7224dc3c98967031619dc5b988ff07e23bbc0ec8ad511fa3c3404a8d991a22361c5d98b6500960ecc70a8dd51bd6085439c89371d3e02fc06982170c1e1584308823704e60cbc1708a41012209e42e040959e321094477809519560cba133c2670ca6000c1f7427981f60c9a13acb6715a20a4a137c271128a251c1c8835908ee2b2c0ed8b630d8209bc45e427195962a1a137c8d90e42253c47387810f861f5c40442318cfa051c194813d827a08c20a4cd9b16ce00746ea8284827b052401c813c80ab00e402a404d809a2dd2057c0af16e909b614c8b7484d300e420240b5816a2dd2130cb2916e909761d18b7484b70ebc5ba41d78072075a12ac03906f9093601c82f6828f00e40a3424780720a0a0dcc0390371090e01c8304847f32bc5ba423984b62dd203fc03900fd07be01c81ee845f00e44a1406180c22dd2115c03910a9089e01c887a819b00e406640cb8072032a08ac0390229087601c861a840f33745ba42038ee22dd2053c0a716e9080601c8ca883fb32845ba41f5807232320f8c31b16e9077e1268b74801300245ba41c5864a2dd20e1ca3516e906c601c8b4a835f00e44b841998a362dd20c9c03906c1064601c8bbe830300e455e417b80721e620b7c039045d059601c8ab882c700e40d7415594aa2dd20a8c03909fd053e01c89f8826700e42e9412f87322dd208fc0390cc5046e01c890282271f145ba410980720db2081c039025d03f637a8b7481ef00e436340f180720552072c0390bbd033e1c08b7481630d2c5ba40ab963a2dd204bcb0316e9023e5918b74811b21345ba406f8072181a02ec0390a9d016601c833c80af212c5ba4055869e2dd4324835508ee135426b831708b9013e5ba884d136a1562026c04d16e62a7c0278a3516d9013e0268b73160e2a7c5a180390896013c48889b500aa2b0c5b64055863a2db2027cb730bfa1d9c4bc404d80721cac5a1804f00ae30f44da89b316e202ac23b835518862d8c1198b6d00b22d9c26280b11096033c02b89af1e0a00e402780ab1d3e027c70a804b0e5637546218d110252030c04e8b2f0a0201745b18b6d168622b446188cb08962c745398eb309820ecc6f580591b360ccc39c89370f26259c0c58b710aba01bc07b8f2f11fa0bbc68082cb06aa15342048b67098a0c8423b82330c8e102c2a38553187a01540ab808d009a2d9c54f85fd0ece05cc51c828d03ea00a451680990d3e09ec0f38a811026010c2c8408d9ede02340a981f1008229c40e18c75072d015601c8b430e56015c4d78b71009e02ac2ae8c4316c622b40378eef1e0a3a7c04f8e150096)))) (q (q (ReplayFast.packedGroup 6 0x2dfa017c01d05860eac0a6814508ee3154111809b062e00bc0f386530b7e0142017c2c3182200bc03e8b90811f00745b6806d0076088c2fb8cdb16e211dc1fa8359011e188c036408f81ca13242638875062e102404088f507c2079c01b87eb008a1f2a040c2230c4609fa036c08100da08945b58c8901ba023c0868b6c81bb2db4040806d16d632241128c7f06b2251406e810b16c503765b588df06721ffa040c01316d601341618b6480db00ec562801316d60134644823f16ca31fc0258b1900820d645b6810d08522514056838b0806112c316808f00da3224009825b0b9e042c5b1406d96e627646408153036e141c040806d042621e400a8b62811f004c0268b65008232245628b190d461a845b980fb038a096a02fc17502d2150a01dc01300761cac5b5403b96da017c01d8b7108ee1a8c4978b63171a042c62883590459017e01d8b6505862dc45b588d90f0e2b145b9846d08ee0104047803b16ca2dc45b5804108ee23643c38ac518a22e345b188fb01ba2dc45b58b7308da11dc6288b8d16c61b043c38ac511b223ec01d8b6500820324062805f16e22dac46c8787158a2dcc23b8c51171a2d8c360880900260d6453c845b031e0e0c079817702be188c07a8b3101e1017e4db848717260c5c3f4834308b60e2c04d8383134e058c078817700bd037622e839f06ae0d4424386bc811f2a1c5478935128e25140ed88e716c62cf409688fa80bf18b4453403b96e22dac06e8359128e10a44a288e703b62d8c36080e718a200ec22d8383039a03dc6288b7100be023c18b824b0441023e49385f716d6314404784c701bd03de4fe8b7281cf2dc41378b6a81bb01841388b7318a20374000891f01bd037656280dd1519037e493805f02a208a465a40dd96e22dac1388c5111b21e1c562847701ce2dc423b8b6b04e2314446c8787158a037c06e86bf10121f6c1c28b8d16c5039e4738b8d16c61b0440487d70fa614ec38f82ce81c303fc00d865281b70c5c07740d996ca05345ef402d96ca063401640bd81ce2dca00acb670d82237c19140118446168c4b38eef01fe006c20a400d801a2d8c6218014801b00345b6801500222dbc06d8c51003a2d9c5b587770892173c4594015801a012c00e8b6716da3144565851e801b00540068b6d003a2d9c565804b0c46088c0c040a396ce095c1298107074d0056006801d16d62d9c11f804a801b2dac0068777003a310c5b38b6311be00445b78b6d009606642e7894f04b900365b8820101460e0c4a0845b001a00542a880f681472dac5b68c43003a028c02540b584ee2d8a008c0b5021e00445b58c89003a2d9c05a877716c6237c05e8b3d03f102f600e801116d632245b38b6d0eee2d8c0aa871f0892237c3608468816b31445b8801d16ce012c2908473016a0aac06489eb16c502d65b5804b003a2db405384630706028a043cc510a9a2a1a008c01116da012c00e8b671276021c62886e8810f2dac0088b6d009611b45b9801d16e2043c05181f9018a031c1174011816a2dc4324801116d600745b3804b16da2b440438b710c9211cc5c6408796c61b0446f86230402021c38b838308aa03141a286ff07ae092c08e813307d2240205acb7101962dcc324847316d600745b380c90e9a16dc1ac838306c602d45c68b62816b2dac00e814316cd029e3d58b7080d33bc45b783a101ad00e66f584e88027004c4908b7280272db401c801316ca029c5b5403980722dbc628806a807300e40098b65153e011a030cac308f900e65b7801316ca00e4030837b16d901865b8847300762db4561847c80732dbc5b3801d0bf637540a4801316ca2a7c6c28ef116da3acc70a8b711e5e0b6c06280c7018209ec68882410ee60eec59780611bd6088c1d982270e723dfc49b837b079211b44c88c511d3e08bc5f18cb50f263db460588810fe200e2030cb71018e03145b785fb01162dac0098b6506f631440308945128e239c5f1899704d232d4468806910bd01860098b65153e2b0c546401396e2004c030846d16d9018603080b518a200745b38521002501860308b6f16e62a64164830d0de2078a05acb6d00c22dbc5b985f516d611cc00989c70266007426384c9062e16dc1c184f701472d9c49d8b6301c2237c2e7839c80c301846448b6a80c32dbc04582c301462dac05a8b7302a6080c5b88473061a18bc189891b083600741358b67079e018406480c102aa2d8a05ac013153a12345b640a396de1bc45b8406197fa0464407401396e22dac0518b6d12422dcc0538b6f002602d403085750d320c5c3e340b581462db44908b7316de02d4242830906a20d0c24640a397c62dbc5b8804b15320c5c3e3401396e2012c5b7801315322f8c18b87c680272dbc00980c90f8d004e5b78b710026028c5b38289017a2d8c11c8b6c817b2dc40608b5e802702f46288012817b32245b540a396de12145b881890586022c02080a317c60c5c07740a396de12145b882c3008204c45b8892116e62dac5b7805d00c22db202ec189090a2e443f480bc8027012c5b78be3153232d41148b6f0bf601740c9801308020364051845a81b32dbc0c9840116e20c5c230401380262dc206acacb150d0216631808480b3022c2fd8223088a111c02e805901b2035415f413987da106a09bcb650586051444b413180fa0314077411b88ee) (q (ReplayFast.packedGroup 6 0x32d2012c083004900865b880c703de00fa00fc0d7131e062a00cc03f16e2011c5b2801916e6007c1bd8b6c803f011c5b2801f00322dcc0028b6701022e7423b8a9f041a004c6288b8d16c62db446d804901fa018463786b506b21c044e08542803f007c628801916e6011c5b2837b16d9007e5b8816309a61c6c2688cb5045201e200cc01916c600ca00ccb71007600fc025806300320d5c1a88b6d15f2222c0b287e900ce0a2a00cc063007e00ec02585f701062dc423b8021003e00640278b6d06e2019c2e681f700d62092027c01916e211dc1b88019007e00ec02585f712fa01ba00cc06311b600fc01d804b0bee020c5b88477008e2d9401080190192031c0628077035e2454322845705960ef41328073055e016c076804f05660ddc25b856e80ef031401f80c711ea236c1128af90882088422d840f01e101be031806716d9013e031803f007617dc0418b7100de052c5b8803f00ee08a42e6804f196901de0a58b7108ee00fc5b68077098e172c615407780c6236c01f803b009617dc0418b7108ee047c4458c5100ce016c4be8c5301da032459e80010086210441f84e480df01ac07284e31502222c036c03711e901ae0a580fb044a08a411a8c530002131c0788c510f522d62033cc51007e0b2c1638b690e3e20fc39b4063807e00140408b66809f0884207845a80931c7c6378b6c808f00fc01d804b01062dc402082c308ee045c5b1805f16da013c112806b0092115c033804701da018c2de805a80cf0894010801f0032020404c829f0c4621b4033404980d600145b38f2f009101ae5b880831861019e14881730335017e0648c30809f2dc40418c31009e31447978049000a2d9a027cb7100820b0c23b811716c612c45b38081168d012601d804b16e2031c0278eef00be00ec5b884770bee012202fc041058611dc08b8b6d1c2a34446ea8e9f0f1a020402f8067008e3c12033ceb30252030c0028d9b06661dcc59784c107763dfc5b6878b041a004c1218179175e241c0758bb301fa361a02fc71b0321011e02082c316e211dc08b804716c5013e00f8019153217ec2968309012601dc0f14047808e0b0c041811b0082008400f88db01de032438381251161012602582c30106054c41288b0808f01041618b7108ee045a01fcb6d007e004c0028b67007601343518b7311fe32240178b6500822b0c203805704da2c2c22583a504f6074201fcb6d19122eda01dc03b08da2db201dc03b000a2d9c3518b72807700fc5b6402f91fe013a008c01105d100960a982c304be21c2002c00d00da088c02385f719b62dc40248477004a01b402385f702123acc0178d99007600cc6888215043204fc1d98deb1baa1ce45f982dd00da2dc470a80390ae2004c0248e9f09e2011c2fb8cdb16c62b145b5809516da1fc43c9896705d22bbc0b9800502f63dfc797822318a208f46808f6f02fe19dc4f38a8505c606a447e824d13d218f411886230dca3bbc297883b127d00965b282c3183a27640a98573008232040db8507004a188c072404980da011c5b585f70446188c084825901c9011e5b983c91eda00ec1d9802f1b3200cc6888215043237ac6ea873917e601b41118b63027e2b14009862316da3acc1608b6b1c2a237c5b88aef0b9e261c236803902e63a7c79789910dca11dc3c9804906b22514203894f07123c1402f8c510c8a190448a87bd0c72011c165816916ca361c2ba8c550a8a00441c580ad030a0ba4131820f027623f433b8ba7046e06e202fc79313223cbc111801300d607d477781d91662065c47e82e905de075a024ceb31baa00bc0198d11042a00ec0368e1500722db45b5846d1d3e1e4c1d98d99043237ac39c8bf313223cbc09f82c107922d8c562801308fa10fc116812b16ca361c7828c5116822cec05182c300222ecc175806b0b3e3bbc1278246808b088c0a7403396e211dc0ed8b7108ee24d46288b8c805f00bc628803316e211dc5c6403396da00bc628806d008a17dc5b98b710206102456280330706116c1ac87e9004a11f41e28a8c8067017c0248f0500da007402285fb1dde17b401d85f3039217dc5b98b711c2a37546888129018602745978b6b08da3a7c0178c511d6613045d78deb076605f416e850116c61b0408188df16762d047978ac50026082c3c186eb10122cc4019806e80bf00bc628806d008a17dc5b98b6b16c61b0401d862311be088c0338b630d822dac46f805f0e3e0124782806d003a01142fd8eef0bda00ec2f981c90bee2dcc5b88e151baa344409480c3013a2cbc5b5846d1d3e00bc6288eb309822ebc6f583b302fa0b742808b630d82040c31188df16762d047978223002620c437f853b0e3a067c14d8249075626dc19883590e36116c7bf849503e6090a033cc6f06e60eac390816f00cd01be7bf8242809300bc628806d008a17dc5b98b6b16c61b0408188df16762d0456280130d22281c0de843f119202d453c8a01166230844d54045805e3144084806c805f2db4017893b01a900be036803b003a088c0478b73008e08f45b882890aea31545b28477071602b454082c308ea00bc024803b00da023c5b9804716e208f45b284770aea0a2462a838b015a2a04017847505860eac0a682230bda020403781e70d3e19141ef83e3008a01f2024c65301ca0f7c1f18049008a187430b807d8162) (ReplayFast.packedGroup 6 0xd545b2813705f20b0c02080db0612017c391407780c62daa039cdd5001900b61868b70805312c40148cd3191e079a012c01f109100765b9801d16ca0094016407180c6312a037cb650586157c1d4406d862e2cf4112898a807f38546ea81ad15aa279c07f80e90a3a340424d40298052334a002c005007d00be002802e80d70014038404d800a0132033c0050331018e0028c8880c30014057405f800a04ba02ec0050771016e002826080b3001418e8b7480af00141084055800a02aa027c005040d012e00281f0809300140ef4047800a156a022c00517e900f600281c4807700140e14033800a14d2013c0050225008e00284028043001419f401f800a023200dc00511fd006602b8005800a2dc2008c78301c617f415a400b96ca0f0c1c3818d0b3500260d4828116dd0016002800b022a2dcc008822303ea31445b6837b16c90016005822303ea31442048b6d00220014019822d16ce0a541f24005801a002c08a8f6d16e6088c0fa864118a206c42048b6d00123bbc6ea8eb300223cbc0098e1516c6344409480c300360eec3b98b2f0042065c4c880231b0e0064008800480332d9c6cd82950f1a2ecc561801f00222d8c5b58b6d058600640138001128a2fbc5468b910aea315423b83ca804f2dac46d8c5116da00640548a871416239c5478359085211041c6401f8392158400f81ad0cee06a4013863d150a0a3c74f403381822ffa013c0111e5e23f41e481b8804700445b6800b044607d408a8b7318a20dea010cb6d15862dac0068e151baa00e446d82c318a22db400c837b1b0e02a4010822d048a0d6421489451a02239c0138441071a2a3a010cb671b361e341cd401b9a220ccc0028d9a801700440028d9b03ba006c5b1800b18a2033c085401b9d6600445b5803b1d3e38540068dd5000a05243b98b2f09820eec00585c318a211dc6cd8b6716da088c0048eef1e5e006400980211d6600445b5803b1d3e38540068dd5000a05243b98b2f09820eec00585c318a211dc5b68ac3044600247778f2f0032004c31c8b731ede24d443a84bb0992131c1048f7f062e26945d7801f0cee006c11889e911fa06a456a87930072019c204806d18d900865b28d870d461e34161804101c22dcc7b680cf175e0f2400f867700421e4c56a81a911fa06cc0698409065227a47bf84d117221c3c43a4021801a375419b8bb30216344200dc4db047614ba005c04516d600440118021007611dc002814916da2b0c0068dd51c2a2dcc23e800b06b2251400d801108ee00146cd8333171a344200dc3bb0ee62cbc22f893d08b61c6c1c1801b00720f644bb804880373acc74f84c106b23db41118b6d00123bbc5b580111e5e006400981970f260ba433b81d711fa06a40ad8ad5140e3b2c07f801b097e188c500810b12e602240bb4023802200ec04b8e9f000a05246cd8b6716da0024777800d1baa3acc79780131c2a2d946c386a304a21e347b683bb0ee62cbc260802308ee2e32011cd1117660cdc0cb879305d219dc01184d30fd22cc2011ceb300222dac01d8e9f0f262db40048eef032e2dcc0028b670f1a00346ea8f2f0032004c70a81d711fa06a40ad81ad15aa15844d289cf14d2061a010c477171a2d8a008c22300a900260088009008e043a008c10b00132dac066800516ce0044004835106ae08ac57c83591586087404340119a222d8c066800516ce2dac01d8ac3011617ec00c84731efe00f460286bb0d6a004446d80230066017c010869f16e6012c4bb8c9b020a22c2025cb630116017c020810111b600145b38ac3090e2a3454f83ab153606ec07d81e100ba2964102891f059d00ce5b580cd16ca012c0308b730065012e0668b6b1a222d8c7bf803d00222d94602894512ee01245b9803280932d8c08088db15862e7413e8a59129e0782008cb6b158617ec0198b73009203345b5803b00662dcc1e48f6d1d3e38540258dd5000a05246cd83330ee62cbc01c84f1013e14045618a9900822e6c37580111766361c31c81b500c204841848a2680932d9431c8108807b3dfc066803b1d3e027c70a804b1baa00140a48d9b1a220ccc3b98b2f0a022d8c5b3803d16ca361c351878d17662dcc7b68337079213c402480cd0076012c01e8b65011611d402082c3153217ec239835901b60c241fe856d085610bc11181090c8a0afa024c011019a2b0c5b5800516ce1a8c5b98a8d16ca121c045805f008217ec00c847311b6008c34f81bb00ba2a1c11480c518a20b7c0524011819a00145b3878d00760b0c0258dd51d3e17ec79780131c2a158411180e109560dbc0088677046227a447e81a906d62a14759403d819a17ec01e8b6b006500f65b9837b18a20422010c04b15320c1c16487e88013002400e808b007a11dc024802118a20dea024c3710e36064201ecb6515320b0c01e80c70fd900f601e80c514a100f60f186a51055008600c808b0bf611dc5b9831509760084276874d0b7202e43228641009213ec05b81270a3200f4603404998a220ea023c35918a219245618a8680670c5411180cb003200ec0028ac300662d9c62886450c821a8c1bd804706b2021437540478bea012c66d8223090a022c2768047016602fc13181e7056e24e41f184dd057e185c07240478bea012c66d83150c6212bc0f3856910ea0162019c07f02a2025c26484c70b96))) (q (q (ReplayFast.packedGroup 5 0xb2c0048beb08c61024045847318a631341ff854d0d9900365b58b7100122dcc0058c5116de004c00080a716c6118c204808b08e61534008801f0e3e0b5c6298c4d07fe245a004cb7116d600340b580130812005c0ca821f001e082c5b9800b18a22dbc00080a716c60024239842d0a9a151c00886db003e1c7c0a0802880231b545b6400d96d62db41058b73001631445b780130002029c5b18b6711be2b4401280588017004c00082f316dd00265b7800916d62dbc0098001014e2d8c46d8021001a2d94031800a801b2dc40068b6f08e6022c00082c312ae053409a400996d6008402d8070800301cc5b88eb3001a0ecc5b68b6b1e5e0304688812901862d8c70a8b6f08e6004c778800111be236c5b38d9b1bd602741998b2f077600e40cb806900222dcc7b68677002a0d9c0118f7f00122dcc5b58b6d00c61862004ce9f06121e4c02587231b0a00fc00488fd00c60d0c02b803b008a0c3a011cb6f002a0d4c009401596da2dc45b5802701822d8c00088df16ce0c5c0b58013018a0654063841b00222dcc46d815701922dbc04584730c3200541ac8945128e008c16b83b5191e1c24014899903ce14dc45088a2804f018c5b5401196e2031c0628011002500065b5806300010046016852a800300345b58b6d16e203045b18b3d003e006401383170002031c5b78013018a1a4c0088b730092022c23984e5008603b40158b6d16d62cf400c801f080e00444788b7280572d9430c83f8804f2db45b58b3d00222dcc00c801f0026101c00acb6d11e204da008cb71001a01245b7808b005a01b2005cb6b16e200345b7808b08ee2cf445683cd059600dc09c802a80072db45b8804f16de11dc0018b730016019c0178b7116da2dac006840906aa01dc46f802700222d9409b86a3008200d400a833900de130c0b0821b129e084c4bd84b0805f0aac5b1401196d62db446f86c1004a1aac01e81e480172dc45b5800316e6013c5b78409009a0242001cb6b16e211dc00188df05562d8a001cb7116da2dac0278b6f009a2d940208565058604dc03b8619006600bc568840908ee00442038047044a0144060831716c6000436081e50016000c0b983ad1042323c0e7859a80a32dac5b88b6d00ee11dc0278b6f009a2d94161856500820044023822506aa18641c58409012200cc00d87b70c86154c035807b0b3608340418117103203e45b18a1901a206fc028404796d60a9459e804715ae0682008cb6b00ee00640088b3d0aa61eda027cb7116da2dac23b807705562d8c46f805f004a2b2c026874116e6013c02c403d96da2dac568878300ea00f202fcb6d16d62dc423b808b0812) (ReplayFast.packedGroup 3 0x1024032847706aa2f7406c80410aca003c1068007135228840dd838b07de29f453381ff07ba269c47984271712190c21b401180122dac5b68ac300a900365b884090019003e5b8800b16c6044416c80a1053900360008b7100122dac5b6804d15860154048400b8012006c000400996d600140008b6b009a2dc4204800b16e61314349806504662d9401a8153031a02f42af84c302c216641e7801d03fe1804004400b96d62d9c0018004801307ec34f894d013210dc09180ba80032dc45b7808b08e60edc5b88b6f000211cc045800916ca0b0c02080ee80132dac5b88b6f00260004053800d16c6002c6288019115a)) (q (ReplayFast.packedGroup 2 0x45b5804d16e200441aa8477081200240038b65054e04dc161818d05ce01042b28083013606ec18b81e3100603e401886430246072c0e381bf00a500260048b6b0002016c0108060800f2dac0008007009a2d92003c00116d6002c0048b6d16e2018c02e800d0586333c0c68295009a2b0c0088cc5054e) (ReplayFast.packedGroup 0 0x40028b6a800300040018b668003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x884040000000000040010000000000000000084600004a0000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x884040000000000040010000000000000000084600004a0000020000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x884040000000000040010000000000000000084600004a0000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 53, 55, 58, 77, 78, 82, 87, 156, 170, 218, 226, 231, 235] 0x884040000000000040010000000000000000084600004a0000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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

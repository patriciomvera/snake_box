import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1bc34867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e27c4d81f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb9d6c236)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722c454889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x13d673282))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xd8daa248)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1d61ec3686b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xde13c1780f)) (.fork (leaf 0x1c629c51883) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xc9d8c240)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfa1d42a835) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1de2bc5588f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744d88d) (leaf 0x148689510))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe3dc037e)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f899) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15623c45883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xc2d7e23c)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61ec39863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1da2f45682d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b22644a889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xdf5b724c)) (leaf 0x1151c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c64859)) (.fork (leaf 0x1da1b43584d) (leaf 0x131832))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2bc548a7) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16625449883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd1d9c244)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d639c71863)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb1d5c2b6)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe95cb252)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce19c31847) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x5b036)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee39c53867)) (.fork (leaf 0x15224444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11d88a)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10d613266))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1428d4))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xdc5b124a)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d61ec35863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d632c5586b)) (.fork (leaf 0x16224447889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xcdd94242)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1dc33837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1de2bc4782f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xe6dc6250)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21c434867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x12222408809)) (.fork (leaf 0x1c22844e891) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15a2744888d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc658523e)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1622bc568ab)) (.fork (leaf 0x1622bc5388f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e2744d81b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12781e)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac3384f) (leaf 0x10760740c))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd55a3246)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x102a03) (leaf 0x11f637270))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb5d64234)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x2023e4748b9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xed5d3254)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e6354698c3)) (.fork (leaf 0xde19c31827) (leaf 0x12c828))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x14624c41803) (leaf 0x125643274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbcd722e2)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021c437851) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023c440871)) (.fork (leaf 0x15e2b4558a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3ac678af)) (.fork (leaf 0x16e27c4b893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x12589a)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xea1541a815)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xcbd9031e)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1dc39867) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da3ac668cb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x10f1f5)) (.fork (leaf 0x1ba2744d895) (leaf 0x14968b514))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1288a0)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 12 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ea3746a855)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x11620c05803)) (.fork (leaf 0x1822844e899) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d239c728a9)) (.fork (leaf 0x13a2444688b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da394568a5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe05b924c)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x106605262))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe214426849) (leaf 0x123816)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x11a804)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ba2744681d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xeb5cf252)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635c69853)) (.fork (leaf 0x1ce1bc33827) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x73066)) (.fork (leaf 0x14227c4e891) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1922a444809) (leaf 0x128649276))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc0d7a2f2)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d62bc5582b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722644b889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdd5b324a)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21b43584d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1422741081d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16228448889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x122814)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e6394718a3)) (.fork (leaf 0x10c177) (leaf 0x13783e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ea3cc728e3)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422744681d) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xe7dc8250)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d21a433849) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xba1340e80d)) (.fork (leaf 0x14e29451883) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x15a2744680d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc7d8830e)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1d439835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1de2c45788f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x144858))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe2dbe37a)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xa213c2684b)) (.fork (leaf 0x1d22a453889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe615429813) (leaf 0x124818)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1da394628a5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xb7d68236)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023f47a8ed)) (.fork (leaf 0x14227c4d897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xeedd63aa)) (leaf 0x10e1d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 17 7 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1a433827) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820c416811) (leaf 0x5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14622c41803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbbd702de)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x108a0f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xee1cc33863)) (.fork (leaf 0x1d22e454889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd9dac248)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d61b43582b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xba1540e815)) (.fork (leaf 0x1c62cc51883) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x19e27c4788b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xcad8e240)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023846e8d9)) (.fork (leaf 0xf21dc39837) (leaf 0x115623444))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ea3545a875)) (.fork (leaf 0x13a26c4a88d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe45c1380)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba3646a855)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f891) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1962ac45883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61cc31853) (leaf 0x110619430))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22844c889) (leaf 0x143856))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdfdb824c)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1b42682d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16625c49883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd259d338)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1e639c718a3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb2d5e2ba)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xea5cd252)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x6a054)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15226444809) (leaf 0x13b846))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbfd782ee)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61d439853) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13225c4a889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xdcdb224a)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16224446889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xced96242)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d639471863)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d239c728e3)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ba2844e895) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe75c7250)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21a433829) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x15222414809)) (.fork (leaf 0x1822844e821) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d239464869)) (.fork (leaf 0x19a2b44888d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc758723e)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf21d439835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1de2fc588af) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe25bd24e)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x10e1d9)) (.fork (leaf 0xfe1bc3584f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xba15426845)) (.fork (leaf 0x1622a453889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3945686d)) (.fork (leaf 0x16a2744c895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd5da4346)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d2394628a5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x139842))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb6d66234)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x10ea1b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1478de))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xee5d5254)) (leaf 0x1c234448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 14 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [112, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x4f01e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ee3a473867)) (.fork (leaf 0x18628c41803) (leaf 0x125e44274))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbdd742e6)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de39c678af)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xdbdb024a)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2b4528a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d638c6586b)) (.fork (leaf 0x12223c46889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x121892)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ce394718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x15e29c4782f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13a26c4681d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe65c5250)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a433849) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x14620c11803)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19a2744688b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11f80e)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17e2dc578a7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x145683286))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe0dba24c)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc3382f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd45a1246)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x107145) (leaf 0xb4d62234)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12a8a4)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c69893)) (.fork (leaf 0x1ce1dc33847) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844f89d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13623445883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xda14426845) (leaf 0x11e80c)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61dc39853) (leaf 0x134838))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2c45682d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12681c)) (leaf 0x10d1c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1b43582d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x340580a012223846010) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd0d9a244)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021e434839) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb0d5a2b2)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2844e81d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x129822)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be3646b897)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xda1341680d)) (.fork (leaf 0x15629c51883) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1161e9)) (.fork (leaf 0x15e27c4888f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x120810)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ea1d439835) (leaf 0x114621440))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ba354668c5)) (.fork (leaf 0x1de2c45782f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe35bf37c)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1be36c6589b)) (.fork (leaf 0xde19c2782f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722a452889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23bc738af)) (.fork (leaf 0x1aa2744a815) (leaf 0x141852))) (.fork (.fork (leaf 0xb215429815) (leaf 0xd7da8248)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021fc3b83f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb8d6a236)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be27c4d88f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12b8a6)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1a433847) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023f460881)) (.fork (leaf 0x13e25c4781f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x12622c41803) (leaf 0x13a844))) (.fork (.fork (leaf 0xb212422809) (leaf 0xba56d236)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x20238440861)) (.fork (leaf 0x1d22c454889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de3ac738af)) (.fork (leaf 0x16e27c4c897) (leaf 0x13de74282))) (.fork (.fork (leaf 0xba15429815) (leaf 0xd95ab248)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d61b43584b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7a0d40e815)) (.fork (leaf 0x1662ac51883) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da3ac5586b)) (.fork (leaf 0x15e27c4788b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xca58d240)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x116a2b)) (.fork (leaf 0xf21dc39867) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1be35c678c7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744d81d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe45c124e)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3646a895)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844f899) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15626c45883) (leaf 0x13c848))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xc357f23c)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61ec39853) (leaf 0x110619268))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722844c889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdf5b736c)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23646b899)) (.fork (leaf 0xe21b42682d) (leaf 0x105603262))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13625c49883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd1d9c336)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb255d2b8)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14685c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xe9dcc252)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b635c69853)) (.fork (leaf 0xee1bc33827) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x5d03a)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ce31c53867)) (.fork (leaf 0x19224444809) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbf57723a)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61d439863) (leaf 0x10d613424))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d62b45588b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdc5b1360)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14224446889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xce595242)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422744a88d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x10915d) (leaf 0xe6dc638a)) (leaf 0x1a2334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a433849) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1322240c809)) (.fork (leaf 0x14227448821) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23a472869)) (.fork (leaf 0x19a2744888d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc6d8623e)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21d439855) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b62744d893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12789e)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xde1ac3382f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x20230440841)) (.fork (leaf 0x15229c52889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd5da4246)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1021f43d83d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb6565234)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14785e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xeddd4254)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 10 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1de3a473867)) (.fork (leaf 0x18624c41803) (leaf 0x125643484))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbd5732e4)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c436831) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023e440879)) (.fork (leaf 0x15e2b45588b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xdb5af24a)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1d61bc3584b) (leaf 0x130830))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d638c658ab)) (.fork (leaf 0x15e27c4780f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x121812)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1be36c678cb)) (.fork (leaf 0x1de2bc5388f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe5dc4250)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844e899) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d239c72869)) (.fork (leaf 0x15a2744688b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc4d82302)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11161b268))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13e2744d893) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe05b9370)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc3384f) (leaf 0x106605408))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13a2644a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x123896)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e63ac71863)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xb4561234)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12a824)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e636c698c3)) (.fork (leaf 0xee19c23827) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x79072)) (.fork (leaf 0x1822844f89d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x11e23445883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xc157b2f4)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61dc39863) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17a2b45582d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b22644b889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xdd5b3364)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1b43584d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2b452825) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a228448889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x122894)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1021e43b839) (leaf 0x1378be))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac738e3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe7dc838e)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 12 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d21a433829) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x13a2340e80d)) (.fork (leaf 0x16629451883) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1101e9)) (.fork (leaf 0x15e2444788b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc8589310)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be36c4f85f)) (.fork (leaf 0xea1cc2a835) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1622bc4782f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe35bf24e)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622a452889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215429845) (leaf 0x124898)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc3d83f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb8569236)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x12b826)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635469893)) (.fork (leaf 0xee1bc33863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x85)) (.fork (leaf 0x1be27c4781f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x18622c41803) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbc5712e0)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c43786d) (leaf 0x133836))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xf61cc35863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13e675282))) (.fork (.fork (leaf 0xea15429845) (leaf 0x12581a)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1d61bc35863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x13a2540e815)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3ac658ab)) (.fork (leaf 0x19e2bc4788b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xcb58f240)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21dc33837) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1de2fc578a7) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x17a2744d895) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x128820)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ba35462855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f891) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239c728c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xc3d802fe)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3746689d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b22e44c889) (leaf 0x144681286))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdfdb836e)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1da1b42682d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16626c49883) (leaf 0x140850))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd2d9e33a)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x138840))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb355f2bc)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2744681d) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xeadce252)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 9 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12d82a))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x72064)) (.fork (leaf 0x14227c4e899) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19226444809) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc05792f0)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61dc39853) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de33c5788f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422644b889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdcdb2362)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a224446889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcf597242)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e6394718c3)) (.fork (leaf 0x106a0b) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1da3ac728e3)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe75c738c)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21e434867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x19222424809)) (.fork (leaf 0x1c22844e821) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d239454869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xc758730c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1d439855) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2c45782f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b62744d81b) (leaf 0x146685508))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe2dbe24e)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1101d9)) (.fork (leaf 0xde1ac2782f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xde19c27847)) (.fork (leaf 0x1722a453889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd65a5348)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11b806)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x110a1f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xee5d53a8)) (leaf 0x3a0380688ce19832048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 17 6 (by decide))⟩,(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xce18c23827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x5602c)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d239c638a7)) (.fork (leaf 0x13224444809) (leaf 0x126645274))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11d80a)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61d439853) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023fc4087f)) (.fork (leaf 0x15e2b45582b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x142854))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xdbdb035e)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61ac3184b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d638c5586b)) (.fork (leaf 0x14224447889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xcd593242)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1de2fc5782f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14585a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe65c5388)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21a433829) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x18620c21803)) (.fork (leaf 0x1822844e891) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2b44688b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11f88e)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x145683504))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe0dba372)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23646a899)) (.fork (leaf 0xe21bc2782f) (leaf 0x107607262))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1722d41c835)) (.fork (leaf 0x16e2bc53827) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16a2744a893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd4da2246)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf61cc3583b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb5563234)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xecdd2254)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 10 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4e821) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13623c45883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x11e88c)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc31853) (leaf 0x1348b8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2b44682d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1722644a889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdedb624c)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xda1ac2682d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x15a29416825)) (.fork (leaf 0x16e2a4538a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13625449883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd159b244)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021e42c839) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb155b2b4)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1298a2)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d61b435863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16629c51883) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da3ac658ab)) (.fork (leaf 0x19e27c4888f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x120890)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21d42a835) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1da394668c5)) (.fork (leaf 0x17e2bc5582f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744d895) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe3dc024e)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b634c6589b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d22a452889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e2644b893) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd85a9248)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021fc2f83f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb956b236)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x13e26c4781f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xf05d9256)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c24326864685bb05ac20f415f9422057c12042db94260a3413e42d98cd21b4a16bc1a70c9a1a4432342d58f2a210a169c84b158a2122168c68905490b364d6897713f90b2e3a3874f144d0b2647188e503190b1e4ea8a1a858b22a44588a268587133c4f48a10856b214c15a42c1912a223c51342bb853220c415ac85703210a9e50884cd013208e2152c66911ca191a150c6dd155e1b5a14fc11f0242063a14eca6f0e310a6e508824114c608f214cca15105a05dc418429586f20ddc0c542938ff6221a145c35306b2063a143cec31da5076e0ed8d0084f7076c67f427183b633f2132c1db19f5096e0ed8cf8837306e460a42558372304a129c1b9182109460dc8c0e846306e460641c38386301a116c1c3180908960e18c028423070c600420d83862ffa0e2c1c517d1082e0e28be6841307145f24207838a2f8a102c1c517c1080e0058bd88403073c5c141fd839e2e020fdc1cf16fd07e60e78b7c83ef07045b041c7838e2d420fac1c7169d07260e48b4283a307245a041bd966607440de8b2483e3074459041ef94161e6a0a9ca0502a5016e504805a808b281402241ed8f0a285a0f5c8831596221a0f4c6630db5079e37086530d55079600387470e8a1dba0f1c6250c4e289a0f0ca170efe249c480405580aa01443ae860883bf06542b988070ad1077668a87991a2d076e67a800119ed0766336872483af239c474818c80670cac019833283ab283c3558a910d51072e5ac8b5b012315f40488a14838b2f740d38bde83872fec5fe816d8cde19c4508816d143106fe60b8c1903771a3c50741b9981206ac60541b597922f1c52c8b9c81cf2ec4073400b80162f0c5d881b7001607340e78bc3036a2dcc5c18b950016073c0e08bc3036a2f145d48bab173a2e445c081d516e106de5c38a57171106d65d88b69149a2daa005c1d70372073c5c281cd16ee072c5b381c716ae07140db81bb037e070c0da800b1da23b3c573400b80162bd20dac1b51605070e0e18b0c837f06fc58d41bb83762caa0dbc1b7167507160e28b488373073c0e681c1038e07245cc8b9b17122e0c5b98b7516d62d8c5a88b4303b206f40dc8b23164a2c7c58980ff162107665998b2f0bf5075e0e781cd03822eb45d78b9d03a62e545c18b7503ab2d845ac8a4716b5074e5ce8b8714a62e220e8c1d1161e064c58841d183722c4a0e7cb7903522dea0e6c1c103962d920e0c1cd039e07040de81b9166a2cdc5978b23164a2c7c58980f71621073e0e48b44839b071c5a941cb839607240e28b468397071c5aa41c9967a000c59f41c7969606545a641c5836e070459c41b7837606dc59441bb837e06ec58c41bf838606fc58541c3838607147678ecd15c907160058af2838706d458041c1836e06f459341b7837606dc58b41bb837e06ec58441bf837e07047668ecb15c507060058af0837f06d457f41bd836e06e458a41b7837606dc58341bb837606f47658ec915c106f60058aee837706d457e41b9836e2c140dc81bb1d8e3b1456e41bb80162baa0dcc1b515f106de0db81b91d923b1c56f41b980162bb20dbcafb036b282457b400b940a2ba2004c009151e002a0d9c009151a002a0d8c0091516002a0d7c0091512002a0d6c0091506002a003c00914e6002a002c005146e001a0d5c005146a001a0d4c0051466001a001c0051462001a000c001145e000a0d3c001145a000a0cac0011456000a0c9c0011452000a0c8ca0b140e288a0c7ca09140a28820c6ca071416287a0c5ca05141228720c4c9ff0015061e4fd800a830b27b4005418393d6002a0c0c993001505fe4c7800a82fb1ecc003417b8f5e001a0bcc7ad000d05de3d5800682eb1ea400341738f4e001a0b8c7a3000d05be342800682c31a0c00341598d02001a0aac67f000d054633d8006829f19e4003414d8cee001a0a4c675000d051632280028287190c00141418c7e000a09fc63b000504f62d38006826f169400341358b46001a099c5a1000d04ae2cd8006824f166400341258b2e001a091c567000504762b280028237158400141198ab6001a08bc559000d04562ab80068227155400341118aa2001a083c54f000d040e2a6800681ff147400140f78a36000a07ac0070a2e0012078c0070a2a0012076c0070a260012074c0070a220012072c0070a1e0012071c0030a1a000206fc0030a16000206ec0030a12000206dc0030a0e000206bc0030a0a0002069c0030a060002067c4df0011031e2458008816f0c2400240b5860a0012059c303000902c61808004815f0bfc00240ad85f60012055c2d5000102a61658008814f0b1400440a582fe0012050c17b0009027e0bc8004813705dc002408f82ea001203fc173000901de0b8800480eb050c000407382820002037c13f000101b605b800480d702cc002406981620012033c0af00090196056800480c702ac00240618152001202cc0a70009012e0528004808701dc000403f80ea000201ec073000100e60378004806f01b4002403380d20012016c063000900ae0308004805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2842182c1950609079e0f38a0e857b080c15e428194260a3414042a5834e0a92168c1a705a1153e4418aa5111509f6509839514ce09f2255c4ab14350b8647282e0817306a405c44af895e286a253c4a71435107e20f8a188a9b1c9c50845478e5228422a0c725142114ee003876e8a671ab450743a5874a2852296c0010ee506be0d789948a5323fc50b4527922e2862292c91f1431148e48c8a188a4300143da451f922a286228ec91d143113d60d984f48a3720bc50a409d8b22282404e42df80020b7a28cc8311429145e001855c835b06b44634515834e051a1d1c3a314290e9e1d38a1487530ea450a43ad875a28521f2c1ad07c9144e0d586868a23065403c450f832600ba210c421143110a62148a18884f109c50c4425884a2862038c00300e114360d38646847708ec508423d847a2842167c007059d08fe11f8a108a17240450b45099206285a283c6a9141d14163558a0e8a071a945074501920a285a27fc1b313f913f64d18a1a89f7002450044f9933a286a27bc9a5143513ce4d08a1a89b7267c50d44a98952286a13fc27d1425082613f8a1283f706542b441c980121402060c20901822f445e38bc90c3d06de5c385bd1711030626d81fb176206dc0fd8bb109b603040e48ba3171607e423481cb03ea074424e81f1163a28ec58f41b7973a2e840db81c881832e1c0608b8889d30aac14144e39b720f146dd44e191022b1c443430798961ba46264039801213b4280402d807200b418341e98dc207a226fc86b10de289a24ec49d166107ee0fd8bba890f121c74b44dd890e3a5226dc1fb1779072e0e58b5c88d311a45b644d992f2256a26bce711ce6135c23f8a1888d711ec2358a2489af39c44c28e7289ab359c1ad8d68899f327439b8c9e897b36e442c8dba8973336c1018cd8896f32ac6568c9d193e32445388c88895b1c8c5084423866628e4197436590aa214451342fd9422163c17142af8d221a4c0c6420394260abc508876283fb163c30441f78cda1b4a0e9c3b910b228520e7c423143107360c98526838b1a5c34a818c83870bf450741c1900e200c0c641b99ace0d946b440e7910a2b3c440400b895a12dc0dc81c3038e2fe40e281fd03ee002c0e081cd039e2f645e38bdb170e074c0738b89179216fc5ad40e796c22dd40738b8917922dac2fc40e797062dc45c08b971752039c5df41f783ee2e4410181b5174907f610181b503fa2ea45e0800b17b512de0df8c22895b30d4612420b837e30820e3c20b095a07ec5e081c703fa2eaa256cbd703f62eec5d88bd51792296c5e341fb838e2e9c5d281d3039306f45c641c7837a07dc5c941bd83f612b425b81c7039212740de44b783962d7a256c46916dd1276597854b1659126e673800719d1125669180051a49123669887d11a65122e6fa88b51be512265078a171cce25d47344487942e3a4c20b8e90890b3acc0d98eb484033aec0048ebc83fb07dc5cb820108d207345b941f783fa12140e581f6890b11a45b841dd9a2e34540ee82f91431120e124821d08f3022c44b8a14847308e4508446f94360ce4181899c88d32da42c88b6a88cf331c1488cc888cb14c435644638cc61b6222fc5ad0a56149a22ec8c30f410b6616c818c8863391c2188e48889f285c4808ac112050fee508816307f509061208a10889701b4034821a886b255455a895c8867105c50b442f895a286a216c28b031e0134180442b9436275446d899c883b2344469818c88331a9c5074417936612f450d41258c1a049420ac619032110464d788cb1349103614f818f00760382205c4bf04960872204c1690471101e06180c5031510161fa83f3031510061a888c087ff28544188ac11065049630681250c110ff647e8a1686132134184884287f7091c11f43f7847208f403b83e38492063a1f0c96b142d0f7e723892b1c910f764a988d5142d0f664b487bb12a90c0e40e830287a716bc44643d18b66207444143cf8e7a1ce451343cd8db62a5436c43c590ce21840c843c391be23740c6438d91720e321decc5118c90ede64e824d193d0ec64268a9d108d0eae41a8a148743046c09f818c873f213454f884a8737283c37086890c921aa21ccc56b06090e5613c8a128727193c323438d8eca28021c5ca0f0d721b0435343879cf606bc73e430982560c221c2c8b305a50e0e6c58da0870338040d68e0286e33a741b8437f950212ba1bac47706950dce2778a12836306c4753437183623a921b7c9251246289a170c6890cd20b821b6c91b14310dae3078a950c210da650786a702a21a921b3c47106990d8e2d5856886c312ec256435d93aa0b4c0b9813303210d1637186e7144d0d0e4318a2683633a840d88ea2864f205c19343418b9e176c307433f8dce1b8418b817303210cf6508880f05c627640b98729029a064219dc6091542182a19cc70f0e1a063219bc5b30bdd0cd6346895e864f20540c6432594261d5413c43238f32286218fca130eaa0a0218dc13703210c6650786a515621a8a18bc9cb13a6289a185c84b15a62112184c17d03210c1e0b5847303e50aee15d8a1484ef09dc5094305903a1c3c2d985688607206c0c64301869e29dc1a542ff8f7a255a17ec65b142d0bee50982b105010bc61408a1285db12ac50d42eb86220c340c54173908605cc42442e39422276439142e1834e)) (q (ReplayFast.packedGroup 6 0xd7e4ea868e812b0d7c0c7407b812a01ea338ca13055219c2351c6e103211a862c7884283a3327439f8c9e837b0c1c62a41b5837a06d40e8469f9ae21a766a38d5a8d37391c49b8e488cbf197c20c467b8cf62842347c2b507620b4c3c785850321192e0eb864a839f28640e78a77084d1a1e7138e3a8d0b1d040c846838f1e064232bc6570a0d1a066398c7a8cff32743a08c9e829b151c0a684ac8cfb27542698a188cf7161c424813d0a8d19e6426812b10851926324850c83ef19b44c181f702221b6a33bc50d0319192e0c6864b0a1919d66d88dc680f701ec28846739a0607b46824671833a09da17bc2f705bd19be15582768227140c08985048cbf25944b68a268cb70abc4aa4657954e1062329ce2b0c8f38fc72841d383a6063a322c5fd0b2e06c42cd81f106e208b2321c98709f5190639a81908c7f1a24345818c8c7b31ec648463b82fa212a18dc58f109205cc18d860e8c7322f42c785490c1118de2b781fa82ab0ff40aa85008c6b184c54e860c8c67185c2c2860e8c5b286c315c4bb09510ba62c581fa8513284c14482a304fd07b60f682e914290dbe448889f06dd189e0c18a268c4b0aa41414607826e04f429d46018a5e07321f8c8eb14360fc44708a18826b080c2c88608806700cc4ba8a0e824f049c09a860e82f314240bc83fc828f051c0c545ff924e24a40c845959362136a20bc4bb082e136a2c9c2e505bd15fe50d84bb085d0d861b08a1a8afb059428a457987de0fb40c54417882e285a2bac8d711b206322b6c7cf11010b3644c83cb142906ce44d81b30e9e0b32234ce4b08d115a67118e3684cb38546f482648acf36fc6e945659b2a36ba2b1cd951b5115866b68d8289e3350c6ab449b9a863572246c49b091912e66518cb68913328c65e425b98ee3232118cc77192506fe0df8c42842330ac62141f5985630f20eec1dd0b2a37020eec1dd0b2636aa0eec1dd0afa365a0eec1dd0af236120eec1dd0aea35ba0eec1dd097235620eec1dd03ea084412d8d0a83bb07746a241f5846207d42b68cce846308c42b48cb8846308c42b38ca4846308c42b28c8e846308c42b18c78867f1b8c372833e846308c42b08c66846308341188c52841b06fc1068c3e837f08140df8c2c805f003c006819300a20bac0174079832a030c041807886c7205c2b781950e16162c1b14399832a15fc1cc448793ee24ea242c9f710ed0f6e4fb879e84ab27d43fc40a387b6028a02fc3db00bd011e2788046837b06f412a41d1837a2edc0e88489179d08160de8205090a2ee21c3c387090d16662cc84868b3b0e1c2ce45fd8b3216722fdce451cad17e67218e568be3391472a45ef9c8639522f3ce1d1c61179670e8e2e8bbb377c13d45d59b6e37322e7cdb51b99172e6db8dca8b9336d46e545c79b16368a2e2cd8d1b45170e6b18d788b8335946bc45bf9aca35ea2d5c2531a9d125624a8d5083b7330c0ed45a9998a076a2d3cc9b195d169664c8cae8b47326c65845a198de320a005c00b18bd09565db8204837b09540de8b8e84ab2e2c5d142019d560802116cea90401082e7558eae83e33aa475740c18182311a005c0c1001631220e3c1f1185d03062d0820b04aa08b406081c717ed16860f88c328b3f07c461842019d5a08020d8ce9f0361121e74784868b3b3a3424344dd9d1613722cdce8909b90e1e73283868b33398c1c3449d9cc212722cbce5f093911a672e84688917396c234427b9be209ea138cdef04e10e066f68381091637ea1c0c3811c1116566d385939b2615f66c085799ad615d66aa84b983ba3502129cd1104a51256689825284a3343c12842259a1a0892246cd090421077612d848d092a341c0ee8d18892b1254693448d891a34d20edccd503b5081e669820683f333440fc449b999a07d212dc56d04b6126c66584b919b9126e24d8cea8adb32d42b4cca10acf322c2b2cc750ac7318c2b0cc4f046330ec106c1bf185108165e681d0837f12240df8231041a2fbc5e58204837f06fc60d4489976a12165c58b9e83972c7c0e54287963a072a100c2870402121475c420184023b02143c2870912121475b448984023afa1c3c3871cf212247374387870e3a0a24ec49d1cee1224736449d870e3a02234c4691cea12247354469870e39fa13dc27b091637fa13dc3811c1909c6138848b1bf909c61c08e0a84cb09942458df884cb0e04703425384a609940ee8d2084cb12546974253891a34f2128c25104a6077468f4253892a34b2128c48d1a750896112825103ba3472128c4951a5508962468d388423084411281dd1a35089624a8d288423123469b41db83b6084425c8ce48423126c679420784f6081c25c8ce2840f126c67841f984e207e425c8ce083f3126c67741f584ca07d425c8cde83eb126c67641f183e2094c0608bf3044907c60df8c1e83a307441288211040e2fc20e8c1bf1839072e0fc8469039607d40e881f10939157e46c86510e1214322aecde51bc615746f183cb1bc9157644c8a1487ef0fdc5084099832a026403c4147834e06640b2814688c71b84231455b832a020403c455988fe256a232ca0f0dca119205dc1950176026403c4557941e25ac32d86aa88bf064c22f4393834e0e4a208c411143515560d3819702ce051a004c00914010e36004838c8aa706541b1455193aa28644ec89db05ba) (q (ReplayFast.packedGroup 6 0x9c46eb877f070238ac3c1844a88cf119c50944958e7a1a3c24a88971b211a3e6dc83bf1b7512566d2881309c234fc0e38b890ec231cc6bf8c611b9e081436e8211037a31b46348c7f18f6325425b8c91197e329c1038cbb04a207e46a582251a8e35843d28809092a1f1c6a944959b9e204c270849709463a1c26a8d3f0ec231cc63081c71712081410881bd18d231ec6488ca7197607e41128d471ab636946bf86dd18da31fc64a84b7197e081c1288d4b0b4216940ed85ab1ac216fc1c185c90aba179c74c8d711b0e36646d68dc31bae0e043c18e2d0897285c70f8e271c8217ec2fe81b10dde0dc42cd872f0b2d07663b081a918c231cc2d088131afe125c74c8dcf09463a1c247844b1b72283c61281c70b5e2e244158a11190e16943fc868f178e284c65984ef08ce0a3414881db1cb22e7410286dd042206f46368c6918fe31ec64a84b7192232fc6538207197609440fc8495044a35344168d531abe16fc37f8d890b8a07643468a0e83b322cc4438479112e086c6c882630eba285c70f858f0ec61ca44038e3513c60762417c81311662202416c7c7116e2202347c0650d1d20ae2d7848f0042006440983e3043611e444388b2904b26f427f48218f8e1fba40bcdc31b4a36b240ac41d0ef614b2405cd6714fe35a22b3c56704c9202640988808d1f01ac10d40cd94261dcc066868e8a8f151c556854c900f36742e5855d0bca17bc2fe81b10dde0dc42cd85971ca238fc715877f04e2376c6e38da51b61200e3f4818d0f9a22023f1c5b30ade1c143f147fd8cb225ac1fe47f98432019c10f47f59422321c26787f39922329a3f8c5ab197e170c103838304a217246a5855d1abe17946ba85ef1b1217f46ce81b11b621bbc6e383711bb6166c13886538b2e1dfc32947a58efe09c46ed8dc71b62367437f8d888b6f16dc3d247ef91162a8c44040098eca00221f1c24707c51fb6426884b0b222a7c05c8249142102be20f80af084d053650886ab029a0c6a171ca110b1a1c3c17147e9901a20440c647e58f9a203444147e3902216340fd47df86ee1f76172830d05bd1f5e0d2800d062a00d43eb44b7995a12dc6438c908fb7082452882768fb3203c45984e08823275420847d78316101c28741cd8d1614ac0e6467f83a219fc0c84437886e2892191c68b08bd0be617c8322865f0cbc53a832c8fab23041a547d3859a221a3e4c77f1c551f1653a83a88f871b4c2ff8a190f8305a40e747bb8aee064221cc439125628623dbc16d0a291ed64ec89a68f6715c43bd818c875b28541d68a45074d1eae3d58a168f6328642928aaf0a451ebe50b89af11961eaa3d6c6d30006063a0f5c88703d610023d5c529155214023d4c7950a591e9e508823f149608ea3d2c89d11051e8e01d832c8d83285c0c685750d811e7e4ec89d50f3d1e8646589d5134d1e7e50c877d14211e6e50a879987520eb404282e503150ba62dc82e88dbb167c0608c5b18b21b7410844158c2e10523c9c60d153618423c8c89d1109026e10c809b04391e36173833282bb052c0ae85148f0b283c50b865912ea140a378ca0f0cb225ac281457f94361bc41fa857e8de3286c25d84ae8aff0a542bf464589760e921d5ca150756146a26bca1709ae39042fd872f0c891bb614386ec8bbb135c322459989ae16622aec55d0bb90996378855d04c911a626b84688917135c24543818aba0e022cfc2870b3d1236339848c844b19cc11242518ce609422d5c6730b55071e14381c6837f072c14381be81830a1c060420d850e072c1064205850e072c10241b5850e072c0da45a1801616822fec4d70bf90e1e26b83868b3b135c2ce449d89ae12722cbc4d70b2d179e37885e68bcb1bc42f242718aba09c213dc55d1bc209ea3c1c6f11c311dfe3788e1a8efb05a428a477794260aac1404773832e066c0c5477194321dbe0b5823e8b5b16b434b81cc8edb068c0d2818a8ed70edc655476981da14f40924763941e119429886e50ec51d9e404880b031914ce50785330ec72aa420c4761993a098c64f475986b200ec19847438ab2256c4c18a1884fb284c146827c8e7b2f2430f8bc68e73070c32c82208e6b232c2ff85088de715d4379818c8e63284c0ce82a904111cbe7288e5307be38d471d472d8f020642395ca0f0a561d3428147299c8e1b4c724472794260aac05f827e8e4b391c724892f12660b12391c1cb050e083418383bc8e43225c2da88828e3f233c27b471986aa0d5c512471185160bcc1a84701810e092411046ff89aa35d237ec1b10b360dc437744ad8a822adc25646f792de196a37ac92b08762862379ca17135e1dec1fe400b850e3094376800a8de3383c1f88e10850f2fac0e18bec8397283c0e58539050d1bbe75882008ddb071c06045898b7216240fd46eb88e2115a300c5bb0a86180236ec307184d1b56238841e8da724dc49a81908d8b06740cf89548d87275c46d89a6890306340e285bb0a860732239c48108e62572360c77907f91afe2dc85bb03191ab60c683c30cd60b5a07fc8cf134d03de07f80f70c111aae30781070c1118ee0ba863a8d53186c30e8a2687572a641d546a78c2e160c30745538b12154a352ca13033a1a3e15882768c97283c4b986590631188e0c681c50cba192a16fc2f505bd0f2e1e588a51429046608c81150bd918863118621144d) (ReplayFast.packedGroup 6 0x7e2246c7550919081e3aa82068b531d542d441db8eaa076a46ccab909ed235e21984f691ab284c1548276918f284c1468626918b284c277888c8fe31d5464085a3192a076c34087f08f6b203c3da48c389a6203c4d348bb9ac21bfa1dfc8d3077d1a0665584b7099e1a0245ac4331362086221cc4390dea063a446ca130e6229443384639876e329a293ce1f1c4d08f637a823c87b7044c1ed85048a3f18e43ae41b99432147c56a8526812b359c6b481b901290a96152888d0a191eee3dd8a14914b1b8c37382c4914300140c847ad8d4619640ea423d88721eb203bca11055608f403b823880ff01fc214489b86ca06b244cc58b0c111eee3dd82ba8e5b2854429872c911f17fc3c785248dab1b5450c488d943205b436a487d81ae0374344864f0cce19da43bc8d907251bbe04b86ee848b092c1228a2490eb204c1bb8a1511661fb242dc7cf10b5077e38581de90e71a3450748719422091c0b187a690df11c43a1435186a228fc1a6486d8b220a42435c96312f6257a434c7090e16063242fc20305b519ae335850c85bb0b7450c485b8b7613d216ec47d05b9215650b896b141d1d56664848f198d03063aa80c110823102060c0c118b121066258c4d14da30e233bc5750ced0fae1f5877c906f163c35542dd9432133416e48358f7a23244c1896912bd18ae50d82950c5514a650b8529157e1422419c18f07c6022c418c06500d2012c05c482b92ba2acc4a9427984f2284a414ca1511321462337c66f1425209e2de83031101205e4c48334902b284c146840707290d0e42d83428dbf260c351868d0dbd1fe650786e10caa1412050c21f0ff2028414547df943219b44c1851e8ecf023410c472d8f020eaa22fc0db08bd037e3b380de8d17285c4d785ff0d161ebc32a872c8eff087c110ca49044113d640788b31101117e157845e8983130427a47718f9a1f3c19c465b93060cd2313ca13072a295410445a792d6196a2d1c5a70b46327464f8c95191229c464345e78f9e2552141c28d050506260c486268bcb286c26d8abb09ed11e63de847884f709ec2f3422584f617920fcc1f904491d560608c5a8bcf1dfc2f342538efe38b2128c2510ce6094c6a8473584a23532379c2511a9509c66ee827088ff11fc4c18a1889a727a42698a10891f1d5450742df883a123a00ac01505bd037e06f88148d171cd450b45738de6285a174c7fb0ae60ba2004c987001119f64ec8a1113aa19f43b846018d16180238fc71f14351da60748768830b038c0c2443787da1f7a191c543064510c67238e49086210da3edc7db14251e1e0f68a070f0d08462cf8210900315c43fec58d06091fb644b85af110d0a461488a10895b12b450847a58e161c24376c7cf0f9a063236ec9d509ed1a3e50d84050951197650d84ef095119264d78a1a8b8b376c13845ad89a613da2aec8010b160b4a291c0530a1d125614782851449123e0c681c50cce1c0c1df448394361f3c0eb84f885bf15e416f446b919e26bc27b4467941e14ac37843bf8ca214321ddc8db14350a6e2a185ac85272864493878f0a450a46155829a84d7270427f42678f1e07dc0c842438cba192210ac28d0439076638387b4837b1ff450b418581ba035c38186ac81df225c14940d98192032c0c5406f883a10d2035c55d0bc90156507881300aa1f1c457888080ab204c02a88811165018e34784bd1429016670f806280ab284c0108019092e123c02a805900ca099c1fb861f00d622cc077854b0f2501ae509848f092e32cc02a8065184a204c135826704da0a4402c806b0fa2285c4b581d9038622cc4438897142a0de41bb80d9190e090c037818b0a1e14e418c40639b3636cc6e38ddb0fd90156251849710260764509848f0f9e1f34659848304ce06f46128291041e085450b896b038622cc44382cd112e224444f8a1501b23224643858f00aa201c0d3806f031a090c0318105074607b40c285030bc2175c2c4871d0c1d0ece4098d91112e22cc44341bd942613bc3de84d51aa634fc2338497196631cc6308483184a1bb424a8c6d18fe2e2439e828d173a08140e38211037a31a463d8c97096e32fc10382511a96357c6ba87610b42169c0ed85ab0b86204c6bf8d890b8a076410a87d11cb213ac2728e1f1d32373c2518e871166221c44b8a151b221a3c06c8d9d1b4a0ecc64385cb012e15745d885e50e4608c436e43b3841e0a1413380b9047a0efc1d983bb0b1e212c169871905f22864235834c8dbb329c65d86dc890732cc4598c251026123c4438483112e1e92403c813052a28544598897110d012e025806104391e0e6e183818f06375c1c047ed84e21dfc715844b0f060e0440b8dd68dbb07e41128d470db91e9650a8c8701b11cbe4978e4880d301a4036821c80cb0194035821c8ddf008400c8a1105560fda2fac5f3152217d2351c6e50d4512561838c5888f31f4438c833281b3036472c84ef14250366409880908f20b340ec81c308ce123c2518495173a225c448889f0bd617a406c8a13051a087424187c70f9a01b450883a303da285c4b581850a051216413882907f90f6e0b08190830b285c4b581a912960abc28583fd0b1a18ec0c289c713920f6c24288730fda0b4c17c81ee81b32e7403580d904391b7670f8d530dfe13546ad8d891ae236746c38db11b32371c6d68ddb1b86)))) (q (q (ReplayFast.packedGroup 6 0x15c3044a0785f21e5c1a64a05942213340b582388edf2844266876e8fe731ec3f981f89407084418389769403256443e49ff8c9e0ff2141c4ef017e0a0a4fec2f9108527ee0cc818a8507067415882829143329c103425f8e7e228412f49df8de6277a4fac20513e927e6034818e93ef35d428749f5842225da4f9c2df12a521f670f89031b62173c035887c93e3006c4be49e18b1e21224c9cd5309aa264a27dc8b113c21d7c27d42018cc2144a0d8c1b1040127be4248ac3108d17b607485ec93db1cd46af4137826e0daa116c05f02ad07c60f8822c8373286433681b893d72a1425449e9836a07d24f3c5850c29277e6af89db9aea240a4e4cda50ac5271e4948308938b270c30941cb9abe35d428785c90395270625d808d043912d626184b480b301ac02c41cb9ab6240c4ac8db1039526de024818a837328644f1879703712646026807090af31cc63d823113210dc6726837084b3215c425425784b2095c38c42a794220adc15348d991b239324b1ce47047a3922471c9d901fd21f66cc89628897094c22547d78ee21ed236bc53d0dad038e00988e281bf036c07180de8b8f038c386887c8b53004400787d684a316a412841db83b609422d5c5a90b55082e0ed85aa836306c410541f1836207c2287c50f0b8d24662878d9e9207143c6ce40c181822462103ccc1040d1cce62b873283bb002c0ee44818dda1202311c8690c451c0e4818a1a88bf034c22f4015802200521dfc703077d149e2b785268c871d9432142438d12090a0a9c1c302a507be17c81ee8c7318e43fa4099810202ea049c085013101f6049807c914726dc1c04825914620924b1cdc71b5a258a4decd5f1ae926ee11c8061047d12266538488936f370c4d9cda51b59148615a85ff0a4206422f6c0ed0bd91996459888686db163c50c89e30d4e183c35585ff06da1494332878f082926b62d985b5031920864578820934b19a42af4117882a045c09249a3877a08c247ec0f111f9224e44987bd11150f4e3de88b307a5246e45986bf110d1e0650c89e30f2a23743ef45f38b160daa290c78f0f0214822bbca1113c6163c3ae866d095913766b9891a897315dc2f94371870e122c0d884dd04160dc410042df8f9e1f3416f448d897212324d0c1c307f9267e3b48190933b1f1c4a9499784a638fa25cc9430971265669f8d5309aa15824c9cd5b12b126463fa83b7194d263e0d5818e8397371c6cc85c51b5a09ec3c181ca930b32fc103497d9c8e10e4724413590e204d24bbcc550e65254e4ab8ad712a525d620e81c512b51e361a9878c92c717146e187c90702112a4accd711235253e0fa83bc8eef284c05f877692972e7407c883a928b0ef463e4943877a096a49fc48b127713741b842d9838a0b6249bc25b11e924c66d689119ae217ce48d8d98800b17cc002867e8feb31f43fa46fd8f923a1c37e47f5990e1fd46488910925b36b43c1492b935e269a0fcccbb03f124961de8c7d192101f603e85108dfb38fc72885970df9016e2a5805a8c8f15dc48d45dd8bde1f2432385dc923f391c48a8e48923b22bc3e3888a89d302fc14684e8922f27044dd8a269207131425ac4b5095d158627885608db3040c36c49018e061c140c648fd81ca0ad42c28384812f025c0c7465f941e0d1432f46738ce6285a444c64f0dd91436333850c8fe3283c346896b0ff1052650c8a0f125219541b6814903a91eee45285328eab283c372853108311a7e0d386ec8aef354c69f84d50d3d0efe34a8667077d0ffe15a857707fd1cb624e86fc8ce725ac34546138e5a1eea2f9cc9d04be327a2f6c4150ed214f408bca9d0c25041e08381170dad0cae47e832b0be5012601880488b37041c2f64553922e2862293c7050aa5135e2cd8370850f16bc459888884cb1fec45987ec83bb240448187f08397240c129852709ad01664818058836f24040db8c610eaa099433981cb050e07746e9444b9206112a391cc61036e1c8a2eec9030bb9158648085608b8f24042e3438392020e0a0dfc1b7037d08360db820c836b06dc0da43bd98c20ef22d0cc610b41002e630800b18de32120d8c90303610dc64818370923724046c3491998c231b2399cc6118d1143e4808d888093012428746419432198c494836c87971ccc320432b87960caa48bc9e30fbd1bf6481859d0df9245621c81a90da504d650881631422091c1fd81350475051609f814507f924466548c7304b522d645a890d935e023450a48b7916e1f1c4424489891207e2482c96b12b5202e4058d529207240c50c8e9913ca3a6a481ce9909a63a6a480cd7d102635fa25bcc97096d23fe0b684d31222073a47ec5f3152617da12fc26304be063a3b5ca11191232543b548d99c76370c46c48fb86b20d4247cc7c91c7d23de346895a91eb12e424648f38a72283a478cc73076e31ec3f948b994321e3c3d8817d0761190e45c864291df211c56888448a5b06343f4852c91db11dc1878346907706dc5d8873d041909061f18240840b08140db463998fa324431c47bf8de6357a329c5c50ca5096614582590e310816102873c8c031efc3004625833a18923d9c2b5107620fc35543ab942a0eac3d983fe91d7283c29c853291c715e42aa436d86da2b1428e48e183f2329c65d48d98702389a1f2c8d909f104a609483e491bf19b449041f98eaa) (ReplayFast.packedGroup 6 0xf1e1e384c08383039c44b87cf0382221a46fc98311bd2af64028897110d28be448888693271f4418789528f6f1fec55e8a148dff28bc50d448b9aa61cd46af85bf0dfe0e0c4818db10baa01ac2f78dc70b8a1f2471f8e510b2e0e1c0f8893b0916393471d8e270702370c4c98dac8db71b6c2ab87b6957b203c409862c8ddf1bbc5084abb8b1e22cc0b94ab991661a82505c81114152aa650d84cd06fd1c465548a18809f0a2c23e804f0e212ade14582f3069902e650a80690116019c05c405383fe014a552c35315492ad650a808d097629aa559caa11b3226f634d8a58915b25ec4b0895a812b354c04a89bc8c1f1874456860e95571404555850a9327351c4c94883910a2b4444146af8cb21aba558c7bd12d22552557c7e9110d2a6654c8a1a9327264c6cc403f8af200fc502415f848e057a524ca491b752ab61a9835910652aa64c186408b6f1ef42db479f9026208234fc813052a1a7c44144af89a61e7c2574aa7901e1992195ca61065518fe20382788a1b18fc2864aa585ce0cc24aec02100460c3c14582f308e20d42325ca0f0a6e192a150c53d0dca0a8246ec4d3095d206e06081c71849148e06280350a450b562c789e305a90f0e40d82af07861f3c4aa481b91ba1f344ae43c3855e0f0c4ad43039036207418182af0bcd2a664678a988caf283c34686a30cad2a86271800303a525fe5078a170cb225ac54882af12fd224e3fd889295372a6c50d4a9f89a627641bf43cb83220f2c39f89c0953b02345254a9b8aea2a664d884fc952f075c50d4a9382da12b2514ca1b100a28a2485ce33121638d2548ca170cb225ac0bc4a8f94220ce44ec814c951b16442c7823a8e231c440c74a8b930607a2517c9d50dba2ae427c49c9870227246e240f78b1e03da3bbca13145e29a43bb492b93b224aa4f5ca1b13d610ba495c7ff119e24aa544c68d14750ade15b805703e5298647985f694bf0c0c50d49e5840a253a380c28d0e011c8e3918a0e89a7134c4f28a18825704f409585408a37285407280f1056a1ffc28d48f78b5e22cc1b547f78182071c612453986b61fda022ca0f0a720112291c0110a45029650c8a1102c61e9c05281ce8cd7035c33548e3901e238a466ca61142d20964c488f68f5323343d444b5896a286a253c3ef0ef90dfe50d837f094d13f650d84fd15a6136a2a3c547142102ee1bc80ba8fd71f4452f4589903a16223a9c8c10fd51d063a9882484bf1d0412f40e3801e038a0e9c1d31b71280e5018a0e8dbb1b7450d4637903a18da2b5c5ff03221e3c3d8434f8ad60d3a138c2711b86371425e8d910ac525c64b889ab14f129ae5358a14950b232c36e46a193c61a82541c1ab09c529fe32a81d494fb11fc4ad49099212210a53dc6b50a6521364ea884c94f31d4c27f4a77891e09fa396c1c30ca2087a214ce4d1d0a1cb2212ca190852298c2124a759b721e0a539c48f0e6129c60f683a483a736ec03181d2911f03d40768a191306223a537c415032216143084a6d80d21032535c2e507492976507874d0de107fe0c781ff03a9260652e8a1890572604464882a92ab25544ab4a6792d6283a120c241142102ee04180ba94cb22bc4ea8797101e19e2019c9730065298632c89b10a11014e0c5877300a607ca52fc2f90fce0d1a52ec2f305b9296e408882094b336cc2ea806b0bde17f40d884d70b2e394471f87c90b8a295e4d98dc885a3193c16848318016322464086390b461dac10381f90b561bcc6a385c310612956460880f0fdd294e4b48434949f25dc1838a0e929f30e45078c25060e253a03fc07f083d1d9e14684bb0ecd29366dd8db90e8e1d3c5244a4b8976026a506c849141a211a524c85d10ca289a3e0ca19099a1f0251dc8c914751ea63bc87a88b131c3c2c44a4789de284a2b4c4bd1b2111a62b4846885df0d441a5804d00a2063c177818a948b230442142d591660b52521c87108592906438806d831e0a2c179835080cf019c0364a3f936215d44d34a2d945a286a17fc2ff12ab2b6c4aa49ff942e1f3c376841d13fd28ee4c1895a8f8b062c17585238ee6148a1d3ca150f8a0e9a036ca1500da1f1451d4a3d98f61dac64b86808f231ef43c841b9943226340dc4a3b80da019c1d3490583762412332c5af0cc916064b58954869f16040fd4349869229f41a74a3994360c0c26d4a37801a0a54042851093c322cc4f04a35860e283a519ca11031605a411f442b9436203c21543d3913a203c1e94217842e189a518ca1b09de18b2517ca13051a1c9a49bcc73142232241db8936858722cc16184cd1422163c50e44e98eda13a2516c4cd05d928a650d89af145128ae29b8418945315d426d466b859219aa3f5c2f90fd60d1a511c4150be9131e263823e84bb285c4b588c904b920964b88824944315c42fa4a1f9b7221f212bc35306b2095a50ec6ab0635097650b86551252113a12bc25d04ad283617c840094031b94283477b8ef606f24fdc2f3031d25fe1ed8508810f0f8c043818e815b02d4056404f809e0d2a45dca17084325ac46783fc815b02b42104831870622ec6ad8a008823286c3ff841088d725fc513426188d6286a127c24f0e3106860d089fa84bb098412e818e896b0f9c25a472f8e5e391a0b7c73f0a8102c605680b10699021e0438830829f053c0b785409417162c4214a098a96)) (q (ReplayFast.packedGroup 6 0x10c509802500d213546a98d3f1966206c00580d1173a08142d88c25140632042d1820b0b86220c44b8d910706253c63e84b7130a1bcc6af8d751b9e20bc50c8a1b097636941f7815d1c6a3a1c32e8e5910f905665088c890ed6133455481690c7226142778273047e07e43798e59049220c404a890281ab119c054c41d0b0102862eb8614811f220c44388110dd901a62d885b715a21e42029c7bd1105010e5098a19004a286c25d83ef034e16c44c487c7115e1e7c52d865d10061a5c4a98a16807b1d6c3b28a2680531ef452940259426286450d8025086e0362012c2651b22373c4598a1b1036002c0688b9d040a167c5d8873d037e293c64085a30b6238d450c8e8719661e4469f820b004a0fc41f38e59142e387c1ee8d5309aa170c1c180290eba163c0fe86ab0d4e150c3948ab318e628f44c286f31abe35d44818a591b32191c0fc8857141e2794346896b157d00a62d88a1b14320f9c1ee88b30f2209946c88dcf01a22e74102859f17621cf40df8a4f142626f46598c890c7207e469f8a1b103632043b589850de6286470f8a1707ce396400585a3041638d47438d5309aa357c2e18d750706240c3238d9914b2391c72486f51b4a20c2012ca1b1036002c0688b9d040a167c5d8873d037e293c64085a3196616c445987911a7e082c1328d911b9e12ec5098a19007a010c409879f06ee0a543e98da51aa600a401284d50b860e0c02982651b22286c40d800b01a22e74102859f17621cf40df8a4f1902168c65985b111661e4469f820b0f3e354c26a85c3070620bc6e78a131c6a2864743875d0b1e1aac3538069190e2aa42778e59011e1f8c16f8a16811f31cc51e89850de6357c6ba8903142e1ca470f8a591b32191c0fc88570e463092034c5b1105e01a43f182df142d01a62d880d1173a08142cf8bb10e7a06fc52788b31b9e09946c887911436204c3e9879f1aa61d7435380d5193a206c0058c810b4632cc69f820b09aa170c1c18c950d0226143798d5f1aea240c6d28db10baa12ec5098e8718e631ec6488ca703f2191c6cc8dad14ae171413d8069153e13bc1368e59043a112c1be8a7480d316c40688b9d040a167c5d8873d037e293c4598dcf04ca36443c88a1b10261f4c3cf8d530eba1a9c06a858f0d561354332889f112220bc3e68da50976284c71a8a1910363a1c659864306362aec42181ab03de1e7412a853900d22aa4277826d1cb2087455683ca80d319840a7854102b20f3c4bd81af10a9014e5088c890ed61334554898509de09b413986f31cb20fec6af8d7500d213546a98d3f1966286c40d8b9d040a167c5d8873d037e293c640876b130a1bcc6af8d75143228442668a1307f62aa42778e59191209946c8800b0b46082c2e183831b9e38d47438a1710fa191c0fc8639141e279434683e10cb211f43b7898102d6092402940699b4a3a1c4788aad03f20cc4323837b143d00f62d888b30f2234fc1328d911b9e03445ce82050b3e2ec439e81bf149e286c25d8a131c6a286440d8e87196612ac516865d0952134c5088c871cb209b46d2875d0a3e163c0fe86ab1aa623dc2a184d500d2065401e8803074e199c2568541043a1cfc2718415078a21140ba8e491c3e0772034c2651b22286c40d800b01a22e74102859f17621cf40df8a4f1902168c65985b111661e4469f820b143212ec5098a2d1422147c6a984d50b860e0c6438c950d0226143798d5f1aea240c2558da51b6217542c788f70c3e1f740fe85430a961d7435386ab095209cc136865d1cb2134c6e78e351d0e0bac0c5802500d21f4c3f48667095a150404782050b3e06fc52788570e463092047c1f90c8e36646d68a570b8a09ec22583811b8636e4271839114d501a626a8a1b142612ec2558da50952139432e8e59145a321c50884c30992364440d8e87196601a404583cb05161c6412b8a17059e294404780a080d3135450d8da50986132469f8d910976206c7438cb307520e940598a171c3e2944394821d149601a40ee8257031e36ec1978071076a02a255fc6d112b52ace3f183bf10050f764c487c7105a296c1ee81c5901a07124deca11142e0f9c1f88b9d141e2794346896b055228144ad85910da21b3c304487d9c3e285c4818d9910fa26f45504aaf8d362a8206ac58f0eba1aac71a8a19155e135450d8da51a7e206c7438cb3142613bc27284eb1cb2095c198837b142e387c06a4aaf95522a7c0b7c75d0d5605bc18d4a6b8e7e08721e5cd3f0662285c70f839701ab1ca46dc81dc81a3286c25d8a13018a0354068826514d6284c50c80c5143612ec06180bf0af216c40d383cb04e62acc459858f03fa23dc2a185df155d2ace50884cd02d228b411c88130b222aca535c29514d6101a559c6650bbe23da1e5ca13018a030c50d81a70b7a15e405f8aa906fe1edc50884d307962acc039876682df19840b74ab38eba134c2668ac094a3163c52848319a7e387c50b8d530c8e2acc4184a51899a134c45981fd0a861d7425683bf157d0f2e2de8a11142602fc52887db0586080c2c78abb01d203c433083cb0a812b06459858f03fa12b42a18abf8cc21fa4161436788e20d9c20083510a9607f63ae81fc8f4722cc3ae858f082a14f430a42c38eba0b0a396ca191192260c28e42218386088439644c18f460f8a063c5ff124102a605480c71449) (q (ReplayFast.packedGroup 6 0x282a293c7b9101a1ea2286c80f06f634fc3de889d0a9d0bb62d182ec83b726140ed42ed85da076a22fc7cb08bd13c60da859e88bf151422f437b86f6284a1beca1119120edc02a411f823e0224070437b984a071c060800b0a1a32cc105855509e215c42d18a0318fe06d46398bb10a5a0dec50783670b5e06d45d881970376166c2d287cd0f9e240450788b306fa204c2938265156a0f2450a4527901e286a1bec7ed0a4e28543568a19086e0df22d2c773032a0264409880706f9166e45988850bd2166a1bec37d1435166e3788a168ae33224508800b076e16922aac00b1902168a296ccb30a5a082a29cc53d0dbd14b605f84f105560a02286ca0f184a071c28680c100160c4400685a319020d9c2918a128a1b32cc10544f1990e284400585a50b46133c6398c7e89bb1bb44af44d9802628da256c1030b3512ae55a818a88f7259426c446988d224ea225ca1b052a18b20adc74b0a75052e0a5815b07ea14521dac0410a0505861da8a1a82a305440b0844e88870634326850c883712ec20544138ff62472205ca4707ce12c2204c4ef09d10f5e4ac84dd101613c20e4c3d708f607221c7c38f14290b7650c82f505b90f8645981fc87bb22a4517439f9436161c1a188ef09a6273c162839f10261fec21784bb142906be49181ae879f285c32787ab0ef206321e5c08d08150f064ec833909f108f6247827e81270324049417f89a627541bf40e981da03940748183120e05fc11e8938849b1cfc1268a1080730aac23883d709a200e21deca0f12d607521dac3e715510ece6a984d50b850e4650884cd08110e3e1e48ab486f70dec612437d8ee22764241437b940608145ce85eb036a2ec42478aa704ca199450d8a151026283c3a68a13011a12ec05f8a9d042a28541e48067074a0b9c206436798720c1c0df42ed947a2612167c77311a90b0e3fd8813142a12ec2178a8705d909ce00c8021106509a64f2825a84ab1f4442a84430869074e54181d28447283c295853283ff29246dc41f58b7e17044058d5e83e7005417b8a191192154a0eec05708ee0d1a0e8c20503e9072e2c788bd0c2906fe620897682eb2aac50b416f912e16cc51041678e2a1c5c0fd415987e20f9c3d84129811a08744e088d681f70a8c1568a2481ef26243e3895681ab1bb40d384370315034606d875d090222cc07b40af8f161dd42964095913e220a034c98913390166372851680ab3254655404f92de28aa021c96b0dc20752012c0431aa6284c50c8025143612ec0078da507de069c6e780d1173a08142d8881b00163a1c65980691a7e13545078c250d1a280c64085a30416170c0278197034601cc1348275129e39644f5837f155231f43fa84d3142212dc0fc89850e6a351c0ee822304321f8c39b86ed0d3e202444b8891113e22c46c881cb1b7236ec432883d068a151c3898254809f16c45098a19004a010c50d84bb001e283c34683ef034e057406a87d10f9e1bb43f4804f1cb213bc25a89410afe11c422b8aa90992116422d8a110fc6163402a8a110992283c1f781bf0a2a070c10781d50c4e1b841614055825207540e18515043e106c142871906cd013e01281a71432286c25d80d50f9e1fa437687d107de0574021806909aa354c69f8cb31036002c0688b9d040a16c46128a031902168c10585c300b21f8c2c68c73147a26143798d5f1aea143c0b78043004a03440d380d50dda01643f1858d0f9e1fa43e88a0f0d1a0c1c5098a1b09d6139450c84bb00d213546a98d3f1966206c0058b9d040a30945018c810b46082c2e18c73147a26143798d5f1aea143c63d83ef02ba283c6d28dcf0b6238d47438a171c3e25ac02784d3099a321c6488055040a30945018857194e253c1de8c9d08fa20ec12b88b302b101560fc8647123221f46d88d910baa12f444b80ef0e8215c40358dc70bea17143e48e3f0bf617f40d884d70b2e39447238e490d361c9449a862f02e9013e509827309aa354c69f8cb31436206c0058205184a280c64085a30416170c6398a3d130a1bcc6af8d750a1e28646d283ef0b6212ac02a80950c8e07e442b894f077a059c2aa847d009e20ec0e180af01f607fc0f9416f93d60dfc5548c87059e32740e8876105860a2c313816f041e1452167c205140631ec6488da51b9e38d47438ca703f2191c43e83b284ab075442a41dd86fa0e3c6dc8d91039504a626484d308e2284c27786e50dc20b0c4ae8627050a125438c83c107aa283421683c5025106fe12b816f89a6104c20d840106a205ba0bac629032105664fe8350812b373c71a8e8710fa0eca02cca131436286401283ef02ba010c03484d51aa634fc659881b001603445ce8205184a280c64085a30416170c507868d060e36946e78e87142232243b584cd155205a43be8985142e387c139823f0472070c379896b0492084c4a581d5012a23c41de86e10a1e07e449b8aa10c8e26542e4891900b103565098a1b143200941f7815d008601a426a8d531a7e32cc40d800b01a22e7410285b1184a280c64085a30416170c6d28dcf1c6a3a1c44188971b220e0c06a8a0f0d1a284c50d83ef0aaa285c0e1896b03aa1af44a98a31101222ca06ac94f02b203445ce8205142628640128043143601a46128a03141e1a341f78cb3129e05d432381f90fea215c55487e30e9a285c27780d482eb) (ReplayFast.packedGroup 6 0x17bc6dc865280cb36ec33a85c50f9214fc0d880b90b2e394447c8e3312161bd4041806482cf059c2c8858b00f20f0c0ba89470fdd05d64648a0f0b021bb40d384aa82cf00fc507819b118a23240cb87cd0fa205d415786910d7e0eb40f6816703790eb650a83c905850e1669f81110df90cee0e38a150d021eac2554175941e25ac464817512b5065e4b58a13055222cc0cb88810b7a0a0217fc19b141e25ac01f8a13118a0aa43ed819f147505d650a8ab10792283c4b588c911660e14178808982ea07b43ac808885e3241c4844089941e25ac32c88c9142a1424032843301120eb41dc898f05bb283c4b5886510ba11ac1e242a7919222cc3de8ab10a4e1bdc34885b9054d0b5650b803f141e061413a819b118a23243f187f6854f138417f86930fd109d640682d4833700fc2bb4197833a067c4aa40d58b5e1e4201fca1301aa286423d8a1105520b743b7819704ea031401f8407042615f20cbca1308f628441548197051a0bc20cbca1301aa11ec50c8a11055228142c882dd09de285c50788b3032e066c3b982a7032a1c143e7841d120a1b3c368833a8e0b067c507896b0cb21cac054447b88f6204450b82df142611ec4068a0f01aa13bc40882af142e25ac32c872b015111ee38287e30f9a285c50782af08f51c1645987ee8b7716ec2b6447b8cca17a452e40d584ca284c23d8a13142a20e41bc83770ee6286406a8a9f07de205206aca13142a20e41bc83770ee61f6c154858f1432204c158820311660c4406a828d142503561ca85bd029a1c1406a880888f7284415482dd08f6101c13e4839942e285450c8645097627aa405c49d101520ce35f84e09063247c0e988d8905f387c343480b889e202a21dce1f087520ae3e3882a8fe725f409d84308e9f216c0eb447b9426065c3ed426b912a1d3c13542ff92de1ef417f446b941e1964464811312b611ec3a3874f08d50a9e50c8a11054e1fca3fbc6ed0b4d1a6e34680688877369471a8dad0bfa171447c85f90fee0e0671a8a191ca2394c7238e490d3638ec21d83808dfb191c37e45f18be206c2350c7970d41206e05c81b08dfb366437e47f78a7e1fda405c0b903e11bf62e78dad00d617f437e4807836a309237ec5ef0b8a1bf22eec5c90cea01ac2ee47f783e2165c05c46538a7e19d40d8865301711df6713877c8be3165c26b425384a617c23e4c7c90be11df63e48e408bfb36cc6e445cf9b62173a2d1cdb11b9115562aa85a28017002c2d145a18b42168a2cece850bf9135e74284d68a7f3a1c2fe444f9d0e167205cce8709ad024604881fa80cb113c29f404b8096019405c46458e0e1df231bc5b30c6d0b0e3228a1481af203c16140d181a6035c0684231842208c2188c00d06210c5606e831484230814108404f809e283a37cc3830b950b7650c83ed05b907fe27186f903fd1d163a2853a8feb22cc44c42a7942205ac15347f3943215e416e818a8f171634421453f8f161422255ca1507920a5425541cb8a7e18640e5472f8e5e1c5c0f187f2849f093c14543d991a20f6215fc72f0e2e289a051c0a3057d1fce7238e490e5e1ca449986208bbb171474385dc8deb10dc37a41af92f225840d747ed85f20c2a3eec3f1119e0dfa3e5c5ff11bd1ee61eb8d988e6f322439b8a108f5706d41028bb101762e72217c42f0a111ea64a286508f3b36444ed45d592b217523c5c175086629c20ffc1ff09c51df64d888e28b7f27b43a041119a8e16fa081c111020610623bcc0af03211cde4a287368df725144d141ff8df607fa31ccc7b0c7117d64dc85088b7f16fc2fa477589aa277a33eca1107c619f23b2c7ff134d12365088c89076e12321c0c3811c4d1d0626a89da8e7f0edc3f9473799221cd61db88e08e6731cc36f4645811a19122d2cd470b491c962d787d88d4322f4350449b9a92126a391c20304ed16562ca8a1a80fb032403e424194260bc4534827e812f284404b82408e2f391c4998e488e2b08141b38c26821b04341a34713860e27a44a1462d987218b22fac9db0bea202c6ad40df9072037a37ac31103151bce2478394850f227414346f18cb2285a102c20512ee1ccc42081d0885f10cc4d8842e8997134c2668524898b131426587188dbf268c47081f90db30edc32e438187022a846e146ad984a06d2353ca1908e2109212cc58504b11a7e4598a088d2f283c37286d90a65137e26f86a28d0315c43b5466b943613bc5544667899a106a325c74d0c9519860e889428a270934289465d990e250a328ca1119120edc31ccc91114106d60da89770e6621044f4462d89e231043998367184e27a22fdca0f184a0c1c4fa42ed8b420bb20edc5550ae2168c3b581da8beb35dc48145d59aee2462287cd770a1d17066ba891883eb1cd40fa45bf8e6a35822dbc6f303e916963798d60840f32a410341f9995207e22cfc7f718fd166e3fb8c8080171fdc00540c1818231fa2b8c0c119011556060800a84631c8c118425b8e46096a108c72318f9081610282108a5308142cf41b5836a0842057c0af03190b3e1678a1287830f0450d44439202110a161c2c314350f3e1e785288a9f27bc506414b8332052a110c6510441148e5428a1a84e7007c139415f82be28421f2c9d511b90c461888522862b1c3433540cb87ca286a024c0cb062a0694024454592da227c53c452d9166))))) (q (q (q (ReplayFast.packedGroup 6 0x285c509806989de296c41081c500d1024e1bc8092873339441cc40df942a1fec44b88cf135e200447187d70e1a1fbc390818d01be0eaa15dc3ff14290a7650a826483cf1d3444b81e6852318bc28b4223943626a44e584f6841715bc31b829d10d907fe346896b14e616c43f8875514dd07f63a6869283cf28542bd81e70eaa0aea00fc019003d074e23e8550833f07fc507419b8a961d4a085c54303f9013e0278264820b283c3a68466809f283c50b8b9d0a520f0463980c10db20edc37a84d51aa6387c6e78d91196638d42fd8a3d05da31ec4c285c30706088c6448c9111c216fc02786471b32042c70f8dcf1b221bd46a984d5078231cc5ce8529018232cc2fd82ed0b860e0c51e89850db20edc63d8a170446322464888e10b7e172c0358e35009e191c6cc85f10b8a1a3450d88cf143225ac437820b0336284c01c895d061e0aac50d880f116604144ae830f11f2284c0018019003610b41ea81011b4a09046d6848f051e0a143f8843109c6067a082c6df07c6134c08282908337286c40787ef1165042e72c819a820b164408581050fd6210a027c68d1436233c40781d30f7a013c43587ef11520b1418b89a909ed088e346896b1436233c40789d90bca171c27989a913561c3c38e871b0ee213743f7897b058a22943a5853b04461fc43b186290ef1066e6d2819a8783286c4078a1713621c7c54c870b0e121bb44e989cb0782283a36fc6ef14810f0640787ef115226c43a6865912d61a342a283450a09082e5078d910dea32cc50d87251762201c40788b30b5e221c44f889109ea387c50b86d91b9e216c3e683c10dbe322463983b718f6324447086471b3238d45ce8bb1100e354c69f85290d0226143df87410be2171447c84d50ae2155410585c30706172c035868d12d622cc50d8009060e16bc612883b091a26542fe8e271c7600fc38b872f068a17cc44481d48deb0bfc50d43c18782286a36fca1b10d20d8c54d46d9942e286c50889d9101e13cc3b887ef1165016629e805886e3283c34685af1166203c4ec875d157617b42ca83710635137e37186e709bd1a4e37285310d5d119e34984668d9f0efc20e80ae8d8b1da43944685919e00a212dcb9d17621cf412d45698222172c6cc8684887717c42e585c504f610ea279ca1b09e613e228cca1b119e13e224ac28f09290f064ec83c1067213ce56c84f283a7229c4b8419b9b5a172c2f8806b0b8a23e42fc81d303350c9e193818c80b318641ad80588987084464843b18d2a26921b2c7830ad217f20bbca1506ca14620b8c17702e20ec2158c2b10ee609da259c4b30986102a28cc9170a311a962f885c48b6316c4338464b8c96283a19bc56f066d18ce44e87bd0c66220a342c6751b5a171413d86528cc315e455446538f06265c2fc853f036202e42cb8e1f03a518ce2d9806e8bfb15944e445f1936617f22e5cda50b9d169e61c81d0849b09343424595916618ca2bec3f307ea15f2193c339064e0d3a2bec76d0a73284c06c866e862b193c18a452f8e1e03fa293c48f0c4d131e50980d90d490c563488314892b0914263849487870a141e1430d85ea0c341a644fd85d626da270cab7031d12ae40789d913c1056e39d815a89071dc4241449798e630941028c7b041a125a24fc66d0eba14e224bcc730dbe28d206ac8b301a911ee47987c488e7284c27786a488d7284464483b7012e122222ac0c10aa910a62c2836a87870a3c38c404f8d1a1d2c371804e812f30e41e1401f94220aac00f80210dde298c04b442189aa27da1ffc3ff0321081e45086d9040d0f0e5078c25060e19821b8c6a306e10ee64678328875b0ddc1bc876c83af075c1e043999062202a01fce51007d07fe27181ff06e319541de41d39ca20f7c1c04033941e138c0e980330ff10cee4c488cf0f8e0cd64b58334865325ac346895a85bb171c16e4311868a0ef217fc80f10410b761cc818c85ab14a438a419f8f06032a06dc59b0ed5032e7288e271c7600fe3e48428805b00fc50d8a17136200b41f884fd007e286c065870b0e121bb2065c0cb141e285c4b5802d07e2284c36282a9007e286c4d884fd0e16067c3ed80db08a201ba0cfc3f10e161f6c22885a6819700fc50d8a17136200b41f88a110e0e13f2016c03f04a600fc50d880f143200fc50d8a171362283c32c88bb03da233c4b58509033e284c06585950bca134c385870914220aa40b587db13761bb4239842708721a3421a8335005a115422086bd0846141c29786c0855f233c2c0425584aa0ca20bac58b02e900264e98008854f07b450b8659136210820cfca13033e0674507803f1436285c4678a990f4a1602129ca1b101e236c37f421393b21e2a0efc6bf09e9066e2ce85f0832f135c0d841758b72077a0b3c8f91ca2165c2e5878300d6389c1298e3b06e105964598836811325ac544408383c60642032ce590b2d00fe1328a1705aa284c0cd82a9142a0bfc188803f093e125c1bb8379052a1dcc0b2857d042608fa01fc03f14262854507819b118a0c444b588b302ce364401f8a13142a283c0cd88c5054e34fc1bd882b1aa613542e1838307920c44464896b1b9e387c32c83df05aa39646128da519662044407880d055e1fdc1e185a7034e1f4419d89850f7e276c2e7806b00ca28541e48e1f141e25ac464808907be3964494890b05ba) (ReplayFast.packedGroup 6 0x6a40c8806f015e16cc38783d10ffa025403385e10f7501fe06c818b00a200bc1908301069a230452a82f904261bb2038c2630a8d01be50785b508cd01561e283a6809b013400c8645142d013600c804f053a285c25d88cf101e00c443988ad141e16042e387710f9a1f5c3768067135a26ac2c687fd01220f741a28a270eae1d2c29985570ba6056c10d401b83461db406c84d8800f285c0038a0f0e9a013c5098019148e286446789b1020a25ac32c86450d1a0ca421a83bd0f9a1acc434820b0ced001e0278019148e285c4678a0f0d1a0ca42c087cd00aa001c4d688770c9e01ba003c019009e285c52388cf1432006c0268a111426203c02a8067003e1284507868d0b021f4424c80a512d61d0c520801d085a0f544608da509aa354c0148d3f173a14a4639845501820df42d585c30bf631ec32887bf13ee000c6448c910652261c45683b71b9e13ac2728e591c6a0f7455e88871b22227c4ed819f0cea17145138cb3000e238421886471b3236b470f816680df1acc1de40679352272c4d3405580362864509804d003e00640278a47142e233c2508a0f0d1a16043e88499014a25ac3a18a41003a10b4460828b06a20be43e6880f133626644218679023a1fdc09f83bd02f21a8a026c019009e291c50b88cf093212842518491053a283c34685c712d60ca445685810e860c0c4c387d10ee21f3437689ad009a283c2e387cd135a1bb43b8868d119e06ac03f82f913b21f5c495858d1086211c4d589a901220b141d3874b0ec60f12026c04d0fae24ac1ee808b00ce26ac4d4804b04360d142478556809b006c00c8a19051601b41a8801d13b2163417c8a45085900c64c384fa80370bfc00cca1700320a740278a191426006c0378a11099a2aa40b087dd07de00c4507896b0d1a19644ad8a5d077a11fc47986e9009a2844266837906c10136330805105d62844155801f10e21b7c14582ef00e20d44075840f047100c614e8a19009e006c21b8a13003201bc5088aa907de036470f81611cb213343ee82ab1912373c26a8d531c6a2e742948c73003e21c41b083b70182115450785fb05160de440982951b4a01544b5868d14ee31ec175805112b61fc43b1865119220c0423f8aa104a2230402686df06a2170c01882f9081e1f1411c80970b22122442589ed08420ad42ee8d910e8101be00c8a13053a2864027843700de009450786590d1a0ef408287e305be1b3c35180a906f22a042c38a5d11e603cc3b681cc81e709dc3378217005e080c14a85790a2a12bc54940a9897627aa037ca0f060e1a345ce8529184a08142b8804f14260a7400c801b1b9e286421b84d51aa638d463984bb18f628f44f5837910263694659802505da26142e182b11872074439989ed084203cc31382770a4e0acc3f8876300de138c2e085c90cea171413d82651b2202a46cc8e591b5a0f9c1878471096a1e0c1bf8e1f0786265c71383510bf20e0471d84031016391c72640f39966283c183801914260a7450c804f086e12ec4f58379004a0ac4409876d1cb209946c880a980362e74612820518e631ec61c81d10e6613546a985290ae20bb42e18a3d130a27b421085bf0032373c0378d99087501be5ce820518e631ec0e887330c8e1ef4143404d9c8e247c1fc88fa8087227c4b384fe8037006414e804f143212ec3cf89ea8033285c0e284d51aa6013c50984ef015234fc5ce85290bf615c42aa8043141e07343b585ab0b8619644b5868d03aa1ba43a6831911e607f43f884e3184a28446448307053a286421b8dcf1cb213ac2728e351c3e00640ca816b187207443d489450f7e324400d84d51c6a2864026835900e204bc0968131086205bc6c8838313b6172c03585ef0a7e06c405c85971ca223e42e28da50ce9006e4fb891f1b4a172403585ef0a7e06c405c85971ca223e42e286750b82191c65987348033013c5098a19008613bc50781cd1422071432c896b0d1a0754374874d063223cc08284cd00de10743e887430dbe286400c801b003a01341ac842d00e203ca0b5c47d02d61dcc15b406f8e9a01bc4a941cd8d1a25ac3a683bf0fc627cc376806f80de16d429581cd0d721aba0e2ca13009e283c277869a81430efc3f182df11661d742d7858f1106200c2a180a1053502a602985b50781010e0278e3514322e742948c73142e030422a81c51aa613540548a1119120df426683b710e2284c2778e591b9e283c2fd868d18f60eac3288c911a7e09441d987bf13ee369465988e10c8e09946c885691542195402140a9838a013c50b8a1309de373c507868d075609946c88da51aa6135469f8b9d0a5231cc22a80c10bf628f42d585c30706285c65989850f7e276c2e58c7b184a0c1c72c8e35070a0a740128cb30d1a25ac72c8a19009e10dc71a847d01521f3c3e683ff032a1dcc17d848f0ec61fe427186750b8a09ec3298dad1b32191c23d8773193a001410780e309f911ee4708c91190e05ac15b86e90aae14cc071847a81531a3414e8a19009e10dc2c0895311a2234c35e86d1135a0ef40e681c30152038c0ca87c50ee60bec24788ea870b30e40e887330c8e15a40318e1f0709119e295838b03990ffe346896b031a25d432786bd07790f064b4863287570f64014805311a626b21c2c3ab13e20e12029c89d00a50eae69f8647070a2abc2b441c5809e)) (q (ReplayFast.packedGroup 6 0x15ec372853108ca12b408c85170c6203ac19b864d02ee1bb4458888a81d714c425681190521035632c83bc814b1dec50b4071812a03ac0cb406988c62a540f4404f81fa19ba003c04f00d2001c2778a12800f285c00382651b2202945ce85290e7a2ec4403857100e21dac659898503b601a450c804f07ce2844509866b05fe0ecc6a983d31a7e1efc26a89db184a083450783070e6e1a7404289110be2373c2e2827b0b5e13d43e68951129a2a9c44f8891101e22cc42d8009191238d40eb85ef01aa283c00488690de2019c18840d598e60edc2468da50ac2158c2fe8e1f132e1a1c726812d025e06c42348567036e36e46dd819f1872218429e81fe814b099450a4091941e25ac34687ac80d3285c0388a11009e02440038a1304ca285450c80a500d2059a052c4d51aa6035400382651b2202445ce85290e7a2ec4403857100e21dac6448a110aaa283c612864b12d60c1c346874d0cb208342618d3f02261ea43f885ab0b6e138c0528cb30e6902963df89db1b9e02920b3ca0f0cb21a343a6896b0a0a1b9c02187f1116616bc26687dd12b6261c35c86b50c6a049435489b9152103560388a11009e024400388b30b5e286426683630e9e2a9c42d8803113e224450b87090d2a203c00483630b5e157c4568a3f00ce05b418b86a90e921d6c47b8635151a1ac43a240a58d3a05bc052409181222e7429480071762201c2b880710ed615546448c730c7a28441db88a104a2285c0278e35142632cc47081f502d601a406a8dcf04ca354c69f8d9109aa27b42df869d010a24442f885c504f6059c4ca88f504b630920b5ccb30122013c0388a11142e31cc50c84cd1912001c5ce8dcf04ca16bc4598a15004a1f74554836107da204c1bc83dd110e0b3c507889f113a09a44b5868d104a256c0b5898703ad02a6507896b030d02460038009142e2e742948bb1100e15c4038876b0aaa3224639863d14220edc45082511c6a373c55382ff04ca1a1444f88911aa60ecc6c88d3f09aa1efc4ed8091000e16bc5098aa71122227c40788b3009e01c45088a1714320aa4502859106d6185c2ed85d7141e25ac346833f0831024613484890d3a244404285f10b8a09ec0eb85ef196623d44ca85fd132e03ac04881b10152393470f868682d738d40388c89173a001c5d8880718e618f429485710ed628441db88a11aa634fc3df84d51b22276c2aa82510766122434e8085122217c42e2827b0bde23d44ca85fd132e03ac0b58e4d1c3e1a1a0ebc8b30b5e1cbc15f88f70eb6161436241c18bf201940e0415d8baa244404285f102b907166c88910808726fc0214039899a0d841bc803880e3285c003807106e1070605480910361061e50786a314fe06420b5c091015207c2050ce4d025901c6507804f014201c40038a1712d6163c47b861b0b5e1d7430780310d1a22cc50c84bb13d6204c332889f0682175c3fc865f139e2872042cda50109028650a826480e301c402784ef142501c650b80070eba013c50985af1b9e13545ce85290e7a2ec440385710aaa01a413280530bda00c46a98d911a7e01c42d585c3014231cc5078c25060e1a3410682311966081c24b869d02d624442f885c5014a138c0cf87f1030e15120b7c9110d49029634e89111b9e38d40b585f10df20292038cb9d0a521cf45d888070ae228f40388c73039a309a0b5c5af0b4a04442ea8d910d3a225c45b8d52814b09ec45180a482bb01ac2e2815c82cf17142fe80a5932e17e405281b1017220bc032415d91f21f2407980eb1035056e24a8a10826313bc50940598a620162097ce53070d01967298064825b394c24e40f39ca2113a075ce5100c902a672c893e814b396429f40959cb21672048ce590b31022e4fb85ce810b143c2e7407f8706173a03ec9f70b9101c610884b680df251425b405587ae366a026c9591b3501260eb8a1a8073198450d4009917e002200cc96d04d5001e0278a19009a015414e8019000e284c17f895d142200e41558471061e10dc1f384cd003e024c36f8a430eda01241ea84571466116422d824480ab285c00c8a19009a233c5098a0f12d61a3419485810bce1f3403789b10e9a1964434820b00aa1bb2037c019009e001c50c804d1422203c5098a0f0d1a233c4b58329130e16043e68cb30d0a34fc5ce85290bf615c42aa86810b561f442ac82ff1b9e39642668c891c6a31cc00f83b70dbe31ec001801d0ca232446d28a4311822384037804d14322844027829d000e006450982ff141e1a3446785810fa2133400f896b0ab21b7c00e8a43118221c4145835105f2000c40782ab086e266c4cc88430b2204741c886ed01b204fc53b87f106121422037c0550dda26b4047834f0382227c4b18d91033e387c2454055941e21dc32786b303a9013650b80190c8a2864027804d14260a7425d8019000e283c2e3830f07ce11c44b589d9101e10dc17f868d119e00c44ae806f1432013400c804f053a284c17f895d141e1a3425d85c7061e11c44b589d9101e06541bc80c9010a1364376841b096601f42c88a55099210b40d5809b091e0f0c3aa854f056a0152037c76d08ae149c3f8875500fe057403787710f9e1f343eb86ed00ce26b416e89ab0b1a02441ee8191068a05cc2ab88c1094e086c038842c80df283c34687550fe2233c17f85c7101e29543f7895f085a) (q (ReplayFast.packedGroup 6 0x28443228a16805b285c03b807b02ee00b450c8a0f0d1a03dc15384cd119e1a1432282af14fa1f443ac86de805b283c03b8a17119e25ac466807b0d1a179c15787cd10d226c401687650306006450c88c30652261c4568a910cb222cc17486770c4605b435986c70d9600cc31a860b10f6161441f8a8d0322079418b81ad022a195a019c621010500b603b8a17119e26c4548807b005a1a3415787cd0d0a06f43c38789090e07b44b588cd1c3e2ec471a8cb31b9e13546c886851a7e0cec6a983070c5a30e40ff8c2513d201bc4c287bf13b61a3415787d1142a0f243ac88cf12d6179c3e688690a1a170c1948987115a26c4407864501fe024434e8da5010a01ac69f8d530c5a036c4c287bf13b6024434e8911038a36b42e288f9014a018c52680e9006502963c18687038207f4418407b80ee05dc03d8a19142e191450884cd119e283c4b588cd136a02945488659003220141f388b310b60024434811f0eca0ba403382d711fe09c449786d312fe195c0f1874705960454160889a80f705dc50c8077142e233c507896b119a26c450a8437054e0f2418783e7101e076450884cd025e1d6406a81a503461db4203829500f5035650c817707ce00b4507868d142a1bc450b896b00ee26c44678a91119a203c0ec8a11099a0c3c15383c9025e1d6406a843709de1f6c10186f30b7a101c27a87c1129207c448a407b80f6041206ac3db022606a448a80d4836f0b2c282417780ee285c5078a990e121c2c37681b682eb276c0bb412191ce23a44a681de823f05d42b941058872035650c81cf0d4e058c4fd40bb8b9a0c62047ca1b017610142778409002e18aa028c0510b5101e65078c250e2501de1468cb3039a00b461c8c25038e283c18381bf0b361dac4c28a1700f21a6c6a9868d046e34fc3df88b309aa076c2e1896b046a38d46e7823d00f2285c507868d046e22cc34d896b0cb207345088a1b046a286426681e7004a0f243a6810514ba03542d785d90bd20ed437486650fca220c047811f10221f444698975154a21bc35c86b50c2a164403b812100d908f65d880910d3a1d342d782650eaa05ac6c887291c3e057211bc7bd07b200a4469826b0d7e204444187e1090108d603c8a170112283a0f9c7e9116616bc33288030bbe17ca0e6ca0f142e01e40e641f18dca1b5a0f3ca0f142a285c4e1868d12d6079a090c29f03e502466448a1101221cd2075c12103e501e650d84ef00f20fcc1fa8453102901e6507827b048634fc1bd8a1b09de32cc6e7802d18720c1c37880791422099c1bf8a191c66369426a8235176222cc075862d03fe1a343b589850b6e285c70f83df12d6232411b8d530f7e0a242de8c2513d21cdc34e85d5010a071403585c50bde23e407981f101720284343823d1b2224446d682870f050a26057827a847b1fec2428886846f23244b587c7102d08d618783c909de02fc05d82ab0e4e0a24337823d052e131434c876d05ca0ccc19880410f0901e613d8079004a02ba0f9c03b06b2264203cca1b04f613bc2bb837f142e08d411b87db034a068c187829500f21db417281f2850f07f4271425984b21a8a13dca1504c9079e50a87fb03cd09e648f83988487285c32541b393d207d20bbc085122217c40bb412f8fb216e45078601116606cc4078a17136219644b98575079e1b040bc87090d12090c51f812f032209c62c289d30e121a241c9865914320f9c15288ff05f224bc42583430e8e1b8c3ad8606825f04bc507426b916620ca057ca1b09de0a340578a3080a726b4029426794360f9c3354263943612ec4f54253976218b20cbc9d91575061610186aa825f14d450040eb8d1a260c03440af875a0e52048c62d1872283c612830713d22492021c0eb142e1f8c0038253033e283c0c286ed09de21cc01888c90086098c08280d5015e110c37186e701221e541cf40eb9422065c50a88970ff6283c075812e84c725ac00388c91306275440782e11362099c07f4197941e1a340cf800704a613bc13181610b5e285c46480d514ba065c479809304e20fcc1fa845304d61012138c6e3142e25ac02180071192094c0cf86f10b5e22cc27787b702fe221c1ee864306de17d41a2426b81b200ba131c0070b5e22cc4ea8263142d09a610185ec832f283c3788a170d1a0ef44b581fd000e260c02188b302d609a42ff8ac513ba27340cb834510260f72134c16b000e2324447809084cf1c2c26e4263800e0ec44d8880f0ada03fc385880280871d4402140eb941e1a343a6875512ca03aa122c76d04f108e650d85c713ae232c4b5868d1306196c26e8771103a146210bc75706dd032e71980ca842727441c642119c3e1a1a065c997142e387c1ef80ca841b232c4b5820d0d85083e51a81f4841b1c3c26e41f790e607da105c2a10bfd081e1f983f508a614e2005c59f001507fe356859a83f3225c3fd888683eb1bec39a865d03f107a63c7818683af17fc4f18a8b04ce237a026cda50099071633a85f1097a0712026c04d0be236b41384117800e260c4648641111e045a0dbc8b30fde0c8c3f4419f800e285c0448a0e832f285c265842e82ef01ac2e2811882df260c464832880e3285c70f83df0f921df4038416b8c2e10a20b3c49b0f7104be50a8007142e09744e2412d8b5e288a08cc8f90f9201c2075ca150ff6006444b874d0d1a) (ReplayFast.packedGroup 6 0x1b841004061942a0a5425d808d01360f240fb83a700960e940c580b30a221034030408194260004508880f0b8e02040378001142219b42e38a47017e217c17180fe80df001c4c18001142202442e38007119619b44ec8099000228445098a470b8e03bc50a800701222a8c049880f119627644b5865b01fe1dc40ca834f00dd026628e80990ebe085a04cc2e301fd024e40780010101024640788b30b5e221a037c66d086e25ac3b685270d1a1a5c0f4806e810328443ae88b30b1e09d435f810b151d00060008a12809f04dc42440159432271c3d84001822628640008a17119622cc4ea880f148e00540408093141e0c3c0488099022600045238081142e00541878a0f0556203c50c88cb13aa22e445985af01e2039447e8a650cf2161430b82f90f2a21241ae8867025a0b3444e804f097606940d182950f31013e337804f0c4e149c08080f9051e0a1453085f706921314552852b06b20b741fb4099813206ec0ce81a503461db414a82e505ee210c3d886050415026650b8a0f1432149c4c1896b0c82020c34687548103044c50b880f1432232c4ea88b900d322cc2d7816b141e1a8c50c88cb0e221a341de84150c9e17cc07f4015942a22cc2d781f88003291c00083f307ea101c2528493051a189404c807b03c60b6c040855b055a018410a4001851a044c50c8a470002189400a8a150ffe291c0a4828d072a283c0dd82a101ce260c03440158226286440788b3002a00440ff4015948e0a3403d89c100020054523801303c5005600a800d03c5005625d818b052a136411784b08003044c50c8a47017e16f406280c30002203c4ea88b303fe1db40b68a17119622e44c18641033500064628a0f0b7a044c50c8a47142a1ffc074801500021f6c0dd88b302e207ec2b6818c81d30a3452388c501d107fe1e4808d0976005c43a81df0626164c17282f9075e216442641fb916627543ff88fd062621d42ae852d0b16214c17b86a303da1ebc178890f079905c650c89d50ffe23f433488e511721a8c4c183cc8227291c0778a150cce0de443a811314261db42748815034e216c0f941139426291c0778a150cce0de443a81fb0eda16bc50b8a0f12d6001c4648819116613d44a881ad022614e433782ab01f20e42089ca0f13aa05ac08981870bfe162c0b880ff0a1604fc16841fb81de285433388751032291c1bc89d903f6284c03d80ef142a02343338875148e0de425d876d042a08ac3ed41fb800e285c509876d0b5e07fc50783150b5e14e42938873022a260c07f84a70fe20834387858b03f6155c4d589a9114a0d720ffc8b30b1e13d44a8811280f701ec02141f18fa20be43f3835081d300540fe40e791660d7a00ac0c50186101413785bd142a283c523830f002a205407380e901ce28544028a0f04060a8447e867281d303a44a484f481d3291c50c8a17119e26bc3758461034e201419a84dd0f9a07c450c8a17119e26bc266858b01d107c650889d90a5d039e3468a0e802b283c3468875061e16f450a81ff03e211fc4c189891432252400a82f501ce0c7420041f1942a07fc43a830f0b7a20145078203042207c450a8461100a23f43454211943211c400a82f5063a225c0f541ff861e0314061840504de283c1018a470dd628641508a0f142a201447e867281e7291c146880f1166080c0798887059a07dc0fec2410fb6068c20340ef916616bc07741f790ea2ad20f3c45b078d079650d82c90db9078e509828d048906de30f80e0819706dc50d40a181962862038c75d014100ce01980711c69077e50a8295071d076e1838a0e83b32844336875d0b0615020ebc98b0425073e55282e706a60952067ca15097e087406783a8839b02cc16141c99352286a0e0ca1b09ee148c2a882f3143106f64078a1a836f203c29141b383760e520d8c8b30a7a163c30a41ad8ec6123c08a82690411066e2ca899e830716f41ca402d9422203c2c7802c82ef080c3ed416d84061f6a053c5bd04f9028e40986a0813b0d6c2904061814e089c030809d01460af20a4c20305b504be2ff86a30322198c28940998132102208fc1f703ad046630982bb08660f94447411781ca127a08ac5270ec5029607280a4822705ac0b9836b0c3202a2081c61902061e4a083ca17000e17fc29281490d05041650b80070bfe0644041878f099a237c50840ff9196260c376833481ef01e4244409594220edc6448c7309e203041be809481e716f412040e9900a069c50c83eb02d203a436a88b31236207c3f640e9942e070c4b583fc81b734fc26a837b0b8503560da8c39060e06ca04ac1b50c7100ce4cb85f9012a00cc0d840b98042007450b8e1f12fa0462052ca150ff6225c50b80f101ea0aea050c00713c6285c46489830fbe045c0cd836c8087010c5094091942613bc2be406391f2018a042c0f501e210544f340838ad6001a03dc019142501e661c807880c703cc343806280ef14f4083863480e70ae40e4406f91921f2a031c0a100c50196039829480c702e40d8403389ae0844032402d8cf60cf200cca17141e01dc00c83b11362260c46d868d12d6137440e870b0f41006650b802d0792285450780190d1a01dc40289b5059a01ec467896b055e22b419486590bce1f344c3886900ce15ec5078a1510520a6442884df036d00b60168a0f12d6285a016c077005a)))) (q (q (ReplayFast.packedGroup 6 0xc6403285bd0649022e44e866480c3018450b8007141e1a3441a4065941e14dc18c81e1091e149c10482031166066a030c061142a0992030ca0f14260a3403d80d3045e019401c8a1113c6070c4e08a1712e623240f080ed0115013e4f18061045e070c03d828d1382285c2de80bf01860f8420288b30b1e14f43db8173009e04ba032ca19004a0914032839481a7285c50984ef0d1a09d201cc07b14260a344e080391432018407382290fb607f40d183f301fd033e459816a817713540e240af9a7e1dd2045c217025d00a66128205141e074401484cf11c20c1c492402998e600a2044c213141d020601280ae80ff043c086407d9b4a012a030ca170112283a029c4bd0df1012e03e808b097a1e7201bcd911b4a01fa018ca1119121cfa015cc250b4d00a6612820503a2083a000c001142d00663e680d3022d0006000809b141e25ac21a87cd0d1a179c01480e30fa2022450c819703ee29f44ad819f142a006412a81bd005600740118021039e0bcc1a984e100da01040f584010a9617ac2ef8a7b0c1900ae04d8a0f12d610d43e880891432065c509868d14fa22b44ad8237033e00ac0188879029d00c644385df0bd217ac299838b0dd21ad4075860c80572844146808d141e1a344b583e30e72085409481d50866134c37086e30d721ad42a281790a121b7c09288ab031100a60008a0f00321a344b5809b12b6067c2f38a130052075435980f3130e28e404c81c9068a297c1ee4029851a026c0e1864f020e28e200cca0f0002026c4b5819f086a21fc509828d0052067c0008a0f013625ac21a81230dda193c00c402989b6041c0e180198ba202ea000ca1502de009450a8019142609e425d819f011a0e9c1e4808100620a342d780610076033c000816f1432080427284eb045e070c507896b01c206dc0158139027600dc512846d0052067c50a8a130b5e08bc0e18a0f12d622dc416845f0bd217ac28186910fd100a634681d50d7a1aec35b89930faa1832000ca0f0d1a000401483d911a6014a000ccb3184a071c50a801918e603045078367147a261434d82271aa605bc01282791c6a2864509820109ca13ac25d819f011a0a346e7815d1a7e0f2402583a70f7e020470f818f006200ec5d880e101aa04e4135800084f3284c50a8813033e08bc0e18a0f12d61a3433285e90bd6140a13ac02907b2234c029416f82de283a100ca15033e284c11781c3141e25ac1008a19048a204c33285e90bd60c62100c16f141d00066c8869d09aa0002069c0dd01a6080202ac43313fd00fe69f899500aa36b42d185c511f200fc1b2868684e3283c61281c706ce0c1c61c81d10df611aa0efc8970825046650c88c9023105d6008801703bd05761468211153900665098019008500060ba800102b906c63ae81b083fb07f4509426f8776196a041c083142d02be5098001015d09ae3f9820a831b07fc0c6420183fe11ba08bc1ff040103b6076811684d30ee450d4207950e081a133c0010895098e26685ac84ab0f240cf407389a201ca122c00104c5090e0008a308483000438142158422085211ec211042908de1088a12846b0844380422f84221d9a113c2ed0765085e12681d88427309406a42118032010a106c04318e62e7429480c08417001c1ef8a1680d301a450d40638002018a100c483143507fe4ec8a1a83f7000413c408f8002023a0ebc1d7143500e6000803883ef1a1450d41d383a6286a0f4c4ab143507363928a1a83770bfc50d41978676286a004c0091435063633e8a1a82c300040b04177901e286a0b8c001155100960008024829f2a9c50d414d80022aa209bc00106fd04b628d8a1a82430f4c50d41139176286a085c90d1435041e45a8a1a8207216c50d40ff800218aa079c877143503be27a8a1a81d3000434740e7800215fa072c30b1435038e19c8a1a81bf1c3450d40b38e1e286a053c8cb1435026e4678a1a813326ac50d4093800212a2048c8e9143501be459858b0c12080c14040018002285413240679b4a12f44964061813627e2018c08d09760a3452580bf14d900065098001033e01ec3b381c3154e17ac2f48855063100b63e686ed1236208c2c44001942e284c01888b3101e01840ce800114222764523802d0062284c42d88b3101e0004508858f00c206744ec8a4700ce09d4255819715720ce448982fd0a9a080c391813d041216f4507848f1102221c4b5831512a2200c0818305032217841b4406780c2284c01880ef10b622cc40780011422163c4ec8a47141e25ac18a806701e609f405388270ee20532033c03110b60484459880f000228442c789d90b5e1fbc55388030ee225244a8834f060a041c2f18102805b001c0bb80a702ca22043b8802c80630004508806f000e285c507831500621c3c07f403180de284c5238061000206742d7880f07ba285c50880df141e149c4b5800711961ed403389ab012210dc263887300620d142ab80e28123284c0ce85af000e19b450b88cb13b20a4c50783151196196c3c08873035a1f3c19380a8810307341d4406f80c20a0c5094061942e283c509800114221d7403d806f000203bc50a808d097608543b381c3012203bc50a807b00de12ec046828d0102286410a8a47072a0b6c0d281a3052a102c26480608123203c50889d9017e16f40b288b30b1e065c18d814f049a) (ReplayFast.packedGroup 6 0x16c4014804f00d1002e0028007058e285c053888f001e28440cf800b033a16c4014804f00d1002e0028a17008631cc10685a1001e0df40058a11076e22841288d3f0b6e283c70f82651b222e7413884d50222126c0b380370be208940cb8995009a15940508dcf06c90146021800f14220edc6448c73173a025c65988f4809f06a40078a110552067c0ce8a0f0073001400a800f1422285c0cf819711aa015c08080f906ea057c1454015861e067a009c2651429003e0028a17116616bc0de8007058e146408180b301be200a006c0fd02020d1a005c005000e285c0218c73173a283c2fd863d04723222002c2650b5e28540028175001e023425d8065142613bc146823d03fa0034101806509de002c4598a170b1e059433689e304561504093824d0bfe2aec3c781590f6d00365088039001a03140f1400f800a28540328a1907ce0202002c065061e013c70f8015142a003c0098e3300f60edc639800b176213c4060855500c234fc5ce873d100e28f42d5820b1b2200146e78c25046222842db8111006e01ac2f7800500c234fc03d8c7300162ec427880c1173a1cf44038a3d184a08c44508111141e019470f83f11c66082c6d28a171b9e1c443468453088e06b403884e3191219d412d85c500c61e0c6d68167196623d2027c00b001e28540098015000e05fc25d809306ee0de40678065142e284c3b68029941e001c46487110d1a06b4041401580ca13bc509401380ca0dcc0b0400f8016033c0038a15142e28443ae81650cda278c509800f141e25ac014400f800e285c2ff872c8017003c032800b0506284a007c065001e13bc509400f941e1a340278a17001601940288013001e005c0a58199022a149c3f88007142e2324005806514260334187847700ae01f40bf80e7020a06a414588b3140e005203eca1503f222ca028ca0f0d1a001c0058065142e01440088a1304ce067450a80a5022a077c50a88970f6e002c0328a1708ee015c12e809d061a0462028c00b098e0192027c00b00ca2a1c1f983f5098d00962db85a500f9006e6d280ba802b019427780070f6e05fc09b86790209002e50980650016081c00d805100ca002c1fa80d9088e114c0038a171192013c277830f142202142a9827705f201fa005c01b00ca002c23a843d00a2099450a824306f21db450b804f000e232438884ef0f6e05fc45c84150b5e22cc443889f0c860f7409b807b10e612ec030830f141e06b429381050b0a0b4c09e8863026607641a2832b14c209042ab8389065e0f0c10c400b80ca006c0288265142a090c1bc876d09de3694003817f0f6e285c02788c90e2201ec4398e331b2216bc4598c730016018469f859f173a0b5451e85ab061e135410580051b9e00940d685b70b4a044427180151c3e012c33a82f90f2e01ac2e283511aa617bc47c83590d3a24c40fd404f84ca285400d806509de001c1f381710f6e05fc5078a1113c21d74336812b0d1a013a028c06509de004400b83f304ce099450a401b9426019427788c7017e0b6c084826500ca28540ba801a809f285c464811e8053283c346806509de0f9c3db8a1702c205fc508875d0cda03b44f08abb0256061a012c20d173a01ec63985fb147a32cc4c240058b5e001445981f8800b00940148a13142a0194045828302ba0f24046828d00a2023c5088c8701461d84002801d0819001602780048147283c61281c706ce01ec639863d19662382045c22f038601ec14689c10792023403284ef141e06cc0a488b3142e2ec4044858f07c205941b5854b036e16a4020803b01ce097c269823312d615043588506811330940da8c73142232241db888d0c7a03da015cd53015d00a6012802b1422321c032873d173a01ec659849700522ec42398c3880572e74032807b18e6284c0ed84ef0bf632cc338802b03e902160ef8a150976001c0328a17142206e409880a307ce024a012c8b3142e00942a4808b14221d740698007010a072c4c6879713c619b446480c6804b019450b807b18e632cc01288130ff6285406a8089017a030c50940bd996602f40648a12817b1cf45ce807b1762125a044c8130ff6285425d8cb300ca022405e837301d102265d887fb00f605d40328c73184a02240da81a1006203443f48a13034e13bc40a40d5973a001c4c188c901ae134c06a866701c2019406b84d3142e0c3c459875d06da1f7c08080fd05f20d1c22484470f6d038601885fa81ab32cc032807b18e62844643858f0eba035417c878f009e19fc470863d05aa201c34f8bb1020223b206aca110cda1d742c78a17119223bc46f812b02fa24a43d185fe81a7022c508851f017e284a045c08b1966019403d8c730062034c3bb88c504a5034e5ce85fa8117019450b81b907ce077c098814d1429013e30c81b0804b009402780bf1425013e0128007173a04046598065061e01ec63981db184a17ec01881f503a230e40ee82f915710096659807b1762013c0128a12809f2e7439e8496804b019427780c5004a013c45981f8809f285401c8a11009e283a012c8b3004a221c44b8a1480cb000413240619426285c0308065011606940c983c08117284c008800f102a13bc459889300010196509819f113a13bc03287b70cc901960308a13033e0694277800707e2019403081930fd2022a032ca0f0a6e285c4b9864f0736)) (q (ReplayFast.packedGroup 6 0x1cc440a801105ca1d6402d830d1c65002600482cd0cc9002650c87cf0006011c37687cd0092005c1328005000e284c50b835304220d641f1801309a60d541ab828d142a0004005808d079608844a889411292087407d8433082e0fec03e817902820a2c1e68009141d005e00380051c6a387c50b80030dda069c3e787cd00921ef46a987d114260844639828d1966215400b8007142e2154023808b00f6007c0a1813f028a14240bc81ed0eb20cc40208a0f0a0e22cc0c08151001210e449c893d08ba07bc12c4017942a3644000808d0eee25444a48bb109e203041be8985015e003c3c68423065a07b401d83e3141e015410e4015800a001c1e4878d0981003e00280071aa6036c6d284d51a7e32cc509821118e61ddc5d884f101820df44c287bf009632241db828d088211143988089102a08240c180790d3a373c172820311ea01ac3ac8077123e00fa004c1a90d45000e2d980dd0f9a000c166891a8007001400380dd001e1f3c00c8a130fa2000c1ac835307c6285c00984d30146286436f81f28007003c00c87bd0f9a1f3c3e88003000a001c3e880a300d2047406e87cd142e01840008777116614b4503854b0c22177c48d4003800e284c1468a19142e0024001801f00b2000403a845108a60fa431f4003800a001c5098a1710aa38d450c80dd04c60144038811d002a07b405583fd038608d400b803b065a22cc0014017800e001450c819514261b7c00b80ad016205a42a5818b080e009c0374017800a284c36f83e3031e22cc0f683fb04061aac42a8007142e284c1468211005a001c06e8a13051a0844038850102aa0ff408e811b0c76070c0c8877f00e500560038e1f1a7e0dec26a8d53142608446398cb30eb20ccc19886df087e00d46128bb1000206d404a88b300621efc012869d0baa006c11280150126373c2e24015802a06ac1fd81350406152c3d9802f069900560028007032a284c0c7823500ea062c0a9830d02ae152c02f87f500b6080c03e4009800e00145098e1f142e38d450c8c891a7e0dec26a8da51aa608441db8c731966005400e802300420bcc036897d084a2ec405b80b5184a06d404a80310f7e009434e85d500360894004809b00f223d46e7803e802b00140038a1701ba00a40028007142e28640ca8a1304220a3401d803514ce0f8c00984d3002a1b7c043818f086606a411a88b30b16070c2848037002e0bd41868153010a08b402d4037800a062c51981850f8500a6198832d03da215401488b30006007c00087770be6177c48d402f85f2013a004c0070866017400f83a280070014003800310aa07b406e8a1304220a34038850102aa0ff408e811b038618ec0c88073011a08641ce80010eee1104222816d001100b6219805d043900a60028007142e284c108828d07c6004c00a8087031e10cc4d08234802b001c00284d31432284c14682110356058c3d3823f084e107c11d8203013e0be42c888b30efe013c3d98a148027001c14682110252018c50a400f806e285a002ca11008a16bc0078001002602440408057000a00b450d40138b5e0114508801900ad003e2d78057008a28444a6801880170004273800a801b0134041400b800e000450a828d03cd002645980f501e2066a003ca13033e002c45985af008a221c4488a17000e0274014843300261f4c3f780390116028c006808f00fe139c2768a6904ca003c50880150086260c2208451089220842dd87cd12a225045078345077a070c32783a109ba065400482ab005e186c2ed85d70cbd00be017800f1422010c247831f0efe09cc08080fd0496093c1a5402f94c20cac19782e506b6095c0d7821f043600f41368397071200bc3cd81470db500260038983033e22cc02287ef12a2250450b80390b5e0274507808b011e221c4488029068a0ef432784dd0b1623dc30c8008807f001401f4033800a00ca051c005058d024600280908033001400c40a1800a09a204ec0050195026e00281c0813300140f24097800a07fa049c0050171023e00281d6811700141114085800a074a041c00509e5020600281e880ff00140e64049800a012203ec005031901ee0028a2880e700140964071800a28e2034c00508550196002811280c700141304061800a104202ec00502150166002810680af00140774051800a1c7a027c00501c9013600280e2808f001454b4045800a06f201cc005014d00de002809a8053001404c401f800a1922006c00509f1002e0028121000a283c50b896b000e260c0078a11002a067c005802908e200dc155801f00e605dc0cb826f0f9e1f3401c82f903e20034145835506ae09fc0b1815a807300144598007058e210c29686050c060b6201bc5af000a010c0078a1100520054009800b033e11c4507868d142e25ac00480030eaa01640d686e5091e069422281d5065e070c01b8047008900de3bf805d048e092402d81bb09c1002601b80050d1a285c4b58009000e260c05382c70f1e249c49081bd1166032c3348223013213742c585f3109e1874354817b068a06ba01bc68d142e033c0544029800a002c0078a11141e1a3450b896b000e260c05382c7033e29cc2d887550052003c50882a9033e0674507801f007100a606780a90bfe1e3c49086690d9a1b243fa84dc801700140078a11000e285c05382c7033e223c0058051033a) (q (ReplayFast.packedGroup 3 0x354c06d8cb314260844639847d1872167c1be89850056014c70f81db08fe285c0508c27038e06fc01884b90be208942e280670065002e50b8061143100260028a15000211c450c8061142d00160028001142e11fc0508a0e800b00140038a13051a08441e5808d00021f4422487bd089a10f43ed847507920f1c50b82a308f21c640f68015141e087439c843300c900063e380008007025c0064001800a001c6a987d11426084414687cf0f9a1ef400180490dda011c0d38a171c3e0024051809900d20184009843300b2050c50a8d910002091c1e48aad0eee25246128153176202540ab80af00be00542208445001e) (ReplayFast.packedGroup 1 0x402288b30fdd000602280090f8e1ef43e687cf000a363c50a8001142e000c0058dcf000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000880000004008000a0000000000000100440a0000024100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000880000004008000a0000000000000100440a0000024100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000880000004008000a0000000000000100440a0000024100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 50, 53, 77, 79, 86, 90, 100, 157, 159, 175, 186, 215, 219, 235, 250] 0x40008000880000004008000a0000000000000100440a0000024100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)

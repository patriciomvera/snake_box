import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14e8ec)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2d81f) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a22c448889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c6588f)) (.fork (leaf 0xee1d439853) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1d22a452889) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a432849) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da39452865)) (.fork (leaf 0x1ba2f45089d) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x184f022aa)) (leaf 0x18e31461883)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xda19426845))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d6394718c3)) (.fork (leaf 0x1422644b889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c48851)) (.fork (leaf 0x1ea1d439835) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1822c4578ad) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba334658c5)) (.fork (leaf 0x1da1b43284d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19623445883) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x2023fc60881)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 53 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 60 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1776e72a2)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe619431823) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xcd593242))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023c4748b1)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21b435865) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239c53867)) (.fork (leaf 0x1822844e899) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021fc3783f) (leaf 0x129822))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17e2dc4b837) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x2bb)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ce19c31827) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da39471865)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b635469893)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622b448831) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3446684d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63ac718cb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2744680d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2f45d83b) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(start h 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x150870)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619c32863) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a626c49883) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x19e32c6388f)) (.fork (leaf 0xee1cc29833) (leaf 0x120890))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1da394668ad)) (.fork (leaf 0x1da2b45282d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b232462889)) (.fork (leaf 0x1d61bc35863) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x2023e4748b9)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1578fe)) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1bc34867) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d639c71863)) (.fork (leaf 0x1b22e44c889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x10e1d1)) (.fork (leaf 0xf21dc33837) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822c457831) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21bc2782f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2744688b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x4e01c)) (.fork (leaf 0x1822e45a8a9) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17def42a6)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xda19431825) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x116a2b)) (.fork (leaf 0x16e2644b893) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d439855) (leaf 0xd159b244))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f63dc79873)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b633c658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be35c63897)) (.fork (leaf 0x18628c41803) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1151c5)) (.fork (leaf 0xd219c32849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3a472865)) (.fork (leaf 0x13a26c4a81d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43a839) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x109151) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762d459833) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x108a0f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b634c6585b)) (.fork (leaf 0x14224447889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x18620c21803)) (.fork (leaf 0x17e2ec5983b) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 58 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14f8ee)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1021842f851) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a625449883) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233c6384f)) (.fork (leaf 0x1e61d439853) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a232463889)) (.fork (leaf 0x1d61b435863) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b235462855)) (.fork (leaf 0xf61cc3583b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722d452895) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1568fc)) (leaf 0x19631c61883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e6394718a3)) (.fork (leaf 0x1722644a889) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c234466891)) (.fork (leaf 0xfa1d42a835) (leaf 0x124818))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822c4578a9) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3346588d)) (.fork (leaf 0xe21bc3584f) (leaf 0x11b806))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235c6a899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x5)) (.fork (leaf 0x1722dc54839) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17a6ed2a4)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe619c31843) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d6334658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1c22844e891) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ee3646b897)) (.fork (leaf 0x14622c41803) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa33462845)) (.fork (leaf 0x1ce1dc33847) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3a4728a5)) (.fork (leaf 0x11519b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021e43b875) (leaf 0x12681c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x19a3144684d)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 57 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x173ee02a0)) (leaf 0x1822f45a89d)) (.fork (leaf 0xe61ac32863) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba3546685d)) (.fork (leaf 0x16a2644a893) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61ec39833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023c4768e9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c718c7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fa3ec758db)) (.fork (leaf 0x17e2dc59897) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2b3)) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1a433847) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1762744d88b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ae35469893)) (.fork (leaf 0x1ee1dc39867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744888d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x6a054)) (.fork (leaf 0x1f22e45a899) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 55 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(start h 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1816fb2a8)) (leaf 0x118a2f)) (.fork (leaf 0xea1a432825) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c234467891)) (.fork (leaf 0xfa1d439835) (leaf 0x123816))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f63cc71873)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21b42682d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1c629451883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15226444809) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21c434865) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea354698c5)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762dc59893) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021c437851) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1722a453889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16224446889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x19222424809)) (.fork (leaf 0x1f62ec5989b) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 59 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16c6d129c)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x10aa13) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x12e25449883) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be344678c7)) (.fork (leaf 0xea1cc31853) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1d22c454889) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce35c63847)) (.fork (leaf 0xde1b43584b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea39452865)) (.fork (leaf 0x17a2744a88d) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x185703604)) (leaf 0x1a631461883)) (.fork (leaf 0x390360680ca18822024) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d639471863)) (.fork (leaf 0x1b22644b889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1d432855) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1e638c59873)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x19a32c6288d)) (.fork (leaf 0x1da1b42682d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23a473869)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19623c45883) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x2023c460881)) (.fork (leaf 0x1822e45b839) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 53 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 60 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x152874)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619c31843) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xce595242))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17e2c45788f) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19e3346584b)) (.fork (leaf 0xe21b43582d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ce38c63867)) (.fork (leaf 0x1422744c821) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f63cc758db)) (.fork (leaf 0x16e29c4b837) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2bf)) (leaf 0x1ca354648c5)) (.fork (leaf 0xee1bc33827) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e635469893)) (.fork (leaf 0x106a0b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc214426811) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x16e2d4598a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da3346288d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1d638c6586b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15e2444788b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2ec5983b) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x172ede2a0)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xce19431843) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be33c6584f)) (.fork (leaf 0x1e61ec39863) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da3945686d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b234464889)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17e2e45b897) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x18c7112ae)) (leaf 0x19a324628c3)) (.fork (leaf 0xee1a433827) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1762744d893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1dc39837) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622bc48831) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1a23346288d)) (.fork (leaf 0xde1ac3384f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ca2b452825) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2344580d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x5b036)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 62 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x154878)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xea1b434865) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1d439865) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21b43284d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14e29451883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15224444809) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1161fb)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a433865) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1d239462865)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e636c698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e62d459893) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c43786d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15229c52889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a224447889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1322240c809)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16fed829e)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1021842e821) (leaf 0xea1541a815))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16625c49883) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be3446784f)) (.fork (leaf 0xee1cc31853) (leaf 0xc8589310))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1da2c45682d) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d232463889)) (.fork (leaf 0x1d61b43584b) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1f61ec3985b) (leaf 0x128820))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1722d452835) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x188f0a2ac)) (leaf 0x1a632c61883)) (.fork (leaf 0xee1bc34867) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d639c718c3)) (.fork (leaf 0x1722844c889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233448851)) (.fork (leaf 0xf21dc39867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1622bc54831) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3346584d)) (.fork (leaf 0xe21bc3384f) (leaf 0xb8569236))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d239c64869)) (.fork (leaf 0x16a2b4548a5) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2444688b) (leaf 0x12c828))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x7)) (.fork (leaf 0x1722dc4c839) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 54 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 61 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x153876)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe61ac31843) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1aa2744a815) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x122894))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15e29c4782f) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b43584d) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1822844e821) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1be35c69897)) (.fork (leaf 0x14624c41803) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ca35462845)) (.fork (leaf 0xe21a433865) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e43b839) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762d459893) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ba3344684d)) (.fork (leaf 0x10616f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12620c09803)) (.fork (leaf 0x17e2ec5989b) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x176ee62a2)) (leaf 0x17a2d45689d)) (.fork (leaf 0xd619431823) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba3544e85d)) (.fork (leaf 0x16a2744a893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0x121812))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023c4768b1)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021fc3b83f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x17e2dc53897) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2b7)) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822c456891) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63b47586b)) (.fork (leaf 0x1171a5) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x72064)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 56 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(start h 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x15587a)) (leaf 0x202304588a1)) (.fork (leaf 0xea19422825) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ce394718a3)) (.fork (leaf 0x10d197) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e234467891)) (.fork (leaf 0xea1cc32835) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f63cc69873)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d636c658c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c62cc51883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1922a444809) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21a432829) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da394628a5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c436869) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1622a452889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16228448889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xba1340e80d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16bed029c)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1be17c2d81f) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x340580a012223846010) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c6584f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc658523e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1722c454889) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21a432829) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea39462865)) (.fork (leaf 0x1ba2844e81d) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba3646a855)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1e62ec59893) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1857032aa)) (leaf 0x19631461883)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d6394718a3)) (.fork (leaf 0x1722644b889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21d432835) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1e638c69873)) (.fork (leaf 0x1622bc56891) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1da334658c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13623c45883) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x2023e460881)) (.fork (leaf 0x1822e45b899) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 53 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 60 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1776e75cc)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe61ac33863) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa25449815) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023c4688b1)) (.fork (leaf 0x1622bc5388f) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x19e3346588b)) (.fork (leaf 0xe21b43584d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1c22844e899) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2bd)) (leaf 0x1ca334648c5)) (.fork (leaf 0xee1bc33847) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ca38c52865)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e6354698c3)) (.fork (leaf 0x105177) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a23344684d)) (.fork (leaf 0xde19c2782f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x2402803004003004)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(start h 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1508f0)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe619c32863) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c23746689d)) (.fork (leaf 0x1a62cc49883) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be33c6588f)) (.fork (leaf 0x1e61dc39853) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3946686d)) (.fork (leaf 0x1da2b44682d) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d232462889)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722dc598a7) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x18bf102ae)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1a433847) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1e639c718c3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1dc39867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e22c457891) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1da344668c5)) (.fork (leaf 0xfe1bc35867) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44688b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x5602c)) (.fork (leaf 0x1822e45a899) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 62 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e6f52a6)) (leaf 0x17e2ec5783f)) (.fork (leaf 0xca18c22825) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x202384688a1)) (.fork (leaf 0x1ae2644b893) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21d439835) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d633c658c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x10e1a1) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x13224444809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x10ea1b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219c32829) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1d2394628a5)) (.fork (leaf 0x17a2744d88d) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e434839) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x10a16f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ce2bc53827) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1f636c6985b)) (.fork (leaf 0x16224447889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12222408809)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 58 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x16f6d729e)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1021842e851) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13625c49883) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be3446788f)) (.fork (leaf 0x1e61ec3b873) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b232463889)) (.fork (leaf 0xda1ac2582b) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1887092ac)) (leaf 0x1a631c61883)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1b22644a889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e234466891)) (.fork (leaf 0xea1942a835) (leaf 0x124898))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc3582f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23a473869)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235c6a859)) (.fork (leaf 0x13a2444688b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x85)) (.fork (leaf 0x1f22e45b899) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 61 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17aeee2a4)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe619c31823) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x122814))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1f63d479873)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d636c668cb)) (.fork (leaf 0xda1ac3282d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14227448821) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x18622c41803) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca33462845)) (.fork (leaf 0x1ce1dc33827) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3a472865)) (.fork (leaf 0x1422744d88d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43b869) (leaf 0x12689c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762d4598a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da3746684d)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be36c6585b)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11620c05803)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 57 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1518f2)) (leaf 0x1822f45689d)) (.fork (leaf 0xd619431843) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61cc31853) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023c4768d1)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239c71867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x16e2cc53897) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2b5)) (leaf 0x1aa334628c3)) (.fork (leaf 0xde19c31827) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b62744d88b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ae35469853)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622b454831) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1161a5) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x6b056)) (.fork (leaf 0x1722d44c839) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(start h 2 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x181efc2a8)) (leaf 0x2023045c8b1)) (.fork (leaf 0xd219422825) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ce394718c3)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1c234467851)) (.fork (leaf 0xea1cc32855) (leaf 0x123896))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1b43284d) (leaf 0x11a804))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d239c728c9)) (.fork (leaf 0x16629c51883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19226444809) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1722dc5a899) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a432849) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1422744a88d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c437831) (leaf 0xc4581300))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1d22a453889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a224446889) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 59 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16ced229c)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842f85d) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16625449883) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c6388f)) (.fork (leaf 0xea1cc29833) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1d22e454889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19231c62889)) (.fork (leaf 0x1d61bc3686b) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ca31452865)) (.fork (leaf 0x13a2544681d) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b235462895)) (.fork (leaf 0xf61cc3585b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x15687c)) (leaf 0x1c631461883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e6394718c3)) (.fork (leaf 0x1422644a889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233464851)) (.fork (leaf 0xfa1d432835) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622bc56831) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19a32c6284d)) (.fork (leaf 0xe21bc35867) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19626c45883) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x20238460881)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 53 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1528f4)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd619c31823) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xced96242))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1622bc4782f) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1b435865) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1822844e891) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1be3646b897)) (.fork (leaf 0x12622c41803) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ee2dc53837) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x63e)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1dc37867) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3a4728c5)) (.fork (leaf 0x10d19b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b635c698c3)) (.fork (leaf 0x108177) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1181f5)) (.fork (leaf 0x16e2d459893) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1da3346284d)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63746d85b)) (.fork (leaf 0x19e2444788b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f62f45d89b) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(finish h)⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1736df2a0)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xce19431823) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba3546689d)) (.fork (leaf 0x13a2644a893) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61ec39853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d234464889)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021f43a83d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1722dc53897) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x18ff1862e)) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62744d893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xee1cc33837) (leaf 0x12581a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822c4568a9) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a23346284d)) (.fork (leaf 0xde1ac3382f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x6604c)) (.fork (leaf 0x1722d454839) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 55 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1548f8)) (leaf 0x17e2dc5783f)) (.fork (leaf 0xda1a432825) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1d439855) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21b43282d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16629451883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19224444809) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1822e45b8b5) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21a433849) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1d239452865)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762dc598a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021c437869) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1622a453889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14224446889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10c15d) (leaf 0x15222414809)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1706d929e)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842c851) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16626c49883) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61dc39863) (leaf 0x120810))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1da2b45288d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a232462889)) (.fork (leaf 0x1d61b43582b) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2744681d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b23544a855)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xba15422815) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ea2d452835) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x15787e)) (leaf 0x1c632c61883)) (.fork (leaf 0xde1a433827) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b22844c889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xf21dc39837) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822c457891) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc3382f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d239c54869)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2744688b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x87)) (.fork (leaf 0x1f22e45b839) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 54 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1538f6)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe61ac31823) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1a233c66891)) (.fork (leaf 0xf21d439865) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1c22844e821) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ae34c63897)) (.fork (leaf 0x18624c41803) (leaf 0x12a824))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xf21a433865) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1422744d81d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e43a869) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1da3344684d)) (.fork (leaf 0x10716f) (leaf 0x11e80c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1be36c4d85b)) (.fork (leaf 0x12223c46889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x14620c11803)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x176ee65ca)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe619431843) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2744a893) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61cc29833) (leaf 0x121892))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023c4748d1)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b633c668cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3a473867)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021fc3785f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2b9)) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da394718c5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e22c456891) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b235464859)) (.fork (leaf 0x15a2744680d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x2102202402803004)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 56 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(start h 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1558fa)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13225c4a889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e234467851)) (.fork (leaf 0xea1cc2a835) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1622bc568a9) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d636c6588b)) (.fork (leaf 0xda1942682d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c72869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x11e23445883) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722dc5a839) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21e434865) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da39462865)) (.fork (leaf 0x1422744681d) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12789e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e62dc59893) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be344678cb)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11f80e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1722a452889) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a228448889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xda1341680d)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x248403a805a848f105c20a8092848b026c06c88791249090e51d8a3d012909060a88c83044508fe55d8abd013508f65808af484770b2410342398a7614b211bc3f117b108d61898315012508ce5238a49012908c608387c101b10776523887d04390216050808f03ba021209cca3d01461bb4365813881e7028431880f2845f28c4334422d945e2f6a0c8c0a101520642115c1750355067620189e3079905663a1819c823302840548084816714ec0ac400980120462057c29b015d001600280b2845309846118264814f0f8405384ad0afa1662073c0e717b5053652a814c844f1ec45ea42258f5a2f52111c7af17a908863d58bd4843f0e6c5ec421d8002214a10dc0051135085e053859881b7036c5e842138d2a2f42108c69317a1083634b8bd0841726dc5ed4209937e2f6a103c001057d000e0018602840711045ee41238146048a100c39f17b107fe1d18bd8814b029438441fd8142021206bc0d717a100c604e803083f711245ee41f9887e2f720fbc44517b907d62218bdc83e7111c5ee4007800e13fa0f8c0a30d7d07be5478bdc83d72a4c5ee41e9814e2ee20f0c9bb17b5076e4da8bda83af00245df40df81be2f6a0e2c0a10c29070e583871a8383071c0dfc29b04d506f604e88a30bd6172205bc73f016d06ee5788c9915d106e63d48bd4836b162c13541b1969e2d2c5f441af97ba0b442a58440835b2f74168853b088105b626e816d093d06ae13d82608353079c0f28092834f1bc439841a582ea09820d1cbdd083212a422041a1813a17220cfc5dd141204920cec5d70e3d066e3dd87b901b1066600082fd058e0afa0cbcb0115dd06564508aff15dd016e39a805b0086026a02dc73100b61cd20c9c69b17a106460e58084831f22cc45c8094831b2f74255841b0881062e217842d0125062629d84190a59061e5ed89bf01fe26d20c0c8a7012905f64ec89d3013505ee2a5839a82f31f2c5f4416b81b223da0b3c9b917b505965278a4d0129058e45488f282c3036447a415f910603f20a3c413028d05764df8c77137901f65e8805500fa1a4a08bcb6d022d03ce30b80f282b71bb455440ff80a203fa0acc4190a5504ee5ed888316f204ea085c80f021504160828bd482af0f2c62783c6820b1bc40824155914204c20a9cc510a5105463d98bd4829f1064291414d8dda03920a4cb7316d22fa20a3c53b0a55051639187188287098c616825e828301cc03a88f0827f203c031410185ae21ac5ee40638e32018c38b405580aa040404d412796f2049a08ec11d17a904f65108a09079104ee08689b48203040404088f082731dac35f41358a7e149a08dcb850235040602a81008267026c06c889d10aa23da098caef195a2bb2095c7410e8a2fa2094c7250e31049e44189b4824b23cc64b88f0824327545f4411f8de22aa208ecb7b02371bc43d4410d92e2043208ccb9d177d045e5bb8be8822b016404d41138efe1df404a41118cae1a52087c1df04bd040e5048102821b25bc04a410b904a074c1304107925624b45f4410597aa2dec3d4877f0efa037404a887f155101f602b80d9013601f4478410394422f641ba83c8820301f404d40ff810e026a07ec91f192e247207ccc7d0d92025444e885d11e503de06e80bc81e725dc3bf86570c2901c6038809481e32c1c4508aec81df04ec36a8bdc815702ac5ea863917b503b640780eb8bba2c1c38b40e98bb61d0c38f40e7936a01dc4dd40e581461dcc36386be81c709d40e9826481c3028c36386be81bf26f464a89ba81bb294c52a809481b324bc494809a81ab1a645e840d38846155c29040d1944628a45f440cf8ab62e2c5ea40cd86fe0e0404940cb8d3a2f4204bc1010206025a064cb7917b5031e06180c586ee0dcc04940c3860202e2060c37d06f6024a05fcbcb0db102f65bc80bb91062aa205cc3db079102de3738738816b1cfc366871c8167218c55d889a816322145ed40af97aa0a8c37887aa815b295c52c8094813f1c74635871a8017027c5ec4009801231a400540a78012319c00540078012318c0054005800a2fe400340a5800a2fdc0034003800a2fcc003400180022fc400140a380022fbc00140a180022fb4001409d80022fac001409b979e2f2c5f24097979a2f245f1409597962f3c5f0409397922f345ef408b80162f0400440899722002a043c899000d020e44b800681032254003407f9126001a03ec891000d01ee447800680f3223400340779116001a03ac889000d01ce443800680e32134001406f908a000a036c843000501ae420800280d31c1c00340678e0a001a032c703000d018e37e800680c31bec003405d8df2001a02dc6f7000d0166328800680af193c00340558c96001a029c647000d01463228006809f190c003404d8c82001a025c63f000d01263058002808f182400140458c0a000a021c601000d01062ff8006807f17f4003403d8bf6001a01dc5f5000d00e62f98006806f17c400340358b7e000a019c0070b7a0012017c0070b760012016c0070b6e0012015c0070b6a0012014c0070b660012013c0030b620002012c0030b5a0002011c0030b560002010c0030b52000200fc0030b4e000200ec2e90009006e15680088033056c00240178242000200ac0810001004e00080150005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x81e5138370816302c410343f7959a026a1fac52f0a9a14aa1f9caff174e28fc4508af487e32b9c40043ef81b20ae21f6cb85146e0fae4418ab287cf14ac619852287cb0ffc1e343e187fe0f1a1ecc6e7157a0e7a142c7b905090f465c2836a879f2eb432e880081ab292c0dd40cb81aa31b406543c587fe055a0c7c53b06ea148a0a7c58706ea053a010c0210bd6063a1d5c3ab0a4107de0fd8c1903ed0f0e5838aee87832eb40dd41a3853609920bbcbdd05a2068a0b8c17702e10efe5ee82d10a7607ea197c65b116e0cba1dec5eb124501d603a808315650eee14d8266810f0a6c0ba827b0b1209aa03bc077010e2aca1dcc3cf18960f321dbcbdb02ce329410543b5812a0ccc10e418f831e0ae21d9ca0914420f42039c07300fe2aca1d8c53b0832053c619852a875f0f7c1e643ad915222bc04a43ab98b2149a1d4c76b0eda02521d3caf1193a2bba1d2ca3715dd0e8e15187f102850e8614687e504c10d9e2c58366873f2abc64a8ab0873b09cc0e981a4849b17ac32d824c8737074c2c58260835b2f7420981ac87331bc455a41f997ba152c09b81f918ae080a1cbcbdd0a76104c0fd424b84e6092a1caca43069d0d2e2f4834a8727092404f438f916e17ac48e438d955232a4555438b8e3e31bc38e43898bd21d0c39a423384921b4c04f40258042009436486eb04650e1e57c8af4814b1b343dc873f014909e6151882d01c5016e02d8278844b1ef411242b18cb20932119c23305610e162c3829586ea0a521c1c27302ea070212dc8ad04b50dee4558a3715fe2bd20dbc0c104a906ce0db81b317cd0dc611683c6857709cc15d82608497071c125436f84ea0982090c9cd02410db639f86cf0e390dae3788aa886d325cc5ed436784ea0982129c85d04a50d962c4818b0a41014e106805304250d8e13a81d304d50a36146882517a10c2652582d6859b0c241b982cc83bb25bc0ee40e1804e03820dec5d303790026516800886c30a8c14d822184422f521afc8bf117a02521aecb0700f50d6e1168a2707990d66212842701250d5e2ec88f886ab19741a9c82d0ef609420aec15d17b50d465288a4b0a450c762e7831c869f1b2c0f8434d8b16149a1a5c7430e6d0ad643d82b501350d260fa81fb01de2c2438b428f83be0a3a195c76906550d1e0708094868b107c210809286870ffc1e940e1804a00843b280e0847b28dc11e42498e8609221a0c96d17b506064568180821304243528bd0867f2f5431a87cd0447088c640822481f70a6c07d43318cae18743b38330867705bc0b9809286731774412871685e31774178433786ea14fc29643358e7e1b9439c411b82362f52199c96712d60252198c96b0c6e0712197c5eb022b173c0d0405d80ba088c08a8166865b02ac0ed432b96fa2d1a193c88104390c96513815e864704bc101432191560b5a18fcb0715e908562c380c28033085400c8218863b1b4c5808716829f14ec0a7431b8a7a0a3a18bc53f043d0c4632a86590129052e50f81e8820304045ec41238296048a185c183030a024a17fc1590bae1d0c17f4307813608fc43c8aae860b1c7c17fcc7d0e310bee17e830301250be65ed8b7d0c6a059a17ac16f03550bce5ea8b7b0de2089a178c81d0e2d0bbe14d826485db289c4fd4221844232140dc42eb913a228c04a42e984ea162c11442e791422bba172caff15e50b8e1168a2702ad0b865108bd085bf05d426a849e85bb215443a821c80f301e455842db87be0f4a040c08100ea082a0e1c7430385038604a81650dde03820c9c19317a90b665d28a3f168d0b5e5838af485ab220c55a42d382fe0a7c0a142cf96221b4c38b42cd85920b3203dc8f500f623ca166c2df040d0b2e040807502cd01e603c8aa885230364148809a858f1cfc37287388583036404d886311f50ace5ea8b7b049d0a7615988fa851f155c29640858152021205ac73f0d9a02d4637871e80132dd400442498e7e026a028c1db054a0824028809a80cb09d4160827f079a0a740e9822904ca0a6c1168bd517b601945be80590491019614d8bd516fa019206bc5e30bba035a124c249054a17a404d405997b601645ea40678dce2ac40338738834f0a3c38d4039834e1bc401c42c3966a2cc4574406597aa1b9411380650e710b061ef8bd880bb088c02e81b8857f0a4c150828885030a0413d8b0701690af6187830901250aee0e781d101250ae64908c9312450556583815480b318d40f0805904450a262378288856f082402881da856b1bc40d3803980721ce2156c7b705590ace63788f8849f2f543dc824e856307c404a42af853e03d2156c7bd17d10aae31b809480b700b4014803b00b50aa614f817f04bd0a9e1708206854b2f6c43b82090102249214ec25717b1043e14d810e8533036404d887712490a561ef83c88523218c47b41c383860a3e63d87188517220c492428988da2f9a142c7bb01350a0e1878309035109fe1e68c49079109e61388c930bd2248a138c5e91241064e3dd8635044501065e885d911ea00f40208c71032509b630e81c484cf097c610826484b717340d0425997aa1b943dc822680d301a4030822684af074c12ac53f0a4505b6255816c84a7177458888f284a3203c400403d808200f4106424f8dd2089a118c0d90f8e08c2126c5d1034105c60b8809284970a641354249923a)) (q (ReplayFast.packedGroup 6 0x148c528841915d1022e496892b011605e411844e99142116a160c0d908520b0226dc375028d0e765d684da83d72f744318abb03d50d5e1ab892f0bb20e72273c3d717b513961be840283d707ac5ee434d86ea0d32271c36912d2128a270c30d09bf2e9c52581ba86bb17741ae44dd90e621641da4477960e11da26dc8ab092d029637280a489b3077c2674209861a082226bc23f06510b9645582e489ab21ec03b80750009032e40580ca89a700ec49244d181360a1431a87b4899f155c0a944b9812a060425c4209914a10aa0f7cbd9013214fc10441eb83d631fc0f744cd88aa1b9c1c681fa8197189406542f196221b4c1784325960e0c92265c5dd0e2d068645f81a0824704bc09144c9812a0bac158439d991e23d2113c6d30e2d06e62c4839c809f089c02781b8826f03bc09b8716875711845bc83aa89872f74209828903e508e61ba823881af0f7c06b42cf8bba0b3a22acacf08a90c9645584c280bf17b402f8324898f11845c2852903be2f52262cb8511062aaa261cbad15d9130625484bc85d3074c17444bd96122bba0f0c1e117b5069e12481a684c70a8c41682628977064c06c44b98666111200cc099003112de0d48450896b323c47c43b987f60f541dc447b8a76104c23d433b867606aa256ca4b15d112862f5815e8927161c186848688a31144293448786ea121a23cc4a111f511865c38bda88bb17b414d80f4815b2284056431b974e11e20e6c1cd063500ae015845c860f314c18343c592d20f12170ca270959076620c8a510785022e04582e0801b076400644459476124a20fc175074d0df6211841e858b1d8c230415382a61482111c22317a9023e1be808e8397072c222414b969e052a0cec205033906c62c38301089505260d8814884ef2c1c09840a784ee029a104c2c517b10326064820889670a344078264831b2f742a58bdd059206320b6c41902d904fe58385dd027d12c61ee83d5051112b611683b8894f21dc07e42c5858a087a251c58f0945085e2be821688fb10442c7830d08f9128e18683e0894331b447b449f9496127a08cca5108320b9a047c08f02310ab65ea82ad0ec6090224fcba5116a2ba224bcaff15e500660e9853f0031056e527815a892b28dc1d34407903a101a249c85d064d0c865258320815b02b45838af48923014c124418d97ba04dc0c6448d944e22d4441891c891322944558156890f0f7c1a144858eda07121f4c53d0826148a1abc92f06ad0b863e18230840b0fa4170400d801a030404881fc83db08140f6826089070c3404344818b12095a23fc275038e0bba23ec4ab05bd070618581c088f7155c2924479815a0c7a23bc5dd0e31029e2a480a688e7039c124423d975a22d411e44718b1211c21e3c3ff078d11c60bf829f06c511be5288ae886532acc6418aae86330c6419483c8848309045ea446d8bb20832218c1d504cd04765a18b3d15d100e6525803880d322d42188ae880732f545bd86f1023a0bcc01c804f00d111ae1f183c8883f294420f442587561094290441f8826107a232c2a304cd118e29e81d30a45118641683ce83af28a45c1883503ad09c623a839680d32ac403c80690135010e13885e9008507860f08c9302cd0f3e40583ce88bb036422e445f97aa20b43b18150856317ac15841e380b2116a08cc1e3023111762f4892282a32f5437287b902a1116e06c82990bd20ae2067cb79019e04d2021c0430e6d10563b182850f210fae5bc83ea87af1bc420a402d87ae00b222ac6e7155505460a88c7704b1114e12a8c5d0269114662e8522889f29440c7444d85ee0d0a219c27b02d210ca225c37507b60f22183c37f07020c1a224c0a903f904d61ba8134843314fc04c8218887305bc21c440182d2100220acb8511060e321e2cb7d05b10d9e0e98366804b009c3be8024869310d41a440878cba0f12010c1df010d007e00f80208707163c1c1434f947a0d3a1cac76507290e860ea83a08197032c5e842cd882a0b3205fc0ef017d10fe1a2843e888f0dd41d7411b97aa1de431b882d02351116046811880cf2e14033444386ea0f7c13f44418a7a148a0c8c0910321092e0b4824a84432f545c2882d044102e61ba80b8836b077c14d81b4887f14ec06083e6887b0d1429142b58cae196c04a406780ce0ad221dca3717ba14ec0608350887305cc06644378536077c133436b970a2204526836a84431bc4110414b972a2c0c410814a886b2f740fd8c1503e910ce14f826a886317ac0b243a595fe0e92183c33b04c100ce0ef858b075500b6019802d005e0c1a137c26f04d50d3e3b2834e83330d140cc442b95fe28dc577414982922d1a172ca3705c9100613981d3080110a62ec88f4884f28dc0ca442594a2107e0ca8bdc883b20b4163441b8e7e1b3c38d434f8dde0d3a207ca4b174e0c7a0e0c2750381096e2f2825a86472f7429e8322856b2e1415a836a881b1d943b3809487630dd41d8401b84be006c130440b8536097a18fc8a1063d10263be81f18dd607c2031c5dd160e018a0fbc1f717b9101e39f86cd0e3d0e7e3738acf073d10163a185d70e310fe6566821a87af320c1fc43cb87f60f5c1e543958dd60e52201c88307a1100614f81b487cb19741f243fd95fe228457a43f9805a00bc11f8ab3156221e4374809a86e32e1405d425586ea0952126c8ab0499) (q (ReplayFast.packedGroup 6 0x4265ea8b71044902ae31b81da810f0dd4084400590f224a4002403b8b1605f2016c1d3005900de3198619090900b65e8843310121b4c58082bc802b0034155813a800f2f6c01b86550cb219740d4872f17aa1d8c5c2819301fe2f641ba8165114200ec01b8bd906ea2284207865d03521cbc5ea8763170a064c07f802d082614ec0a384570156220c06c81eb0cba00b42098375081e051c22b80ab08ce154c29d852307ea228432c865502ca2f543b1872f0bda120c043844304fe08142138aef067a0f541ee816d161206cc0f98007025a005409341eb924a08b40ce83af02da07ac57f82c083d710d458382f880772f741a78aff012a07ac42e809b007611e410a842a802b0a5c00a40ab86ea0c6410a8427077d00de0d4872f17aa1d8c5c2819301fe2f641ba880b058a02ac2218205042200dc5ee809b146e0872055cbd50ec61cbc5c2819301fe17b445080d9051608b40558220843b2bfc0f542118a7600b41ba82cd0422202c5ea87630e5e2e9c4004211896e0c3c15741a997b200b40be8bdd049608e20bec413051d05b65ea880b027e2c1c2ee835d02fa0a1404d82410c4a0134108402d8b1600b42008238805b2f6c0b6811b005905b65ed832717b103fe5ea8b85049d00b60168401047102ce0ea876f031d00b6016876f17ba2f641ba876b075a14ec18b4035961a1c62016c80b0e5e2f645ed81a917ba00b401a88a10bda0dd429d8419081e0f9c05984610326093c06c828b045a02ac110403589060fc4186848302da0bdc2218103006e0642016c1a917b62f64397880b0bda22841ba802d17b60c9c5ec402d97aa2e140c9824f01b20ca4145821d149a293c0b28311006a2004016819d01fd08765ea8b85049e064c06c88a1051608b45778af9160602ac10e432997b22f7429d8375055e0ca4141835086532f6c5ea888307a10c9e5ee853b06ea220c0ef83ab06a21cb455442af86ea0f820d4c3b517b206a43b7876317aa07545ee8161031e29441e041a98e5e0f3a0bec03b085101864418ab300c202ea016c2f706ea0f6c4058bdb11060d6c10a80b911420bf418184d3051606a40be8bdd146e00b41f684d715de29a453282ae82fb2f6c5c288830a760d44194837100c2020c04d863502fa07fa18bc1d50ffa05e217bc2f70b1602e215ec7270e3905b6186858702d900561ff801505790a3e1ba853b051d0be608082d108f103d6509892b11e9005600a80f4855f189420a42ad82420be2008c65d17560042135cb53078905f60be820a84731b4c0764037806e11b20ffcbd905a214ec0ff421f97b20b4429d821e815702ac157421d945a289415641dd913a0772008c9690021068e1ba83db089905862c383b0824f154c2a68be6823f026418b41098a760f9a07fcae115aa23d2064cbd10212189410840bd901202d2037c6350445013e43e8bda801b003420784ec804f13dc0b040238dd22b3c55a401194120bb2006c0110846161c011800d17aa155c0ef885d17b208e45ee400d83a6008c3788a5310fe2dec55a807f00de040400884230b0e000442e8bd917ba14ec23a8397086a07d45ed8b0901de00342118587066d0036013830b0916003417180ab024d009e05e82a3004e1bc45bd877b009e1082013c36f004d02f61b1826b06722f42036c50117b5009e1308bd1051a177438b402397b625bc19340118046009c008806d021a2f6a036c87f14a622cc10e401180de01b443f8a5301fe2f540ef85870002103c0d1828d002221fc529806f00da0faa008c02b17b22f6c08f80c916f202f411686e7021e111c008830b124602a422e43eb823e06c45ec401191a2004208fcbdb16f202f451384fc81ff2dec08f40c997b6032409380bd07d61b9c07f426984d2309413241dd90ba0772123c30108d5024e5ee8093048e04bc0d7445581de1b4c5ee853b02ed07de5ee841103ed0fde555845507ed0a7e14f825e8a03289c02840d78132035a113cb11044d0b3e40e82ce844f174c11344f9944e13e227fc37f0616043a26ec1f3188207d2206c4dd012907c620681f086ab2eac1aa449794aa13fa193ca4d064d072618684968197032c5e841238392048a263cb79098d0ff651b83fc897b12a425e41cd88260732015c02900550ac645182b0888b229c4b3844485db227c176444f889e2f72093c12717b5089e4048226846f0d7c57a419197a213dc09f835d0135059e1bb819080972f4411b80da8023234c46a88f5125e036403e8167009a012c108400d8022003227fc6ed01790c9e459832689fb1b9c028c4d300a110861c480b701350c8e210832289f7030412b40718e3203bc5848202808f011c03844d389a6247227cc89f08b513de5e885dd00a513d604a80a104690ede1ba8bd883e3025436381f0865b14fc2c384230a5907062c481c082bb28dc0cb40d197b618d409083b708c22dc4068815d0682149c29f8bd883fb0cb40fe44f396220a420bdcbd9012205ea0bec17d17b513c606c89210bd20912143c1910469085e2a4828707ba085a1a5c38919020d2a277c46116f2054a072c6eb01c90c865d28320813f2c0404f424b8b16092a267c423099d125e452849689db163c169416395fe21740b1449189221c6219bc557066d0816102827e89d7149c62f852484df0a4c13743b5975a0dea1c7c881076908c6441838e82f3) (ReplayFast.packedGroup 6 0xa42ee8b110836000c279818317b20614062800917a21774588841b17aa00942c7828d080a013c45288a305d604f403e8bdb16fa0172027cb1117a20a3420285dd060a016419c4009804a163c5ed863500120a8c13481d1046a081c250813a8013000c2ee8b11083613cc5ea8bdb0c6a2df42ee8b1101ea28fc16b8009093a2e5409e88f50116088c59d804e80bb043431b81e0805300442c78bd902860a8c02e858f0286004414682a317aa00945e885dd17b20c1403588a5113a228c1758157022608b45ed802916fa043431b847280d72c445e884050bba0c1402c871680bb09840ea81d1039e08d40ab822d17aa2f6c5be802517a21774588841b00d6228c1758029021a18dc073805c80d72f442ee8b1108362f6c5ea802500060a44250802880bb0e2404d405997a2177458886cf052203d43a2874117aa28fc16b8b9d172a04ac08b87cb17b618d4090822316760782014c02f00522f545ed8b7d021a18d402c8c9300b9018e01280f2800717a4001404f8bba2f6c0ee86350226078400f89d50256041c40d8304800717741ab82ff0e8624bc34080028023013c00881d517ba2f640a7858b06ea110452888a10785013e0278bd1056200443c18c8b0159013e0aa858f009e2f6403180a717b60632031c04f17a22f540558bda809f05542c7801103aa013c13981a4809f00445e8804f002207545ee8bd917a207e4208829b081612cc08d404f97aa013c3bf8092809f2f440088bdd17b22f54027806b195a022459d877d0efe32241bb837317b60c2c1d0806281132f6c0448411080502265ec8bdb167632b43be877f19122c1c2ee81d517ba152c2018063074212cc33b849d091e0a4c1508125079212c4044406b91420c22027c77f069632245838bd10bba2f640de80ad02262e745ca8b3b0002013c1bb8bdb061621f41d183a1058e11dc09987410e8a0ab2027c001160e2f442ee81d5009e12741858157027a0244116812500d607f2027c34b160e22845e885dd07460e8416380270266067402782b6812709345d280ac811304040fd4063972a2e7445080eb08ee018c05f87410e8a1b6c11786630bd60fbc31a812103c100462c58089002222845ee81d301262f6c5ee81d317b2152c1a68375031e114c230817914a227cc030888300d9024e5ec82d101720f6c1ba8303018607ca00bc301017100462c58011002e2e9c45084ac802f00440448093093e005a049c01117aa022424f8092802f071c5ee8bd905a20f6c061854b149602e445282fb097a04bc10180170815024e5ed80c717ba2f6416883db018603dc452830305fa04c4584809281ef02e45ec40c79496100a061cbd906ee05ea008c08917a2030c5ed8011060202e45ec40c38112030c0538bdb17b20632053cbd117b6029a061cbdd011212a45ec8bd117aa031c1aa880f083a20b4061830106d22f6c17185dd16fa0d2c02c809b094e0a942f58105082206bc4668136818f02240638bda81e703cc04a40c797aa2f44055cbd906020b8c053849711061bc4250810d015603da053cbd917ba12a4168841103ee06bc09780a712d20cbc5048ba5015a195c17640a7814e0c0406383cb030a0afc0a1408997ba0854044841917b20dd42404089811203f41c1821481fb08542c78215011203f420781f997b22f6c0c6c1c717a2177424b829b028612cc0b3c183030a2f440b380c5046a0c2c09e82070002128404a813b008a0126024821281fb022410a8bd101fa06320fac8830bd200ac0af88a505c503f62c78bdb101e2f742ee8bd903f2059c0fa80fd046a0b8c583812902bd07e61588ba706361954128418d842a163c044821517b22f440e385dd0536050c259818c83eb17740c6c183030a2f74208854b018a059c143830b059208ec22c81f5160e04da08dc5dd17ba152c583848f026e080c1648167061504165ea86f1023502260448ba7020a022208dc11b01ed04165e882b117aa0d4c32a80ac811308545ec8bd1042e02240828bda81132f6c10a821701122f42082c1750b26063415d809d17aa09cc13181f9020a1bc431b80f681132f545be85dd0b262f645ee854b11422e745ca8cad15ba100c2088089030a12742478183018a04f41ae88f511e6022c0808223040618d4077839281132f5465688a10bba03d45ca8b9d16fa050c15186f105e60b5439c8089025501fe0ce807f0539085e450830883f309cc0c68bdd095605d44508bd503f204042ee8b0705f2067c092858f04c60aec19a831501b2055c09e822d17b60da45be80588167162c059421582aa2f645ee858b03a622840ec825481572f6c5be80aa84232c0424a4205916a2ba20f9c53b087907ae4b4834108f506ce29d80c108a102c658381a6800f001c174402d820202c2003c007064200b2003cbd9000e2f740d981d3029d06ce0168324802b00545ed41a9871e02520bec76904d5047e08f8bd882db0c8c5ee414789ba2f72091c4af042d03f620b812281af09d406b408586ee0212059c1d307d100b6207858b000e22840168bdd17b214ec1ba81d302f100b62ca8bd908862c1c5d38595000e2f745ec837507be2f6c4508119010e02cc1e6822d05161fdc0164007884e161c5ec8007061a121a003cbdb17b20f7c1ba800701f903fe452889f079103f644182e101f900b65ea8b8501fe12ea003c0070059)))) (q (q (ReplayFast.packedGroup 6 0x6e4015c01b02a9007e01a809a8037006c5e880271142002c2c682cf17ba07640c78bd88037006c5ed800b0b1a0eec5ea801f0082006a00fc40314a2063c5ec401b97b62f745ec800b0b1a0eec5ea845307ad002e02a840f004e002c0788bd10b1601d402a814d0bba20745ed8309114a228c1758207020604ec30e8048802b220c06c84f1077a13d4103400b8b1601540138bd50ed2002c15982a308ca00fc132400b80aa2f5400d800b00e2162c5ed8497003e2294451801505c62f6200fc027001601542c5801b17b62f543b48b7b006a036437884c51106116c0158bd901360dd403f401b80aa009c5ea87690b16006c5ed81510546119401f8264803701ec038800b004e01542c58bd1003e2f6c00d8bd906ea00b201fc28d016900d65ea86350f76088a016c5dd103a2f545be8769029622840168b07063e03d45a18029190220d4094803507de18d408440299142064c014819d007d006e5ea8b7d001a108c3b4858b02ea11942558267003609840c988a1054209f406c845b09f20ae42f58bd906ea14ec17183b90512130c21a80ef025a0be411a8ad90142102404a401f97aa1da42c582cf17b211941ba818908c22f6c0c980d9003d01ee0388bd1004e2f740dc82ce803f2d4c1ca8a3f003e0434195407181aa0152035ca4b00c101562c5805500d6053c5ec406f970a1bc441684d080d70ff45ee4063910600ac09c82b109e2026c03180051476090c4d3899f07520c441364063910600ac278823f01362acc4d2800480ab228402a846f031e2f6202ac42717b901060598273060d00fe2ee835d016100f601e8bd0801700fc5ec802717a2161c1ba830d00820ffc1d9800b007e0c345ec83750b0e2f441ff83b3004e202c2418063007e0c345ec83750b0e0152031cbdd029e1dbc5ed83e109c620044148831149622ac0a583870292288c4fd400b821e0eec1f082cf103a17745ee8045029e062420c853b00762f6c23084e3029a0604000865b13de01ac04a81a911020b7408082b7011100065e8881d0bba01140c082cf17ba13dc109800b08920c2c00082c9054e0254038834904b6045439183f680ab0ed41f04041807e2f64013805500c62f4201ec5d9008200f425a4063861a0dd42c383ff07662f5403e8489058a0aa45ed8bd5058a1da45be817d17ba018c232847d0071018e2ee8b0706ba070c0d3828500dd015601f8bd9029e2f74186858706f601f2022cbd10c3a044201fc0d50b162f6401f8bdd031e29440dd403f97b20dd42c58a3705ca07241f040278b162f64013803f0802000a013c05500b201140138453174e28fc1ce81c900f9009e01f8055004e10040014027861a108c16f84a502ea048c1ba826f00f6009a02ac03f00aa1004001405580b2011402a8bd5007e0ed410483e10872011a02ac05917b628dc201404784e606fa022c03f04e60114183817502d2016457f8a37083e0e9400188a507c1011601f8273073500fe2c58bd9007e02ac229403f81562f442ee805900c603b43648bd904aa00fc188816302061264213403f815601645e88bd904aa00fc0568426807f02ac031805917a203b43648bd9026a11844078477027e2c442ee820d042613dc01f823f0136064402a8863028222bc1d6804704360114165406397b2018c5e880590156028c05c88a1074902e603982d30005028e58885dd1412196c32b8163012a028c36484cb0216084424d818509f5018e031828d018a02ac5ec806317a2095405c80bf00b2030a062c2290005030e03e88a5074902fe02c82108173126c085406397b2016451b80ab17a2018c12a80a7015b1264081406381562f6402c813508c228dc5888bd10bba124443180628157103c5ec80ab114201641d240ab89da000c1ba84a30641029e58382e6812708b41ff80508123161c20c83e680b32f7402c8b070b1604645ec81d3031d01ee1fd807a80b301644508b070261016602c84ed081d022e02680de80b3162c02c4089849201c203bc1d308a501ce186807c80bb01dc039805c80d7196c035407180e20e2a02ccbd900b22f7404481d3029d0226190800300b20c345ec807d87fe055a03dc3d507a501d61c084fe80d7195c06e406380ea23c201ac12b006a2fa202ec87b00ea0fe202ccbd902aa2f7400181d307fe095424481d8805b206c3a0847680231bc439840038022109c5e8800317b200b4008858903a614fc1ba848109d61144217846117b60f5c4418bd5071a0e0c14382e3101e1774588814502bd013e2c5844a805b000c00883f28053078c5ed40038052000c5ec801103a6162c12a8a51032900a6001801117b216240e9825508a62f6c1eb8bd50936043a001c00300220022013c1270659002651f88b5174a2c0457a4003801200445808a3f15e216540cb88a50006112c5ec4009800606c45ec40038022000c57f88a10261000e00483830012071c001801117a20cbc2ee8b110536227c504858f04d212cc19c836d01f2195c013400983722f54001889f00222f44504835716221774197825300f6018c20d809a8007000c0e3858f00222f645e883bb0536102c13484b31622177419c8bdb0d92059a001c1b900222f540128bd10bba2c442c78bd9005206140c180c517b6000c5be83d7114a228c175813d040e04340508637024a076c18583590059000e5e8801117aa) (ReplayFast.packedGroup 6 0x4e00d817504f6004a011c51f060d007e21b801b8036007c00382c7083a0a8c071401f800e006c5ea81df017a0a0413282a3016d006e00d8bd9160e110c1ba8487061a0a0c10883a717ba14ec1a8401b800e2f6c00d81d503be2f541a58b85006a228404d8bdb003e08b4513844717b1006e00d8bd8803f2f6c5c28883123a249404085eb010618dc0b2839880372f6c44183df06ea22841ad891d124a134c2f5801f003603845c2805106660a542788929033618d401d80af04be12740ae80288037228401b8bd50036008a01bc15d0053113c053401f97b6220c48e85eb029a2de401b401b90122f540ef858f07be007c0b0837517ba1b4c1c5801b062a2f6c441835b02be1c8c04280290719006e369880901d2089c05e813906ea163c1c282db113e08b41228bdb0036197c25c4037821a0142018c96900d900a623083648037089c00d402780b63204021402383be162413a82ee803f077c267401b866600dc25c401597aa2e143788635006a0d84218401383a60982005cbdb001e00045e88023170a009c162858903a62f6429f81b9103a11540ac801500162f740bb84a9083204bc0f683bf030a13ec060843b0ed2062401a84570091002e5ed8bd10662003c16281b901c20d7c2c481d3005228dc009801f001600f420681f10e821d1400d888101a1009e5ec800f0b1e0004180844a8047009c5ec8bd5002b00040078455001e162401881c717b60004067802b002a008c5ee401f960228dc5ed8b7912d22e940a68b53003e0b62018c00f02ea00c2013cbd9000206c40074023801e077c20c8bdb0a76131c00084a9004600541df402397b6220c01184c700020b4400784a9116a015c03686e7159e133455a8a4b09b1007e3ba823680272084009401597b6003c5e88a37091a002404f84cf0e4602ea007c00f00b22bfc51b82e6801f003c5ed8bd100820cc45ec8001002a05940158022802b2f64000804517ba0b440078bdb03a601043788bd106622e1401f881d01c20d7c0138ae909822ebc00f816d06d601e41a382b5013a173c00a81b7068a0304203809b02f6282c0294045801e084200fcbd1103a00045ee82d1170a104c0d6839709b203bc22b847502b2054c1cc80a503aa21ec00f403f80022f640208bdb17ba0b4425f8bdd0de22e14201827105a9009e020800f17b62f640008bd1066200ac5d280690919008e5138230801f01045ed8b8517b200041ed802706ea162c027802b007e0f34452822d0516220c269805517ba14ec1a88047001e2f741168883170a000459e804d0126104c0118147041e087a007c00f15660184041809b0c6a011202aca37032d003e29d858b06ea000426d84b708d2003a024c39f00ba026a023c37506a22ba2022c20b13b207fa020cbd917aa01041088bdd008a01245288046809301041088bdd0002012464e8bd917b62f540ef8baf008a2f441978a271106015c015888317aa2f7429d81df00aa104c02684610699015e1bc81eb06660eac0ad405591061364277804d80c20142024c04517b201041088bdd17aa012452880468093081402040478b16021a022c49f00832f545ec800107b6162c02280470082021c45281d8808f228413b404597b200045ee8a37032e2294027404186ea162c1e4403f86060f2201ec6d3013d006e580823280272d7400d400f801e004c0cc403b8ec601ba018c1c7008d006e5cc801a805b20b4232402b8b16068a014cba103ad009e0f281e705f6013a00dca0d15fa07a200ac5cb0bca0682005c81d063900060e98000800b163c14f40018002002c2c68005002a2e9c0c78bd8802b00145288419014d00165ed8bd9000a0004005858d002a2f745ec8a5107b216345d38452802b2e9c12a40058002002c5d38015000a053c5ec4005801600045d38bd90016163412a8bdb17ba00a400d8015001616345e8802717b20dd406980010056220c52881f509320b8c00280cb00ae0134067820a800b0ac409c80630136227417584d5000a0ea430e89a113520712015c015001616345ec8255001600045ee858d17a2009c32a813909920bac24c810304a500a6005858d17b209545ee80270002006c00a800b0b1a2f445ed8bd906ea034c09c82cf061a0ffc1d983e51016294421683c7068627d44f689f3088a00f4014809b09aa118427583910892062c0b8809d00be00c404a85e1008900a606580570115006e5ea8bdd00362f64000800b174e1634229401b87ae2f6a00ac001001616345d38bd9002a063c52880a6802b2f7445083a4800300040138bd1002a002c2c683bb0051005640e80b4800300fc5e885dd004e207401580290016006c5988b39167a16345ed8015004e002c00d8029005600b401f8419166216345e8830d0082060c0c280cd17b214ec01d814d00e628244fc8000808300a4005858d021d0056006810f030606140668bd90076125c4418ab303ea061c116819d040e228411a80150152032407d403f97a2009c01682f117b900b6014800b0b1a0eea015c00b00362ce458382e68053002c00d8b31167e16340138bd1005200ac23282588057177420340298056002c573803f004e2f540168bdb17a200ac005801b16622ce459f8b3d0b1a003401a80e50052060c0c280cd002900a612f82a317b20dd4014403f8036002c5d2802b001616340398bd8805b)) (q (ReplayFast.packedGroup 4 0x2f541db81d3083211042388279001a009c08985eb0021009e01080230b160edc0e9841908822f6c5ea800708e2162c13c82c700360edc0e9827506962f641ef821905c203fc19f8298804714f41db81d30b160d4445083c2804314f41db81d30b1600841db853d0122162c23f840e80430d4445083c2803f0f7c06d401b96fa2f6a00acbd907be047a009c00b00b1001e2c5800706ea2f62003cbd9000e004c2218bad11560dec5ee853b002a0c3414184e108de148a00ac01307be0d0a003c1d3000e006c5ed801f0042008c17a81ab02e62f645ea802d03660052011c437003500860e98bdd003608ac45083a4802b063c528801500cd007e0098bd908860c82009c01306ea2f62009c8a10026006c13d8bdb003e117c0da802100462f7401382c3039a01aa013c45f006611842ab806114a2118a00fcbdb003e2f62011c175114210aa00fc8a1000e004c00d827b07be0d6c00f81b517aa009c274802f0075007e1ef835b1142004c00d817502de05cc12e801f17aa1d8c274803508c22df4212401f88562f7426f808f087d004e00d801307020dfc0e9833a8027007c5ea8bdb00462f640098256804729442724013800e006c13d80231142004c161801f17aa1da40148259007204745ed805b0326026c43b803100ca0df2014c2a301c5) (q (ReplayFast.packedGroup 3 0xedc00382750b162f6400a853f07be026400c8295020208040cf801d012e007a006cbdb076e0c4c0108bd50046006c18684710b1609e416388a5001200445ee8b11001a009c1db831300422f54003801117ba008c0128009162209d4050808d012a06f42e98bd9002a14fc1ef801902020804092801d0cf2025c025402786160d9c3bd800703a609d45ec80150432035c080833f02d5008e2c5802300ee2f62011c3b7062600845ea801109ce2f72010c1cb038100261db83e30042162c0088bdd09ce008c1db858b00222f740048246804701dc5ec402197aa072c0e081ee8023008c008849317b10046011858b0042) (ReplayFast.packedGroup 1 0x703a6003c00080130016162c5ec80170056000c0bf80050479001e003801117ba22841d24007801a00240088bdd1622)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48800010a0000000a4004000000000080000084000000820000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48800010a0000000a4004000000000080000084000000820000084000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48800010a0000000a4004000000000080000084000000820000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 53, 59, 86, 91, 115, 158, 170, 173, 175, 205, 207, 212, 231, 235, 238] 0x48800010a0000000a4004000000000080000084000000820000084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j16.mp hpred)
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
  · change Q7.OrbitH7.ext p d 119 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)

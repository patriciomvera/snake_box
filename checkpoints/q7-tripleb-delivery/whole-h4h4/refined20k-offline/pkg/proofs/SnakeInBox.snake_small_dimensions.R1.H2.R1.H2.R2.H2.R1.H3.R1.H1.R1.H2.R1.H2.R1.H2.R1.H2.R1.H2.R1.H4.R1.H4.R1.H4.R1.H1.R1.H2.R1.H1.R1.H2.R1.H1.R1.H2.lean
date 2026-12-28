import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb8d6a236)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17627c4d893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf0dda256)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15226444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xd7da8248)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x20230440841)) (.fork (leaf 0x1762bc5582b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10ae0e41a)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1dc39857) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x120810)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x14620c11803)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xff5f725e)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a22c448889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xe3dc037e)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x115623444)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de3a4738a7)) (.fork (leaf 0xea1cc32855) (leaf 0x12c651278))) (.fork (.fork (leaf 0x10413f) (leaf 0x11e80c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x4f01e)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xf8dea25a)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x146685286))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x12689c)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3345688d)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x110619430)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd0d9a244)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd619431843) (leaf 0x131832)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e27c4b893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe95cb252)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb0d5a2b2)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x138840)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x128649276))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbdd742e6)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf4de2258)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1de39c5786f)) (.fork (leaf 0x19a2444688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdbdb024a)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2c45682d) (leaf 0x2b5))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10de14266)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021e434839) (leaf 0x13666527e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x121892)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1025fd260)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a25449815) (leaf 0x1478de))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe6dc6250)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ba36c6a8d3)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x118e2a26c)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1d432835) (leaf 0x13065927a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x11f80e)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2102202402803004)) (.fork (leaf 0x1c62cc51883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xfbdf03de)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e638c698b3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x12781e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1de39c578a7)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x11361f26a)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da394668ad)) (.fork (leaf 0x12622c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd45a1246)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1328b4)) (leaf 0x1ee37c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x117197) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xed5d3254)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb4d62234)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x1398c2)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 17 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61cc29833) (leaf 0x126645274))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xbbd702de)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12c828)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13623445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd9dac248)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x10ce12266)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x106a0b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xcad8e240)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x15222414809)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1005f93f0)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a625c49883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1288a0)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1a233c668cb)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x11762726c)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21d432855) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc357f2fc)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x6604c)) (.fork (leaf 0x14227c48821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xfadee25c)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x148689288))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdfdb824c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee35c5b897)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x11161b434)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd259d338)) (leaf 0x1121bd))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xda19416825)) (.fork (leaf 0x1762bc568ab) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x105e04406)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e27c4b817) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xeb5cf252)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb2d5e2ba)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x11ee36270)) (leaf 0x1181df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 9 6 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 31 5 (by decide))⟩,(bitC h 46 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da39452865)) (.fork (leaf 0xf21d439865) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12d8aa)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2b44680d) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xdcdb224a)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023c440871)) (.fork (leaf 0x15a2944682d) (leaf 0x2bd))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x134838)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x107147) (leaf 0xced96242)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1035ff260)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x117195) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe7dc8250)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3ac728e3)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x11ae2e26e)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ea1d432835) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc758723e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12f82e)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a224447889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe2dbe37a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x17e2ec578ab)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x114621440)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23bc738af)) (.fork (leaf 0x18624c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x720dc1a833)) (.fork (leaf 0x1762bc558a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x109e0c264)) (leaf 0x1be35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x112a23)) (.fork (leaf 0x1b22644b889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xeedd63aa)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb6d66234)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x122e3e272)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e61cc31853) (leaf 0x125643484))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb9d6c236)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x10ea1b)) (.fork (leaf 0x17627c4d88b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf1ddc256)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1922a444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd8daa248)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15787e))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1338b6)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d239c54869)) (.fork (leaf 0xee1cc2b837) (leaf 0x13466127c))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc9d8c240)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x12222408809)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x150870))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xffdf825e)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13625c49883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe45c1380)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba354668c5)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1368bc)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 18 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ea1d439865) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x5b036)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x12e82c)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19e27c4788b) (leaf 0x144858))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdf5b724c)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de33c5788f)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x110e1a432)) (leaf 0x1be36c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x104a07) (leaf 0x1408d0))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd1d9c244)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x14227c1081f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe619431843) (leaf 0x105603262)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xea5cd252)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb1d5c2b6)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x11de34270)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da39471865)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12964b276))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x11d88a)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023fc60881)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xf5de4258)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x114a27)) (.fork (leaf 0x19a2344580d) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdc5b124a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xea1cc32863)) (.fork (leaf 0x1da2f4568a5) (leaf 0x2b9))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x10e615266)) (leaf 0x1181d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x102dfe260)) (leaf 0x1ba35462895)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe75c7250)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1be36c6b8d3)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1378be)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 26 7 (by decide))⟩,(bitC h 43 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e23a4738e5)) (.fork (leaf 0xea1942a835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc658523e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2402803004003004)) (.fork (leaf 0x15a2a4528a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfcdf225c)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e638c59873)) (.fork (leaf 0x14224447889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe25bd24e)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1622bc568ab)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x113e2043e)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e23bc758e7)) (.fork (leaf 0x18622c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd55a3246)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10960b264)) (leaf 0x1be35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xee5d5254)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xb5d64234)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x121e3c272)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(prev h 28 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbcd722e2)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1b62ec4d893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf3de0258)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de39c678af)) (.fork (leaf 0x15623c45883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12589a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xea1cc2a853)) (.fork (leaf 0x1da2b45582d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x10d613266)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021e43a869) (leaf 0x13f84e))) (.fork (.fork (leaf 0xae12423843) (leaf 0xcbd9031e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1308b0)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe65c5250)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1da3ac668cb)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x117e2826c)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21d42a835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc4581300)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x6a054)) (.fork (leaf 0x16629451883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xfb5ef3dc)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e27c4780f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe05b9370)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c4f89b)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x111e1c436)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e23b4668ad)) (.fork (leaf 0x2022043c841) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd216424809) (leaf 0x123816)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xea1941a825)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1548f8))) (.fork (.fork (leaf 0xea19431845) (leaf 0x106e06262)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x10d197) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12a8a4)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11a804)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x11fe38270)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 31 7 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d239c718a7)) (.fork (leaf 0xfa1d439865) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xf7de825a)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023c4748d1)) (.fork (leaf 0x15e27c4888f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xdd5b324a)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2b44682d) (leaf 0x63e))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x10fe18268)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfe1ec3986b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xa212423809) (leaf 0x122814)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22a453889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x103e00260)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16e27c4c897) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x129822)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3ac738e3)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x108a0f) (leaf 0x11be3026e)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(finish h)⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1d239c72869)) (.fork (leaf 0xf21dc39837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xc7d8830e)) (leaf 0x3703e0600b91682a04c038))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xfedf625e)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16228448889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe35bf37c)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1722dc5a8b3)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x114e22442)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13224444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x124818)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762bc5588b) (leaf 0x15687c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10a60d264)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b22844c889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12b8a6)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb7d68236)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x13a844)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 6 6 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 28 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec39833) (leaf 0x125643274))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb956b236)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b627c4d893) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf15db256)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19226444809) (leaf 0x142854))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd85a9248)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xea1942a845)) (.fork (leaf 0x1d62bc5588b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x133836)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1dc39837) (leaf 0x133e604be))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x120890)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xff5f73ec)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x12e25449883) (leaf 0x14685c))) (.fork (.fork (leaf 0xba15429845) (leaf 0xe45c124e)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x17e2ec5b8b3)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13683c)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xea1cc32835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x10813f) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x5602c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf95eb25a)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15e27c4788b) (leaf 0x146685508))) (.fork (.fork (leaf 0xae15429843) (leaf 0xdedb624c)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be33c4f88f)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x110e1a268)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf61cc3585b) (leaf 0x140850))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd159b244)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d22e454889) (leaf 0x153876))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1318b2)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xe9dcc252)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb155b2b4)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x1388c0)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x11d80a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4d897) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf55e3258)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe214427849) (leaf 0xdbdb035e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x20238440861)) (.fork (leaf 0x17a2b45288d) (leaf 0x2b7))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10de14426)) (leaf 0x3b03e0700d91ac3204c058))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021e42c839) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1025fd3f8)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa25449815) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe6dc638a)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13783e)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 6 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfa1d42a835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11f88e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x610a212422843084)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xfc5f13e0)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e638c69873)) (.fork (leaf 0x11318f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x12789e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee39c5b8a7)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x113e2026a)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14622c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd4da2246)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xda1ac1682b)) (.fork (leaf 0x1762b45588b) (leaf 0x15587a))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x108e0a264)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13225c4a889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xeddd4254)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb5563234)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x12163b272)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 28 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d639c71863)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x126e46274))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xbc5712e0)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b627c4d81b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12c8a8)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13623c45883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12581a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62ec5582b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x10ce12422)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021e43b839) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x103145) (leaf 0xcb58f240)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x19222424809)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x130830)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe5dc4250)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ba36c668cb)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11762744c)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21d432835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x6704e)) (.fork (leaf 0x14e29451883) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xfb5ef25c)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe05b924c)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x17e2ec4f89b)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x111e1c268)) (leaf 0x1b634c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x2022043c871) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd2d9e33a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x15a29416825)) (.fork (leaf 0x15e2b45588b) (leaf 0x154878))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x106605262)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12a824)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb355f2bc)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x11f637270)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 31 6 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21d439835) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc05792f0)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x85)) (.fork (leaf 0x1be27c4b81f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xf75e725a)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023c4768b1)) (.fork (leaf 0x15e2444788b) (leaf 0x145683504))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdcdb2362)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023e440879)) (.fork (leaf 0x1da2b45282d) (leaf 0x2bf))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x1348b8)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfa1ec3585b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xcf597242)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xbe15c0f817)) (.fork (leaf 0x1622a453889) (leaf 0x152874))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1035ff3fc)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3545a875)) (.fork (leaf 0x16e2644b893) (leaf 0x148860))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe7dc838e)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc728e3)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x10616f) (leaf 0x11b62f26e)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 23 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(bitC h 54 0 2 (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1d239c728a9)) (.fork (leaf 0xf21dc39857) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc758730c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfe5f525e)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a224446889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xe35bf24e)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1de3ac578ab)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x114e2226a)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x18628c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd65a5348)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d62bc558a3) (leaf 0x185703604))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x109e0c416)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b22644a889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12b826)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11b806)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x12363f272)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 28 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x125e44274))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xba56d236)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf25dd256)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de3ac678af)) (.fork (leaf 0x11e23445883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd95ab248)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xde1ac2784b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x10c611266)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xca58d240)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1322240c809)) (.fork (leaf 0x1111a5) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xffdf83ee)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16625c49883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x128820)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de39c678c7)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x116e2626c)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 18 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xea1cc2a835) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc357f23c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x5d03a)) (.fork (leaf 0x14227c4c821) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12e8ac)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13e23c4580f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdf5b736c)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3545a895)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x11161b268)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd1d9c336)) (leaf 0x3783f0600bd1682b04e03c))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe619431823) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x149862))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xeadce252)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xb255d2b8)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11e635270)) (leaf 0x3bc3f8700df1ac3384f05e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 9 5 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 4 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbf57723a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023f470881)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x108159) (leaf 0x12d82a)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023c4778e9)) (.fork (leaf 0x19a2b44888d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xdc5b1360)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xf61cc35863)) (.fork (leaf 0x17a2b45282d) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x10e615428)) (leaf 0x1be3746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x104147) (leaf 0xce595242)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xea1541a815)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x102dfe3fa)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe75c738c)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1d239c728e3)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x11a62d26e)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ea1d432855) (leaf 0x13e84c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xc6d8623e)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2a4528a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfcdf23e2)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e634c59873)) (.fork (leaf 0x16224447889) (leaf 0x14585a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe2dbe24e)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x17a2ec568ab)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x11462126a)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e23bc758af)) (.fork (leaf 0x14624c41803) (leaf 0x141852))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd5da4246)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762b45582b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x10960b414)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722644b889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xee5d53a8)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xb6565234)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x12263d272)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 28 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbd5732e4)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2023fc778df)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf45e1258)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1de39c6786f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdb5af24a)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xee1cc2b853)) (.fork (leaf 0x17a2c4568a5) (leaf 0x2b3))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x10d613424)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d632c5586b)) (.fork (leaf 0x1021e434859) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x121812)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x151872))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x101dfc260)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14785e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe65c5388)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1be36c678cb)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11862926c)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1d432855) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc4d82302)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x79072)) (.fork (leaf 0x15629c51883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xfbdf025c)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe0dba24c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x17e2dc578a7)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x13583a)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x20220438841) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x123896)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762b4558a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x107607262)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x114197) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xecdd2254)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb4561234)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x139842)) (leaf 0x2023846e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 17 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfa1d439855) (leaf 0x12be50278))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x87)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xf85e925a)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee3d479873)) (.fork (leaf 0x19e27c4888f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdd5b3364)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023fc4087f)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x110619268)) (leaf 0x1be36c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x122894)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xee15c1b817)) (.fork (leaf 0x1722c454889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x103e003fe)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x10e1f5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1298a2)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3cc738e3)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x11c63126e)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e23a473869)) (.fork (leaf 0xf21dc2b837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc8589310)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x12620c09803)) (.fork (leaf 0x1ca29451825) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xfedf63ea)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1a228448889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe3dc024e)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x17a2ec5a8b3)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x11562326a)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1de3ac738af)) (.fork (leaf 0x15224444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x10314b) (leaf 0x124898)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1568fc))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10a60d418)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf05d9256)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb8569236)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x13a8c4)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 6 7 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24ac38389c90e09131e49385750ca513163a187d30f75130e33b864e898317bc4768616897f1d2c14d44bd8d862152145c28b1255115617584548977103c49744b99246125c2e185a8896f0b742f485390a6512d646888ba8963154c2d9449d85ba14e42b8853289370c1418082be891b002444488e71225122e49788c711c2121a244c709138e1c32243c8bf125d1216406880f0535120e38c8713058112062a9880f0a6511fe2de89b10b6d11f60828107057d11ee46d88d1082511e6222840a88ef102c23ac2b9056e0a5a239c70b125511c615782ad052d0f6e39683da88df36346ce436d86da2fea236c36d17f111ae1b68bf688bf0db45fa445986da2fca078c0f11629114e0788b1288a303c4588444f81e22c3a226c0f116190c5e18b8b0688970c5c5824449862e2c0a223c3171601110e18b8afe863f0c7c574443f863e2b9a21ec31f15c910b618f8ae288570c7c5704429870e2a1a204c387150910161c38a8287ef0e1c54043f1867e29921b7c36f14a90fbe1b78a5286e70dcc523439986e62912196ca3707320cb451443ed873228921f2c91f096100ee48c803a87c71ed44e787b887c32484047835301ed0f7e3a183db8fa61eca1ecc5bd134a16ea1e8c5090ca90ece15a8296875715342dd439581f624821bacc0d181e094e356825312550db65f7800117e10d5e31286270c5218ac16087230e4e24ea026c92101ee013407e432f80a224aa194c07300dd0c8e408881305350c7e56e82dd15bd0c5e57d855915f9079e575896b15d903c658482e31615039e55880e71565002e0058ac315622acc0f3800b06ee0e1c56180f114ee2a1c54c800b158a2a8455541e79516258c54640f195662ac4536895d14dd002e1d580f1070e2a241bb8a7b06ea29ac1b78a5b03ce0c7c1918329065e0c5c0058d9b1b3227aa005c00b13f10c5e18b8a06865f0d5c5084329865e287a191c329145d0c7e18f8a3e83cf0db452640f1870e0ddc19f836f06e62a7454f8a8b151a2a1c53b8a7914da29bc5338a55148e03c41968323144e28a45118a1703ce2852078ca37146228cc078839487572a8455743998732284c1648a1487330c8c50b43958a2a24821c3ca7d05c229fa1bbc33f06ea29a219fc377070e0cfc1968323147228ec5198a271452288c50b81e514290e1e1b98a4886ef0dbc52b437586ea0dcc1b68a4a86eb0dbc52c43739482000c521436f949e0b64528436d863e0cfc51e431f86520c7c5164329865e0ca450e432f86ae0cbc507435786ae0db46cc8d9713d10db600589f686af0c5c502433f863e0cb4515431f86520c7c50d4329865e0ca4506432f865e0cfc6cb8d9513cd0cfe00589f4865f0c5c501432d863e0c8c50c431f86520c7c505432986520cb46ca8d9313c90cb600589f286530c5c5004323863e282419183291b22363c4f04329801627ba191c31713f90c7e18f83231b2636444f14323801627c218fc9ff062f24744fd400b923227b2004c009133e002a18ac009133a002a175c0091336002a174c0091332002a173c0091326002a003c0091302002a002c0051296001a171c0051292001a170c005128e001a001c005128a001a000c0011286000a16ec0011282000a16cc001127e000a164c001127a000a160c91f123624da15fc91d123224d214dc91b123e24ca14bc919123a24c2149c00b122e0022148c00b122a0022140c90d001509fe480800a84fb2274005426d9132002a135c7ef001509a63f6800a84cf1ad400342658d66001a131c6af000d0986345800284bf1a1c005425d8ac6001a12dc561000d09662af800684af157400342558ab6001a121c52d000508e62958002846f13ec003423589ee001a119c4f5000d08c62648002845f1314001422b8986000a114c4c1000d089e25f8006844b12ec00342018972001a0f9c4b7000d07c625a800683db122c00141e78912000a0f2c4870005078e003848500090786003847f0009077e003847d00090776001847b0001076e0018479000107260018477000106ee0018475000106e60018473000106de0018471000106d6004846f001506ce004846b0015069e2298008830f11440044185889e00220b6c44d0011056e225800882b30f94004415787c600220aac26d0009054e135800482a309a4002414f84ce00120a6c2650009052e131800482930984002414784be00120a2c25d0009050e12d8004827f08dc000412984660002090c2310001047e1178000823b08ac004411b8452002208cc227001104561128008821f056400240f382ae0012076c153000903360a880048183053c00240a7829a0012052c14b0009028e0a4800481430474000409f8236000204ec1190001026e05380048133029400240978146001204ac0a10009024e04f800480d70274002406981360012033c0990009019604a800480c701ac002406180d2001202fc06700090176032800480b7018c002405980c2001202bc05f0009015602e8004809b016c002402f80b20012016c02f000100ae0168000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x24b216bc2d712590d76173835c87cf0b640374031859200c2174c2e907cd05f60be8922906f05dc491406d800601b20b9c173124514ce0bc892282f705ec491422d85ba14ca003c00704590a16142892a8b4f169c49146e78dce24a241ac31512151bae3758928851b0a344954825850624aa411c8bf125d00260048912903f22e449746538ca6249a40dc8c1125d1efe45e892e8c9f22ec49740f981f2248207bc0f712411036206892e8a4b1494490452385b2132a290c52112411266291892088d3193c493443d8c96249a202c00908d100e601c89290932248a1b9c43d080a2b445698ac9158e2a84086892115622adc55283731516142c5464405880a2ac43df8aa1154a0dcc54580b115192066493864d137219420bac1751245205e1388277052d1ffe49788ed0bde1b6a05bc0b9016e0a5a3fec7b313961ee23f7c9210432012407b47ed9696171c5a647eb86c60a5a07ec0fd1241123e16486bd0952123a143c5bf075501864958283050e093c03082be8fcb21fc3efc857139a21423b5c76b146910162028aba884b10946b047dd884a357a3dfc40515791d5e3ab8a608e671ccc53846e98dd224a23d6c1c312da071a3d5cd3b110234f23d3cb990c5a2e6a3cdcca50f0e329a28fc38706b2147c07c47998dae09cc3da47958ba606741608005057d1e4e5ea838717a51e0e5d38b99173625fa3c0cc630e3631923bfc78b12751dde06c896101ad1dce33b864a8e43142432543d787ae223c495467b86760d1425f83e28b07120c39082c08af7232c463893a8a871e0c3bf893a8a270f540b083bc88131b1c1f8c4930dcd0e1e33d892686ef150c497433f8aae16ca18fc1390c150a26144892a862f161c2c4829a83cf0b2424741018b0615ec14d40f18e721cd414d40e792420e544ad810081cb0c0c17f893881771edc4e887b28017079c3b980f1062e0dbc57c831f08120fc4005833f06ee0e1c56c8ac715b62a2c55080e515162b1c05d8a5c81cb299453c80e7151a2a2c5648ac714da29bc07285131241039e5438a75150a2a6c55580e7157d0fc61f88a9515422aa2204caa108122aac560800b15b51dce2c58b2283cf2cdc59a8773164a079c593477386de2bd42258453087f162c590436f887e1dcc2028ac106de1024556477395ae101455d8ab115662b545648965158d10161b78aa115510dce1968a9086df0cb41f88a96865b10143b9877706de0dcc3b5832c8eef1d5c53147738e6629ca3b5c76b124228cc2568a308ed728c40298a328ecf2f840038be28ecb306c0028c1c8ebb30a436b8c2a8eb71d6c4908cd106b2333a3adcccf06aa334221bcd310bfa34ca212c4371aba10946ad4437886e24ba3accd7d062a35fa214cd850012361a204c3f1153610a4399837714ed0fc620487590eae0fc23acc73314e91d5e52e807f14bd162e58b89270b162c623a4c4bf05361b243d947478aae19c430f4243925e090c39fc4bf11711cce536809114dd1cae2ab867109811ca649788bf11821d2c121472785c20afa391c25104e208ea390c69b0ddd1c4e31486270905134626784d1125a108419d8241059d1c3638d89288b6f12c414d42298b6e095411482c08e1724b438589d30ec51c2e3ad892c8e0f067c49c42558b6609542db46ff8cfe15442d946e5994a329c183878f12591b8e0ce81728db724bc45c89d3117d0ece15883b28da3019403381c08823104449746b5925e23ac40288b8828f0bc40a382f68d671ff43ff829a834706840d182968d63198c10589228d5f248c0b08923026206240bd46ad841e037234bc1a300dd1a2e36586d105351a261e2836106f51a1e1b58369052d1a0e1e083c7127119a64958289051a25441aa89208ccf1c8439582c08c9324b434e87c30e6e233432246479242148c11985208c8b1d74496463b88420d7c20b463783d60afa30ac07d01b1184e3c687910581184640588508c1f1e343c587910582173c49d460b8382254c0e245fd90d624a2207c2a5081d12be3e787d91275014e02984af125517d649688b9054a0b5228ec4450a3917ce3a6850d0f6512fe3a684be8bcf17b42f585c58d7e0a6a2e0c74b0d7e1ed22dcc74d0f6910de6ad8d5d086e234c49645b5924e19cc2f786508b5f1a5c21a82ce8b5b18dc49d45ab9012201c14d45a5850e24aa2d1cb5116cd07be5cc81ef1735159e2b384b08b431f6c3de459b89ba187207fc0ff124116663b2892c8b2f1aac44684c88b2b23b424285919056271c417453b8a7614ca2c7cd4505d2351a2bbc35f08290c1e6528307194d13a66898d151086211416040fb9242256407d4091812213a44904571990232422b2ccdb05ce33722b1c88710b5156e6b3855a8ac30d7c206455f8d460b022aec92b07aa0a1a28dc51b1ae1156e28d8d6e85ab0b5449643558fca0d5449545478ace154c25b45458d861b9a2a1c41512f6102a29fc8ed0a9e209a207c421081d14c621381a5082114be2f085328a5b109c20844fb91ea13ea16ac2d313060b5221bcd5b086e3572295c70f134a1c3228ec1a5082d146e6b582eb1ad9145e2ab88268a2b17e42fb829a89ff121445c44fd91da13ee2ab8616848717d42f9829a8473090c11c862089f31ae426244f78ada216a27ac7db0f6d13ce2d989b50b69136638a87171275135e1bf89830701134e191885a8993)) (q (ReplayFast.packedGroup 6 0x138e2718522927f0f341de493d816602d414b49378536246c0f349358a9e187a499c65b0ad21952498c923106e25a40be4925925a091418082d68c6724bc22283768c5f120c319862e923f160421e4651887a26dc328491d835606a4441491b8afa15e414d45af82ca0a5a24cc5af1259098e1a680af0669089e3238499044e20e2114c7050e12098c11449178ae615bc14d49158926079a30ac0350c29023615a80b30119236649684cf11b2244a29dc56f0a75244e496869d10e5244616084830d46211a487c7f70ff20a6a486c69510ad160e2c1892889bb1374314890b8c4226cc30e49058d26133241dc7f7120920e641c883b0581242634a84cc920f15d4431885a920b1a6426647eb86c21faa30ac2070c29240e49688e711b601e416a4901806a02d40af803091ff24bc21381ab082114c6298892e91fb24bc222840b11f706bc0d6829691f324bc21181a9081923a6120823a8cdf19bc32b865091cf06240c6849a8427084c3284141828220f246fc17312e205d246dc189031a0afa3f8c07d059d023604680710fe1234e4918207025605d244ac16b0061223e28085228f970d143e5892c910709e413d8296900700e43e387c301b201f449648019002200c14d462f89b218bc24147c78f8e24a2440c7c312511a7e34f892890e724b43e186448fcf249c2b4865b0ca5167e493857d0a1e10f22c6c59f0b1a194a3e4c0e112aa036a3caccf51a111e4e67a8d0488d733ac663846a8f1f32a465c476b990e325a3b3cc6718f51d9661e8c528ebb30f462c47598ece1d723abcb9f176518fe31f8b888e1f2dd45c446d996ea2e3a2c5c58b16cd10ae2158b428d1b2cac5a1445988562cf2224cb2b16790fde1ba879318d10dd61ba876518a90dd61ba83f708921164602437586ea30fa1fbc68d07ee223c5e5468d8d0a220c5da46858cca22045d046658c7e1e3c5c5463f8c7e1dac5bb463f8b161d645b4458f800224ac353870f0db21a322c5c44d0b162d4a226c42b089a2cfa194c2d9002611c4194442b886e10ac596452f86aa1f9a278c5cd032a1e52259c5790ff20b742a9853d0a5d0c5633283150f9221cc46b890a88cb1a142784443912a12ca1f6c90511bd0f76482863e807b0f7401e422188ca0882196c32d156e0fb43ab8ace886f0cb4221858f1571109621b8424917f344469148bd9a1e348a45dccf11a0122e66788cfe916332fc2f448af994232d2455cca3196522966508cb29143317c639489d98c231ca44dcc6118e9226622f8c4886db2efc1b64897972e2eaa229cb971759002e0058b5e8897002c5ae432d88960cb4549444b951e2a9a214cd75085110fe6ba8d7886df0dbc5a343ef86de2d12005c36f00162d221b9c3ef165d0dbe44b843f08a6112c1b9836f15ed225e1f78b328fbb0fbc59844299aee10a228dcd690a3510966ab84248eb7354c3ee44379a5e10da399cd2b0e6517a666685e888db332c2364565999215943ad8cd48acb1594670479398a21d961ba8c3a88bf302c22f445198121142227cc07089d1d76601844886eb11643ae876518020dd460847658eca307a3aec75d18590db65e8836c888f2f3c223442d979a10b23b3cbc907ed116644784590ece2f1c3c98bd68ecf1d9c5f2488f9762220e5ce8881970e1e3e5b9876b96ca1d665a7858b967611362158b2888872b341f6442b8eae162c226844315de2b2c215458b8b162c6a3abcab50b1f2a3c551439994460e62237ca21073110a623784290eb2360a214c4291b1511be237858f0eb236022c7c4291b1110de2c78d43086e34e22c7c58f1a991cce3998d41086e34da399c58f1a9517a62f4875b19b117a62b28ce488db11b43ad8cd688db1594671446b88d61d6c669446b8aca337a22fc45f08d60dd460c446b8eca309a22fc75d18691146228845f06ea305a22fc765184911463ae8c32889f113c2288375182911463b28c22889f1d7461844498892113c1ba8c12889f1d9461044498eba30ba1b6c36d08921e4c5ef44498ece2fb2223c46d088e1e4c5ee44478ece2faa216c46b085a1e4c5ed442d8ece2fa21fbc45f07ee1e4c5ec43f78ece2f9a1f7c3ef08a20dcc579844887df162c58f43ed87da113c223842d15e10fb62c58b1c87330fdc399875707de0e641f6876a86b3200c29e85e904590d561aa83591241183e3c7860e88ef24bc22284768d2f0b64044869682470b740b4814102451dfe6528ca70dca1dfa266c0010d921a9c34644cb85b21334265406f85b201c40374723924e19dc39044d180021c8a15ec2bd09a121e616c80ab011201ba437c721124d15de49784210aed103e207892e8a770b7429d47f185b21a5a3c4c2e70f121fc22cbc5971255087e1c3821e857724bc15d847889030b74240486785f6256c17a485f8f6a26b43dd41798296054c1bf4177924605dc4b3817881f703ec07f4547901e151a295c52b125502a617080a88827104c497440b881624ba20ac415125d16a62d48922859f0b3c496485780021a32175c2eb12051c16382892a88cf0c5423346518ca2249a326c64d124d1d8e3b1892c8ebf1d7c496448d8fb2123211dc001047513ae048891f09d51d863b0892c909b0b9c3f846ef8dde24a2376c6ed12511226244892a908f1c3c49547098e1224aa41ec2dd02450b36166892c85a30b4449642d385a6) (q (ReplayFast.packedGroup 6 0x46c32d81c0813b027449381bf0d62070410389228237249c2f2811b0cbe20620e0c9270aea193445a887f1252028e36189ee81430b74493850f0a1a0a6c0e0809d10221b4c05085e5037e081c491887f13de24a2050c9270a1e0b74286829b0da6204404e839d013a028452480a3124e143c16e850d05361b4c4088575125221fc0da40a392462534102853301ca028c0cd849a9493046c524439d837e081c4918575125221a443f885a8383249c0e08165013e248c2c086710bde1f9c3298663037d0706097883c836b21a442d411b8142027402d817b0146126a08ac20f037d00be03e892708ae11741f583fd08060e741e28923023620f418181c1036a17bc33886510a2214244908a0d005e045408c8a3d038500be49380e70ad2194c3318127005e1f220e0c3bf01c900be017849a8237027408d83c51246249c2f28a48823707040df811b077e0392527c7c70f860b3a526c29b090a1aa4525c6bf10ad28f651e89269493249c51e4a478a2226c40704a458ce2167a521c59f053529063fa8a3f91d6230a4d8c509136128f633887e69477196c32f8923006e036a51cc1390a6528de28784be8a1728cc0268147057d02c6058850b1241138e28184e2946b23b440f4a339242041404280fc9463036403580da927f0efc49f4a2f96962d340ca819d057d20de1a9808f05e103060ba80c1106d28b60df80cd03852836084810b127124ce33b89328ac324bc210856089ff24bc47684fe91ff24bc506836b11fe1a1a506c92f084e104c20a81a908e123fe23888fe868b0cec1a287bb0d7224a221bc32d086e27e4558498b8a0a15cc2528914859b24b44c582cc936f24b403e89b7086a262e4c582ce9337109c16749938fb614243d943198f8e0d5418c87ba8987142426148b185c60b0244cc8011219112e123844b10ad1f764c988b088d728344c9846a8acb264c2b247ab93361f723acc98d0eb1113e4c6844e88a32634228442b931a22621f7c99b07dd0dce4cd837287330e644cd842a86df266c1b74375933626341cc83748c7f266c1cc863e8ccb266c1cc866487ef0e644cd898d07ee31ea22cc39913361162342c39913361a145d9458b93360e642c5444d93360e64226443793360e6421b432d93360e6419644258f561092399c7ab0e6522ee50688ba9173283445c446d932611b22f4c993198217a2515ca0d19d928a65068cee848f1a7c123892c944f041c01b80e0944b140c3a687b280b705d402d817a8ee71dcc49349c581be253406e499f8d4e267a3afc75f138a1d82511c921015e03f2510c309143f053415f4a1d925612ac4468704898f2e640ff8b9a861f17bc263430986120c3c49c49b7925a01f421a82cc8c9723b42ab861e85ab24b419d82d48b3724b464283070b3516d649385ef124e16d433989b70c95286e1cc899b089a1fb42d14a19840e036250bc6cf142b1f4c3de4a1380fa01fc3224a118d8a254e3e187b483d7036c4a980de838f01dc0f581c693c710d44f14a0b98ae30dc6204a098a361d6c2ad8a0a937b18644de861688971adc35e829a8017266c2258a111672283c504800a94230fbc0054a0f83222c92506cce7101633a24cdcaeb02722bb24c6c98d133624b24c9c9931251282e6bd842894130dcc1b742679252124c20482670dd1281e49788ed100a121a283c50709462452502c7ed164d280e4918035078a280609b8174915b22cc45688268087010c0198030868f0d1c19a49ff93b2249415f4255925611cc12a848293fb23b440288c293f71a3c350885693f32b240868ac684cb0994417404f8092013c49087db125527de19d8334893b0a6c2d585550939089649487c3044927d606880c9059d27ce025852493e31fec4614525806a00c20f8c52503e21482020c033008200c24e7c861139d27be43484f690d724a443586e884fb21d413e883084cb099441349ed81e60afa4bdc929090625ea4f5c8ed022d25ce4b986ee852b0a5415f49e9877e24e24f3c5bf0581279668f8d031a0d1a46348885693c701f44e34713973218d45cd442f885e119a2cdcc89193232aa237c4830e26166a196caa106590e6623780390731278617084828bab2d2c2ea8b4c80b3037402c80d893b324b403c830505a906465a581911699274e6528313194d257649182bf11b600dc498454d92ba24aa12dc54d105e096c2dd491999ee341a124c92d0d3e246412449cf90d217f44d28922939b01dc0fb87ac9397024430b4981867e155c4c049c996e22de212cc54b0c3e09642dd49c7826e06fa4ddc423082d26d607f814708f926c6083892093572e6431c8b9a8c2732943098ca6934b04dc1c042378b3208dc322499f8d26215a112c69f044926765a585cd1699266e5fe824717fd266612082969327330c3e58cc4931b2ff434f8bfe8a6b14d411649838aae21fc19f898183e616ea4b5c62512d525ee16085830d3625ce4d086ec926b12ac49041178c4e24d2088cac9158e044408b82be92df08b414d496b8c5624ea4b2cc9d195d00f60278900807700f401d496390fe0cfa4aec6ab10fa211a442c8850011256631482c092a321a42b6887f10a9252e5bc8b8c929321a437449478dd227143754945925612844438708892312440f3425d8a96189c30f425784ba095c30f42258dce08943774943884e10324a0c3c50a25) (ReplayFast.packedGroup 6 0x125624984951432248a35bc6b7133d25ee2bf892689331a4c24c466f8cde249a482c735120924263fb8908881310244944329801a0ca246ec43911b900ee0ee803a82bf01240af44e38e8a138a4b3c39314a5251e1b082a3048213423afc75f125922e64a389288ca31944493483b8bc214e42b7822c8d1b1cd441d45dd8f561a32041c921010603f224ec5dd093920d636a86d305351f76475881a8f2f23443df46b1925e1a1c20646a58d3a24a2236ccbd08d916fe29e822c8b53099416045a7809603fa291c8d7106914463528983058112e601d829a86cb0d941b38296893b133c2914223869e0cd201dc1c90372176c24e4027804e26b449080b100760d54010801f08fa0214049c92101fa253c07f403b804e26b449083550042007c493851108fa088c049803b12ce248c0138927135a04e42b489290d6212e4287812f12421e5c3d282e10b4e26842d485bf0fba25ec54147dd9256012c23a45a7924624844938569125212e417085a70b7e0b0454889890d1e1bbc241892b009611d2111c08501fd021e3ee88b88077009c3d28929012604dc4918223012604dc1ff83e9012e279c0358027135a0d5400c845d124e144407e80ff00ee273404380e10076087a111c8690ada21fc42a403b8072009401d8222804f024c0138137124528ae361892882bf02b40af85248b1711342c585a303222ce24f3c06500ce070a483c7f310fa241a4c8ccab0acb28ac65d85648f33262421e45c394ee1e6204bc0950136070a035c06b012e070a06ec5c313cd009e4c88a85004e1ed436986d5124e2624338865081af012c1454027812604bc1ff83e90f8e01dc01389630aea249a013c1c3012e035c06e802708e9021e01080190c6e021c05449898bda17ac14d4093924e0ffc1f480931512248c0e2857512c7249c35886d188d2270c326409387d20ffc30583ff07d2025c54486d1124e1424288892101260d5407e80ff070e014c4a78923124e15a44b1409393220ffc1f48a85124e2a2404981bf0d622a4c3dd82a5125a1f0c494478f98c62624632429d85320a7449c470d8e1a0a74495446b8f1e11aa549c9270a1e14345498922952b24841a9805101fd2a4e49386d3053617ac548c9270ad22a3e338865295130fa41ff860b0126081c0df4a858e762a12543c0bb150b0a944964a83854a24b22e2c6c50b89104e497840d131e104a540c92b0fb612ac3844a7f8a1e14342d54a7d92421f6c2904a7b8b0e202442849af8c3a26bc30d41c5837e024c0e24a7997061e9c5c68ba2886f2a8421b4a778f8624a253ac037031a05fa539c3230da6215a31bc1e90c6d185619d80b50c2929c63a087450535148e3a284e50a4529be493829b0a2a143421e49e9878627a23c1cba90f062e0c5c64a6d8f861cdc50885c10535261615284450c750a264958289130a1692474c251054623a24a9c73712a51c4e38989ab0581130e2618926947f121451f4a6b8482299c3e44a6981160f9a533c0ab015a0a5a529c391057e210c5294a63945233ea530c08f0415296e2e087b50d8a14524b0c50f0a1a0a6a46cc92d048a029a439c07d00fe21ca07cc0f712c203e22e3c7c70f860b4a1fec9270a1e296a017c805005d02962e3847e805f10041fa83eb124e00bc16e80a5146e1424490850f0a1a0ff416e829b11b21b4c42b495587ae23ac41848d98d52198e129886687fb143c16e850d0536091c52c80a684170bdc4c282f4814b029453082dd097e249c52e40a7925a0b5c4aa82d0814b00bc1f583fd080610044538663014e2344466812f0c16029449386510ce102964918165078a081c41e838100b60294105466388060fac20083fd124e00bc45380a7119a04bc1bd83c51246194446c420b829e0afa053c92d0cc62554168820b119e09140cd80a68cc724b403e82d28417249c1ce89230cc62062053c92302ca0f1409684d7107a029c15f805b04162062530ca45005e118c1f58401116e298403e892914221b1452882d294c324b4508892894b706ec0db8a61124d1576028855c94a31f1c3da469f811e0bda017c463124e00bc5288a5b0d3e14544968737142224a234fca6314b62944231802f125a1cdc16e892707d60ff4201892914220a6c34f86510ce1236649386708d3f24b439b892302ca20f434f860b014a0e7410388d900fe2334489469f925a1f0c39b88d10d3d299602380fa94c7294453189270ca219c2531c12b1245236649183c500b6287c1bd469f91b2133c32283c50d3e0dea522ca45124d298632d89170c99297e2f288d1118529762f788ed1185296e3698a5108c600bc49687370f6a1f0c4944a5188c600bc49689270a1e143420083f50a12248416e829b0e6e24a435f87c314a21eea52cc6931251295e048808f0e5529261a98a4894ab04bc0df4a5380060b02528c3550d261afc39b8485120a215c495877504a6292641b82f101221caa486c6a910ad1d2646788c287bf0f7c3e986cf0e91044e089820301ad02761f1892a805f00bc03e845708ba0fac1fe84030139198e32d812f0229165e3e985968cbf249c33886530bdd0e7609581c1840e06fa050c12f06f5027e35f890c813b249c050809d02ca027c4918581033606fc331867108d10276050809d025e20f20cdc9270bca196c40c4197832e066c072411b90fe028a04ec927013a)))) (q (q (ReplayFast.packedGroup 6 0x28621180a0966f1f0c36187bc91af235c46a893a966b19dc3b989bf08d12cce61b837496630cf42334b2f900a23ac52f4b2d8d262432595c92f100a249c3ff4b2981f224820bac68b02e9158649782ab0ac11d6e0dc875a801319e40044b23924e17bc5484b15924e15d42f2864c95f304bc41e46a18d421a420dac6bb036929062a8822c88f30acc23c47678d561d9a504c73314111f8e43086bb10b51cc63988a40827b1f8c0044125827a0492573c15105e5174e34c86a710ad17362e685d305812a8e5cc8af717351a8e41c88310b221a8c2a782c0928724bc1558942934704dc545484193460b0201fc033007d20fe41f884112751d6e58a829a8ab711d4268441d8eb6156a20cc419083a24e2545c439119a0dea2c5cae71516162a50dcae71516286a2b8caa30ae10e6654583988c7f2a2c573863e8ccb2a2c573866488b32a2c22c468595162b9c342444d95161132196ca8b0659168e57385a280172b9c0058b6f1701146e57c851a8ab72be42ad4b21954631f258fcae716d92c765738b6a96372a8c63f4b198872108c32747fb8afe21843fd86bb0ac52c5e18b885a934724ac351882b134611ca58ac5ab15971554413411d8a7204e408e8aca82eb24ac3f084a50e09047608e8174962724bc20c843b08292c463558830807f00fc018497d925e10544be840c92b3189c4ac49f3825a20f23b3c8f513e50fde09b842306f505b61bd816d06fd0dd65738aa315160dd43b3878f07ed282657c842514112c3e0f78b82961b24bc1bb81a908e92c2e5d28b710e1d2c26466807d12592c1e3ed86cd0f6d1f463e88abc960b20143f24b038fb62afa580c8050ffd2bfe48b891493af04bc4eb4aa78f7e276c5534afd957e24a257dc155021e0afa1a8c3510809191e27086c88453191c1144125824a20f23cbc92f0e6e1e5a3c7cc4d0f1e313a57ccd6311ee35923c1cb930f0515762ae892a904724bc402882295ef07fc0fd82be828304b40a04ae796c22d8c2f8c9270be12b865708896881724bc573840a92db0e0c4b6837e80bf017c15f49bb888a26ea57aca631a151b2636486cf05352bce497835f125e11142074af189360b42577c57f0fc916be0b385ae8eaf1d5c3ac4aed8d4611ca4afc2f912be0bea0e3c137038d2a361af84231349071e10381c6824704bc0914437886e2a2e54580b115191c4625587e10e212bae3e180f110bd1586210835f0ac225f420a4a4b8e82292a4d2c3c513491b1e36086c705352ba609b8a9e8a63111415284270976265c29849bb86be118c15989ba95cf26542084ae58bc2178c14d4ae386be225a570c5f1124d166649687c30b312b7e23e8a6a8a0f1b142834add8b0e08b2458c30d0f1a22c256dc923006e01540b94ad980721bb2567c107159d2b5e49385e510312b562168ba3176d0c8605887c706420f8a151c2a3052d2b4e01c86ec917704b41bd4095859e025416b442d917610b23acc8bb0eb1111e45d844686db22ec1b6437591760dd21fbc8bb07ed191649688d10c89206e21c881a916322c415f424d849a08ea568c80510fa216205cc0b9009200c2114c92b0fb608a220fc41f08cd2b3e01b87c885530aa439d892c8bcf249c2bc872283b31b142f341d383b2074c3d64acd85f601a41784acb8a7228e225ac92f0e6e12d2562c92f0e86207a561c1ab0572022c0374ac18f3632524e4cba70f061e9c4e445839242014407344979252120c2c184971171275e21a81be902b17f440a880b06f5175e5a585d7169920a641389d710512afe3e186b90f75296e2ec8a3c9483233452045bd94b617dc4b043d78b7a16ec02983d710492af632c866112752aee3e1892887bf06e40db850f07bd2ae600282c092671794499484d8a86213255bc0ed07052ad636187c310bd2abe32b866d0ca521de42e887710b52ab62aa822c95571b0c4a94aa98a1a0c5a4fec5df13f90f6e36683da954f24bc4c6881e954b023c1a682f08c572394315861a91772f141078bc286df22ec1b7897716810dbe1b78b5892ef2d2c5a6897716712a8e63c8c7705521cec49645298872233416945278a4e14a41604a9f80fa081c0df8a9d92f206f254dc9230072081c0be480392521bac40186ee94a30cec5284a99866a0cf419b8938952f249c338858108792a4e3e187c70b8e053416744918d8a1242544c6c30fe621fc430885a8a0b059c4cf432994ce0ca2280c5010a0a0a6a541c92b00a20d3c41249e7831e062c49c406b80d6025c4f380a8809b24841a6804c83232c9c2ee892316aa2d5c0c88b390891294e34087d911e60022514c69301e2215a50cc8ed0bbe045c4ac861e89ef04042d944ad910e13da029c4ad00a624824f9c55710fe209a4d6c07d037d263615487371259129e25384a5104925fe25384a50b49244643f84f6912f24bc211841288a7225c2298b9917362e444bf8b8291231f0c39b87bc8acf22342b345e98022005c1d9825106960bc2227c5e9112110b6216844e87df0fbc5ac48bb86de2d6a448ca291175117e5148cfc88a311444c6845f18951dfe2288c468ba3114462245cf860e24b430985d10b9e1dfa415c91112550a0e2c8892b105e20ac4488253050522660ed8898934321fc40289ee91d3205c14b87eb11d11fc639b8a5e8ad724b421a87f08a0f15ac283430f861e249a4cfc0ad13e5) (q (ReplayFast.packedGroup 6 0x21a4361834b04da1bba0dfc34b0669056e028834f15061c6c14740cb9242105c305815b0a6e08741ca80d1019606fa136c6c310d215d44028a5d10b62314136887b061e15d42f785090ce62cdc3e883d0861f24844348575100a29743fb885b119223142ae826d10f61c9449d8abd0cd60c3a5cac6bb162f21843f98b16960f142458346b7901a1ada327c7bf13be193a5c7c921015e248410c808f069a142a4d9c63515722bda205c3170815259e40588508837106c4b34831906226cc416482f838a0afa411c66b0c3d1fe63fc8555105d06060c083948eaf24bc2f788ed1045184600d8019003a25721cbc3970c2118fe332863f0ead2cc63c08c388eaf1e9c3ab4a7d8d3a0fda40ac81510a11a9635286e689fb201427e447388e624aa37fc7af08791bde2ab898104cb185c132861e84df09bc2d4464792521ae437b86ee89fb23b42ab84fd0c962604132c23504c913c64d584c709e108a649586711242142425586ff0c8e08a2500c671041e194a49ac20714010996417826504ae0b0221fc93514f910c62188b30885310fc21449c78a12271a5c5c08501fd14ce2428a5c86ff248c099837f01e614ca293c52709aa0b021a3c337068d29e647587f10f6a203c406896088e7120c23949a9805600b407d496f887223444be454b8ce217642a5452189c2148243cc2530d562a922d0c5090b4108a649589210cee1f6c1144223815e088a398c77f18b505de01b81768c4f1f0c39841af835e21e2239c4a108e5107e108841e8a97152c3138a78921f246c4b746219352188204fc90f013e0a6a58ec8cd16392e2621382a50a391a7e222869e970f10ec0a34b0f92360a6c2548671067d02ae49080ab161d18362ec89590c192e164668a5c90530ddc47b855710512e0621c88cd08192c464758b108c8f24843238a7c96ef08143e44a798c4226a412e45cb94f22d222e4c5c90b9624ea5bac32d08912dce6378adc8a5b0aac2964b69884e01f40e147318e6216f435f86a906cd2d5e52d855a966b0a9407282f6934f12cc4d34b1f807e0a5a58ec7f514b92c6e3e98abe961f022c07f4a73887628324d3c68d12c11a1664f8cae83332d2c0cc8b4c8ccb2dc43328757161e1a122ccc7c30b32269c3b14a29841e0382278c4f116950ca600980150651146e35f81dd145111460dd81db14e50e9640485e107490db61b6845088570db4215443f8a3610fa56ecb1b19190fbe1f78b1e86df0dbc58f4ac396ae2c721ebc3d907ad2a9e5b4892689ab135449645278a4e24b2442c68111091c86390892694a72cd449347f790fa2b722e9c7f70ba526ee553892e8a6314c44974933834a26ea44cc5091265224e4498a528897076c0ee844a86cf06ec44c414186ce05022dfc7f90b7d296e0558ac29317296c49346bd8d7a262a29dc5eb0ff2155429d43e580a60f9257dc09b15f52dbe01b8107031a01140364b3f87160e3423e4ac9967e03da563c7c3142914de4908a0d0a6e24e2532c57f16d1288e4908a0d144513962f684e50ce213ea088c921020e2992002cac9158e001408847df840e1f7a5b6c387072920fe41f8d148eb3108c206464d841e19320f8c67303e11a16342875896d71b34428400991e200225b4c6710bb210f25b3c139037d2c862118365081915363e9854c82eb24ac355817494d3108420949c78fae2cda4b4c55306b1253650687c88fbf108c4e345a38b461b6233fc7c30d861eea273c8f509ce19fc2ab89bc8f232b3c24d478d82f62534299419183222c723afcc6d16411c9e1c386528d370d4c53445278d361e342cc44f7870625a41be44d589aa1e443af44e980f20afa205c5ab0fbd07b614d81ed09ed0f8649782b308150e4e1f089208723344c68a84e907260e443934005800a149a5a1cb43124105060ae814096cb086407b40f9811e086407c499587220e0a302c6050c0e1d82390c6730e4116fe2ed85be86f30dfc4ca8378943b1a9c50e4967887612ea422c84512cd2d8e62b8b5c96c302c421e4b5f806a0a5a188c7c30d861ed2185c30b062224e2223cbbb088d2d565aa8b1c94d30ae45344313810a0c4c17944f189e22d325aecc6b16411846308892f100a249c577892887c308641f044db81622aaa265c4db09952d6e490895d08fa12925acc92108760bbc506809296a71f0c4b083e296a306a40d582968c2324a4493892310fe1b0c2bf861087ff019c04d820a864f0d5419387ba87f706a41ff83fa969f00e43734a6981160bc205bc0b714d12c062d18b7a902b205442a470f8b461c3a4e9c5fd10a916de6528ca713a616da458cb01125d16462a788450b2116de3c888b0820304042db41cd839a073c1784b0b9302096a216c42d16f62edc5c18a79171a2c2a5a4cbb708592d1e2d18b7b17192d1612882f08fdf023c3f743fb83560fec14b85a984a208ea12dc25b0b51184642888550c221fcc2fe83f6910b23cc4424b3b87220e4c15f4b2b92c20f6a2dfc5550b7d1296042809283cf140414d84a503cd2b7640289a093fb201c35b49a18aea06d229bc21707290e9629b854915b905060d68140872f249c59583a5072e0ea443f89a11251156e2ad829693df23444fe49a18afe2a2436183f70846248c4f789a114fe104c59d86709687023c07c4b3f870e10f2425c84b14fe1ed259ec7d30d9a1eea59dc5f10879) (ReplayFast.packedGroup 6 0x2d5c0188039117109b610b8043177a248421180b900a2218c1af830f07aa2ca41c3821d0ca202c40c281450a82263c1278ae7051d085e5de83531241010e4948223177a248421180b910c60d7c18787c306e209b422e83fb0d7215042d484db0122021402180b114ce0f8c05d82dd0e6a1ce43818aff01e1010e35c87c307aa0d7c43489210846014410b8043006200e4374871b051e093c15f8135073e0dea1fdc26d06e22ef4490842300a20d7c18783d5104a134c05880ad0ca20e1c594808505de2d5c1fd802f0975085e1af85a90fa2115c22e8423124201445ab83fb157a085c0508af9083623dc1df8559141a2db430b44db924201441ea8b29070e19440588185049e0be40a8828e89a70f545de892100a20dc40a2826d08ba088c211886306be0c3c0c284d312da0dec05080ed010a1b145ab44d3873e09b210bc5a9157a0fec25d418592422ca404982170216041c23e813506f60df40c289e884db0dc43e183d504460d7c43480b9177a24840288863061e15d449f83bd0d860f0c2ae84db04da16a4306873715562e7c286850f0e02134a306c92100a220ec1bb8b1300621104177853700720a3c14c86e884db0f545de892100a20dc4412830f10c602e41af8575044624fc1de83c30aba1b0c3e184230b520bbc20b837716a21cdc018826d007221aa26dc0ad09b616a441d455d9242108c1af8b29070e087421e80b10126041c506818506fa04d423e8145170e15063968b1a828b05142ae4371977a0d4c4904185871a061c0c2838b08fa2eb415f4223977a24841af830f02d605a45ab415b890a2ab2067c371030e182a05cc0b91315032e2a0860c81730acc23183d517820d7c1de89290d861f0c1e185fd127e2ef449080af069e15d4028830f0446032c05c8039019e1ba41ca815b070e08745ac86ff04da0dda065c35f04de0cdc2118921015e0d3c231805116ae2d4409780ca97832ef4490835f061e05ac0b48b56977f04d40fd81bc977b142432886729777203c1164ab58e6e2ad2393c92100a21c9c1ca4145828a2092431c5750fe6218c49487230d3a1f0c1f8892100a20f541a986470a3614ec4b08bba806302b40184ab5956a24a2137c2b104dd2c7639b8b1c976715c445248f18ce62eca09ec8f102792eee3388650952b01441a98a949773141414b4bb78e5a1bc25dac87d13412ece2f686508e4b1af43924a778dae29dc3dd4a9d841e2a7241dcb510eb112d62aa883a81ab24bc2f284b481a70354069409f92521f0c43883f1013d2ec649785e511a2193a035c63700d60afa091c1a102452eb603b80a881a7034c0de4b97852e068c091430f861e24bc40287fe93970e1c4e54a9d953a0452362c043057d0fc649486c507e1225607681bc83f307e4305484b8e4e03da24ec50d09391bc63eb85090ff919a64f48380861f0d7c187866914220edc44b46698cd2248442580af01620d4c028824707aa24a43e18bad023e299c43482dd0de21ed40ec86710ca1212e1af830f109628441db8896909724a436183d5125219a44908a5b048e01441a9830f112a118c3e18bad023e0f4443482530dce00e4018829705ba1bc4188884b172d0f460b583d0975b24a4412828f0d721c6c4b9489586a6108c1af80510826091c1ea89290f861b0c4348a950dce047c01c889492e725cc4944bab8cb604525d4c3870ca52e8e1c3811683fb07f40fc82be97430e241744b9f8f861b0c3dd4b9d9242014438682990a6d2e5e287850d12c203c441a88568fa3248402882190fa12a5654a8928938719ac329435d82160d7244ac1a90356225414b46198c32186c4e14a95904a0a3c35c871b0ddd27460d5806e92ff143c286809e80d701dc035466986be19a2323c2530c8e2092483c6cd120d19a63348463061e14245cb479f888224e2334c35f0cd11c9648a805305111bc649489d10e7203c42e283f08cd30c3c3348a11076e225a334c725061e1cec39a89d10e72245c334850901761c842f588348ddb1ce439a89170a1202ec0ec87208cd3091c1ea83550f3e1f6c3348509172e1c844c489290dda21c41f846ed9252108c284845d08ae1bc43908963097617644c4843b0926245437386ed12fe17f414c870d053e164c54a8938972f1bc444b4a95939a0afa541c1a5088a12ea1a8c44106a128460d481ab102d1c96284831112511bc62f886730ca119a60a1814b0cd119862f5850914220764575430f86be15d418746598f861714193430f861e24a22c9c1350c16043c1c0430f861e2e5c39289210e6e1f0c2c986d70f760d54330838704321962330c30f0f861cdc2c986d70f760d54392892100a22ca404887d10e55196649083d514b6205c0b481a905ba2584058892100a21cdc35b854915f2156409d84c108fa024454a4593861e2e5c392892106a617bc5ce83870ca6196433087c30a1a143c0288737048e0f542428a5d118a2a0c129851b12c21b0c434826d155a164c3784b9d8e4a248402883530fa22ca4048872a972f0c3c5558928957b248452d8297005e04140428a9487ff0ffc03b8105010a025c0544a838f861cdc1238825157e1ae424684d9095e21b437745498286052c14241e983d20cd229ac5490a691f46490835316851c9618785090e6e0c4449443d182d20a5a187c30f12510cd609a860a861f1f0c1398737048e))) (q (ReplayFast.packedGroup 6 0x143440c85a9041e0f044a645db924e179448d85da8c63118c49385e5027e10041f5840308ae117439b874b0e9a24b4053866512360c141818921005e174c53385af052e00d401f849b0bb719c43f38653041e1f2406083c11419174e04583288a7b01cc267c02f052d0c8656b86530a1a246a09fc99708c60fd41f58401064218c43238661099e1b5c09f89290002249c2f286651242155c52b853d06aa1f4c178453d911a00042f9891b0ba6121429e44cf932e118c1f58401099e0c843188647124e1794000823b04a6176c3a6888d115a154c3388a428ba7143c24781e50f6e1b7c384453d8bca000429e85d3121d19963ed8a250c4d176e49385db059e01f449645db8f8e0f8c28785da8cc3005c00880150ab5191e00b8011002a156c49546458bca0a6c2428a3f0c0e170a2edc5e500022584286880f0bb518c62678241125914f62f2829b100214f4487448d8cea1232313c631124d0c86267892d00fa133c496800108020fac201892708c6265c190824112590c8616782d10f8e191449483210e9a22dc3134645802e004400a855b125518c648d87228c1b219c2e384f886431f1c1f183210a1218344904627924e246c39189210c4e1e8421e86708c4f1ae43db80b10c1b081c51687908b53249c2f288190336083c06044cf88c61cdc00089270c1a258426788d1101e2972267c5a90802047c26783f5124e118c20183eb000224a43e187370b7a183428489210a1a25842878247040e189c35c832705e2024404785510ce2185c454889f121e21cc5b3462792422924495460d955624a2267c92908c6249c2d48121023e091c1f58403132e090411f8737173e1cdc31383c50de224842a0892b0f860d5430688eb0f861cdc52f8a790c8a203c3d284ce8c1b0514546859300fe01dc509870b057e228c3b48785008e21144aa8824899f133c53645db8966170c2e9c1390d11170e2a9890e8b530fac2d289271639169609b86888abb1ae444841358e6e04d44974545888a20da28cc92910c21512134c34304d112f625e849793ba214a1abc9290d72125a067c0cf0e3a0d5a268c36909a1136e2ed8a4089a71b0c3db80790b8d129e5bc8b93139101a600f8019010a126c17b406580ca01a416844a592561f4c36686ab0e09124e1828085020a02a2218c923078a04dc46d8161030510be2fe886902f5106e34581e68827248408284a4881b20fc6894089924202245b241838f1a248a0c0c18303010fee038814487cf012414b43cb848a236a1cfc921156627e422c43858fd62e5a145c6310c5d0a164958285130e0a2a1b8c20b05ea24ac129887d105901d6006847100ea0f9a1a8ca2f0fda248a07bc0910a3203da18ac92f0bde28d2187c5ef103d0bbe49880c100bd0bb649787430d690a7e49788eb15890a664c68301014d0a5624d80a6851f24d4491426d9246081c501420d841a24a2134c3cb085d083635d85fd078a2b420fccaa112422acc4fc8664814317c43284027804e028413989290dae1f0c106885f0f6a196c18a8a77016217640fc869312e615d413487d10bb224840288355109602442ab86711216185c14080ce843b2344299420d804e1ce439a89170142196c2ec86d103f314240fc85091242014428680b1122e258442582dd041907e61a98920819f25ac38f83568143009c49482730dae02844a9892f06be009c1388277125209cc36b80a112a624bc2e1873b076e20ea050c0a110161ffc0138509124209dc52d86868143009c139850912420144287850d016224a43e1827104ee1b5c18783d503f21cdc53b8355090a17bc58e87ff16322d445ab8abd05ba04bc050896114b20df41e184cd10ae25cc0678253050a2e7410e835084470524142420d8116205a0fcc02704e6142449080510a1e02c449487c304e209dc36b830f07aa24bc5a881f914ee0d54211889716ae0e6c22e845705ba04bc050896112fe29641c2860b0ba6094c4b98187173a0a120fcc0f105ba2d5a013c027125e20143ff41c18d722b1a0c2c1e900d505a61e1845b041a10c20a2c137038104d639d87371505010e2fb8a6c804f010c01385d8813f24841ca814508f9009e49480430bd617bc1478423044617c41ea87c303b2027c39d87bb0f6a02c44b0869302d2117422b835508462484028802712e61bf42d2826d173a04d40fc416986be104a04fc0430be217bc211822312420d4c1af840d08ba12ec0ec83d502d221a43e185ed0bd60a3c028830f052a24841a987c300a20c3c1ea80b10a1e25840788693152a191c04f824f05de061214ac7b70f6a1cd407889170592124c48a896316ae22e43818af9025e169409d81c504d90a3e231835f0846010c2f885ef082509b614f82948447088c49482b30a121cec18842238086176449485090086088c136835507aa0d7c43487c3084617c42f7866103b217ac2f684bb081a106c39a80f10882115c48b8725092624544b184a7049e1a9445c829f05321c3449c89cd057e0e7c2c9416982d205ac23a816902d60d7c187828f0086088c1dc8423008617c41af8ab508190a3e5ab892084db1f0c3dc86ec8447108c2f8835f08c610342f7421785ba11d205ccab706f5010e494826d07aa088c1af8869042e010c39d80b9177a2484028830f05da209414786b90e360dc43e183d505ba2d4c3498a9486e3) (q (ReplayFast.packedGroup 6 0x46420083f50a36094c3e185c50f76248449587751491010e0148923008619444938670808700a449189270a1a258448b8a40805b04fc0148923005a249c23180430002249c287850d12c2000428a85c2808719442fc8043125104fe4938670823b249c5208a450ce229ba016c24108020fac03e82cf124e00a4491856908c61f1c0008929005a046420084d112560f8c4b08a40823300a449183eb0806249c39b88b30e961d3445b892d0232196c03e8115027219c4328859f0b8628da08cc8b70e961d3449380291246245c329867080930904068802a80631cdc4968245053100ae4908a67052e0124073402988060fac0148137005600fc496402d916e16f2015c02907d6100c0a28029023a2a344cb83c507ee053c09f83eb0806164c03b82bf00e216bc09f8019005e065c0148997023a0f141fb82cb08c62a340a78247026e04fc1f5840308ba00c439b89270dae09dc016802b125624a412489930f86254c12583271362182c110820714ea0e544d48119043d00c60198137078a249c103828f02fe01542b48030832f01c414b40318e6e00c444089211426229c391411d823a24a20bbc0630509056603e839d01d1047601483eb080604742018029040e278a08ec64900fe051205dca5b01d1020e0bb82be807f081c4d64029810624ac2318029125a1cdc01f83e30f8624a201fc927005224b4468850f0e6e14342994029832e020c4958029048e249c2f2813f08020fac1fa840308ae11744cb888d0176248452b85d30b5e0f1412289290d7200fc28780b10a1a0e6c24281dd05ba15e42a385c312d20a5c09c8381006a060c08e80f302b2039459a847d0cc60d5419080530e0900fe041892b005224a435c8245078a04fc20181970ba616bc49385e51032066c01f820f001e00d4535810505dd0e6e287850d06fd02ee49385e50afe1c8a01fc03f08020fac1fa840308c6174c345829705ee00bc1aa80790f6e02ec3e382d286ff121414d84bf09990b5e03c89c4832f24a40cb8463010624ac49383df0fa61d0c01485e50d7217cc16b81dd0af2191432942d7848e0d9a0cbc463010624ac49383df0fa600a4123892909f21ae43e287c10be60d9c40789b90bca19b433c892b0d72065c43b857a832f24ac35c87d30e86230c47184d90ef614aa041c9270bca0dfc16b892d08c6065c3a189270bca04fc20083eb0806265c1a985d30b5e03a4007802f0d16041403c84930c5a0b4c49487c70de223ac3a389f303961b0c04180b10f690dfe490857f0e450d9e3a18a4c85af065c4938743165d065e49381970e6e234416b850f0a1a14ca16bc9270afe2a9a0cbc13f08020fd4201892d05ae0d4c2e98069032d0b5e49385e5124215fc3914197805e03a640b8bb8805303a40148abb125900a607487c708020fac55d82d7060a00bc07487c7005224ac49385e5027e10041f582cf00e6205c14b8505124215fc39140e9805224ac20083eb07ea100c07487370e861d2c496819712420d4c034802f014e174c40b83c0832f03a43a589270bca1d3431340e988c603a43da86c3125103a6014892b027e0fac49389970a1224840748505032e0a5c19489270a122484014892b01d2141409f8197052e00bc16e89610a1a143c2f2815706ce10041fa84630d3220d422887bb064e094c3b88acc86cf04fc20083eb125a1a2c0534329878a22ea0cbc9270a12248405884010806022c03740e9924e118c2848921005224ac1f58403132e1b5c1cd87bb125203a40cb8927005224ac13b8509124204fc01f4197832e143428785e505ba258445d83670ee2055a0cbc817065229e44964157919e200446140e9805224ac13b89270a12248409f803f005224ac49382770a122484286850f027e10041fa820b0d1624b44688532807f021404584ce8053249c2318997007e1b5c1cd8029125a24a44a9892d134e0fda04ac9b5124101b64908105171500a6494803f076a0e6c36b8463124e179409f840107d6115c22e8997012a00a4016802b00da00fc015802d00520ed436b8463124e179420083eb08ae117439b874b0e9a0a64053866512360c0c49085db0f2211f41078ba901cd01b603689530d6e249c28685e516a6246c4d380e880db029c493899312421794180830305fe198429e806d13ea11f40c9813302fd01b607383870fce01b4484837e80db126c0cb806d02ae242427b409588020fac23180950e6e1d2c05386650d16248229ec921124e0c8423e85db0a1a16a2190c9270bca1f24073820f070e0c8204ac40107d60fd4201892708c6264c04a89210d16174c05382970f8600bc1938068807f118c1f5899712521ae4318803f125a1adc49386b9125a254c28685e516a6246c3fd80e9878a0dec09c8480807f118c35c89270c62264c490813f08020fac1fa8403132e03a40ee81db0a7a1adc0b386b913262484056803f014e1fec323453d812a174c3458297014e00bc32c806881d3118c35c89270c62264c49085e5027e10041f583f50806174c2d783c1014e2aec58d895316a60c9c05882dd0af20bdc14b80350a4a280407487c8812b10041f584630a821f4c1a282cf012a14f2345c4030ba60c142674661815a00d449c8a0d16ed191e27b83c506f603b424d43c1827e100c2e985af124e179422b845d060a0c0c0178a67052e00d401f849b0bb6) (ReplayFast.packedGroup 6 0x1f6c2ae42d788fa0b5c15f44d18bce12fa267c20713c5130e21d879e8313248c09981890305130650d858b124512b63ac892e8953165c4954497803618ea1f7c3ef16960dbc1b98b27164a25d45a644938372170a243ca01124d1206590892e88e7078423942918e6e2e120bac1b702e903d607a892c85170a4414540258bee009203ac1ab00e9119e478892683831cb40e0441f950624ba1a1c343083d1146296892e8013222c004441b94ca249a1b1c72f165904fe09f8926855f230449740d7855e035a134c07909250846108826884eb188430f40f7870e03da091c363024500f613a803c880718e44d944018e7a1ada13bc2770a090ffe0dd851a87eb1f7449743eb8046007c1a843bb8fde24821d8c87d0fc50e8643e8b9486fb23dc22287968617039418583358b3224b2110c381044205ea10fcaaf124d027619a89290dae249c2bf82731256221c13d8331065609e41d888fd013a143c286832310b61ea43d7858f12c20b740468882813b249c10f86d7066a09cc495827b06620cac13c83b111fa076c49481bb013a248c40887fb07420c7409b83fe843f0cd413d8331065609e41d888fd100a0cd4139892b124e24a413d8331065609e41d888fd0afe221c36b885b043e249c2bf892b110e1c8c54085f90bee1b8420d421f9242023c19a89290dae249c2bf82731256221c42d8865014621dc1f5827b06620cac13c83b111fa1fec1d083bb064a0ccc1be8927043e17e42fb893700720a3a10fc923124e10f432686790cda0f0447083f5043e24cc36d43ff8e9606ec0ed81dd0d6e1a9c1bf892d089612644ab837a87eb238424589850fe224b21e0c3c112550fae19a827b04f2068a1e0c4d9095e122219ac33512510df602984a90a2a2b2219ac92706620cac19a837d0c650ed63968ac686fb15fc582433590162bba02bc28d00ae2092026c921011e0132190c8df12450c3e21c82ce85ef0c3c49742e98c9e24ba165c4350482169214cc35f1281092e34189e705d109260b089228443016c4f6421f925a04dc03e843509ae016c16a8afb037906be22d8466813324b419d8073035e27141698099143d06be496833b00e60b3a0bac92b10fa05d20d3c24106f9065e39689c682b721f453f8b6a827f11a44df843c823b248c1038137051e25c40b94119892e215207ac07b01bf0c1416940d780e606ba056c017002211d422282f080d70d541a687b6808f2d543f68190808716044934033911a1c42014c92f0bbe23b424340258ade2eea00dc463004a24b401489230036249c49085090ad21c8c2fb85f914da24a2012c92700362484284802912460094493801b0cee2482012c651116a009409c80ac8037249c00d85ee805f21fc40280a2803700cc49589270052248c2b4840107d60fd42018043019a194c107801b0032007c0108105010a025c03b83ff00d602a457b88ef0e8d006e4938029124615a40218653041e03345b08a5b0e4600cc495840107d60fd42018997005e03d406b80470036061406f404792560d4c15f847d008e295c07f40f5841e296c1a980f506a6023c08882fd049e061207ac0df01ea0944127829708fa295c2d340f586a6295c17e40df8c9607ec19a40d79256205c1a9824f029a054406b855a8087249c3384033924e00a449180330086249c2f740438ca219c2019c9270066046401489230ad2010c06f89610d6e24a206fc5f70901010e0198043124e118c0148923023210041f583f508061424058850f12521f0c35c85410d6e0c9c4b0851514ae14e418f80df03d207ec338864a81bf142c04a838700a6159a019c9270a1e1434242802912460fac201892d004a01f409c8032819b249c2f287e6813b0c8c43484ac80870464014892308020fac1fa8403124e118c22e899701be24b4013892b125202740668b030bde0d5428680b10a1e24a4013892b163a14cc24286b711a2258448b8aad02720c7c021855512521adc48b8091011e03d2021c0ef0126042402140f58bde24a43e18533090a12d4476815b0a6a130446288c90c360c7c33584af0c7221b41ab40ef86aa1f4c17b40df80fa037c45a80291246249c3388a450ca2143424240df8052248c1f58403004a04e401940cd804e2afc49540ad8052248c1f58403124e15a4261807d1755009603e8024813b009c3e1809c8087069c083810b15f619a2012c0250052248c1f584030067262c08a8b22805b17943a44025924e00a44918569027e065c021802d08020fac1fa80ad004a01f44938305010a01a416882fd1252091c12985ef14960472012c02f14ce100c1fa83eb0052248c03e80cd015a174c2008463004a00cc18080df05a203d44948143029618341424025815a100c2e9807d0052248c20083eb07ea28cc0178297004a03bc52b892681df037c10f4025872a00945148b22806711f40148923005e0afc14b803301c2083c59140cd924e15a4066865f041e196c0e140df86020b440a182fc815b01f408c840107d60d541a9892b068a0b3c169814d0d1602b408c8355124e0d4c495834500fa00a449185690806037c07786ad0cbd037e056807d043e039c01280de843f11f4066898b1646083c5b44197924204fe49385090052248c2da40438086249c2f74043808606ec09f86a70a3624a209fc9290052248c493856908c61c8c0dd81db03ba))))) (q (q (q (ReplayFast.packedGroup 6 0x155c376821d11da155c33886870a1a143c2428929021624b4000874b0d7e0a5c4fd815712561b1c50c857f130508764b0891b06b1085649486eb0dd2091c52741e98af208b42fd865282af143428784850bde0b7451b839b14ba055c12384390651042e49487c3005e042a0a9c3d30809042e286892902a607a410a810b1252100449185ef11da143c39b8533091a1ae44b088c9118a155409b83c50a36081c1048320842b248c0b080b112560d4c02883d50a122c74286850f0e6e14cc3458a8d087202ec1af83c50312081c45d814f16b507a6491810b0bde23b4395822f03d217bc2ab86710b86100444681511236096440789810a060b0441c8843151907a64958b1d0a1e1cdc2998a8d090a10e41af8137078a296c10382771516053c0e8800116a216bc31c41d18ce2246c43f86f6838f1c0c11041538a1a143c10e4151911a2c3a085c10b101a203c4b0410b8e6e042c2f788ed0872230a085c35f034a111400d88ed0162105c15b82b30572142414887f1070a155c08580b1003606942228417056e0acc15c8509070a155c33888ed0fe2143c28685ef111a24a42008abf12c2246c487835509620c7c02981d11685042e43f892b06a6044433881e9038e0afc085805312f616ca085c92b049e0d4c0478b4301fe0a1410a821b03a2042c0a5815302a225b422a89e8838f01b40e3805309e6248a1c2c501070912ce2d7855c805b14342878485096628dc016466b867619aa363c0d70d8e251c0d680e90e111c464028aef12510e4e490805107251c2e127814d05e51c26491867101991c161598b8e8e07053c1bd45018fa20eec280892a8e0324ac26c84af108d10fe13b843e8a030d5457e42bb8e6e0aea0f8c9210a0207c237ec69d125113e628484f886d717f4357413b824e04ec1b5883c852b24b415282948de317f437746558bb2195c32a46c78036261228ec9290d8e252220ac92f0566118c20a44b780361a1c213851c822b12dc03e8115152118be542855f931a24ba281c88d0e56192c4768557130208d412c855f106513f65ae875f0f1e1d92250c87f09f910fe1a9862e8867248428184e1087d0ce60ed81b70392249c2bf89610bcd0a2e495848309122234250882a84130a2c41184d8835f10cc1048339035d02de00a8013016d087639b821c81ab24bc06a89df0f2d1bb621c84210052121449746e1816210f22a8c87510ba216a07ec921069a03f225bc551096d19f6652878b194d0c261e2851a827b222433e813c833f067c184441f8846107a36fc07d0db7041c071c03701c51b4608f8aa48d9f24b43858761048e268a364c5f9111d0aa615487370d92257a345c92b04a209c441244bb96721fb434544118822265c25d451b86be146a2efc8ed0bbe201401d873e8b2b08b409c84d716761652364c30112591b162bf887f10b51ade05688fa8d6b15fc54446b38fea00b2352c31913891a2644d889d0f1e316a0c8c191124e24842f886a4895701441ea8824885b24ac255888d0af21acc48d4191886e0644216892713f22c9c344423d925a08f400e46b392561f6c35386c90e0918be14b8475168902b61a9808f04a202b2224c437089116b6123837a85171c5c38a828b0b5a18ba356c051069e2ca2352c57f0e450076011801d052a24b234dc2530d4e1a6c49542fb8286053417d4699943a24aa345cb4116a9148649085010a420a6a344c5f10afe1c8c5598aa1098110b60d28baf0859029e49680e5014d19fe41a85ab0c8d070e03e81c316d2206a335c09d04c50d6616e84b706b208b414b8923027214f21f0c80515dd0bbe497846307c1036e06d8a3105dd11e6497846311f611e2334cb91174d19964958c4d0f022d8a32ac66b0ca919864c682a51375197e21c8b09059d196643e86cd10b1158e3618b16893f127c2b146238582256426f86228c9f1edc4ea87b48b7f161c2df46478afe21fc428444b901a1a9c22546458872108c174463b94d224ba203c485080d13d635c84f4849b08fc1264639838a0882319c42314a907f649086770a1210fa0fbc1fd03ee07f40fa856683ef159c0fb82be8c63108459d862d09ae04cc15f462d848a2652310c92d09d310844ff40df925a01e406f435d814e0d241a0835d05a6052c274460d924e1424328460180420b5a2f9c0af01621eca097c12f002e2d4421181c486432b6437785fd0641179e33887988bb703c45a945d396a20da41bb45c38c3e08d430b44dd887210d4211892d0e6e0ba2061c1b70b8a030a1b1c80706c5017e079805e88df137c3c2877c822f24ac26e811708de21022dec8070da621622d4cb3f1419169e3e985998e5a19fa2cbc2c305ad164e5168af08b17221c35987e28b030cec16b4323864624ba2b9c04501cd15be13d815e8acf0f3c1e989388ac71c64244455d852e1fac4f9455b8aaa2ab4300861e8a7b090434445399346053c4d245358d9a158a143c87f050d14b643e8b10806700cc4944495900a21f4428448f925a0a8407a43b58be20ed2203c8eb07ea270440f43df854227da019c033124d0ed6203881e83cf0e1c09f40338d9e1d0c2878a17076a16240198921125a1f1c03e83df015e125424740338d5606ec0db81b903ce1b7c019452b8be2179426740c38ae6245205ec0bd01860b3a28dc24714f9142e01389228a0b12ac44684b089f3) (ReplayFast.packedGroup 6 0xc5c556405f81e6017c15f440f854a0d7c24b840e882f248c49683c5031213a2208cc430eb9101e1e283f686ff23b428b41dd92560774495880d120a24a20eec927003a07740dd892d0cf60a940ed837f048e15aa151c2a70545043e0878894880b064c5d0405b92460f1402d405f80be015407f4403863e12ec59342039672080a1fdcb73070a1e3c62b43ef8b8a1a8414d43ed92460f1437143e78c3a16c430c43e5925e069412443dd9242041c2b9431f863e2d54561897708910efe2ec8a3c86cf168c56a836703de0efa1ebc92d054227fa1e9c65112450f4602885b2855f0abc1dd43cb8d3a1f0c377425988c609621e1c7d30e8a1eca1dfcb830e1d0eee3388616876b0d541a687fc8763249c00e85ef08790e762bf843c87372d4412443998e6e24bc211813485f70bec5aa8ac312ee2dd2101c20316822b0c25d8b2716e908461908b010fda2c9a0e8c00b06b2114c0e8821083d307a4493439384060e621c2cc7115b90dbe3bf868886db1dfc62e436b8ba21a221b3cba516910d8e1f78b7e86bb0dbc5be435986de2dfa005c36f00150cb626086d8864313045bd431f886e177218cc4370f550bee19685dc856b101c49742af8bda17ac58742a98bce249a149c5d3125d0a460ee8492827704ec4934115900e0452142c73713dd0a0e3a182a884bf1ab4490425b8d521a6a12cc2a10cd5095e466865e8497201452e424995c624ba0dcc7f30761030e0dc80c283bf077c23941a7834e24ba03ac075124d02de15a80b6847b104449741f390160ed2097c00f025d070e360836282eb06e40ba415d8fae29c43de4047975e10dc3d5836f12422acc0ae89f9008e070c1b685d9088e07cc2608a3d164d08be35c8a14842b15d4434811881f30d3407c4211888e0db2101c32d0f5507ce5bf8b7b0f0507465c187a70cd1070e0058b7f08a5069e402831482bb248455989f9073105662f585ed0cfd055e21c8423055d054e01382488297053c11041278af2049a09dc5790ee5049e33b850480eb196c58a4013802601d208ac6cb1219042e25885530b7607cc12d41098a7a03a2082c14f070103962868961106a2432071c4ab1255037e19480e881bb250428540d180fa109c0d4839c811321fc258401592420144044400d802a00345a883fa817704c415f847d01c5007600e85091241029e03e839c80bb0f140c1401d803a1c42025c923025a057445d83cb03050126087860a805b037c4964025831211f2011c4210c5a20c200ec10b125a17bc47680b10a1214342878485084e01f4082804b12c2155402e802d00ba02c4085892d009625842aa810514b6109c286850f090a142415285ef11da02ec00e84b50a760d7c48b802501ba037c09c892d14b602ec20982dd00fa109c152801b0b2a0afc1e183bf01a20c7c0de83f9041e080c329838702a60394053804905a50076058810b125a006c2848a5b020a02ec209805d0096258416e807d084e24a415285ef11da248c103816104222b3c1168115125a081c56786b900fa296c21382a5004608f4180801d1526053c14b835d0296185401a84c501c20bec084843b0882130c2b3824a822b248c0b0820712521ae42aa88db057e0b8c098811510e20daa08aca9b042a120c33885c2805b295c338888d1236243c19f89810272014c07f89b1005a194c1078a9d037a100c3a340df8602236206ec509016226c402280931396039a068c1fb021e187c30d81a707ce03da05dc2a5077612da02ec04b12c20b7408289291256017402883d50d1602ec017892280bb012c495850d0a1e12142f788ed00ba06940e8405d821624b4287804b12c2155428684850bde243c09c891b14b6109c08a892304ee055c01f404b820a042c49680b100fa296c213850d0a1e12142848929054a17bc47681dd00021d2c35f8a5d13f608bc495805d016223b40858929125a1424286850f090a041411786bf0e961f1c19d87bb009602c4476810b125a1424286850f090a0414117892b04ae0f543a58a5d084e0a942f783f9125601440588509072624b403e850d0a1e121452b87470126180c4d880d10b26070c2a48af680bb17d424c80df06020d9c42b82530a8a037449583d100a20f541428825102e284409d82bf08fa01740f540dd94ae19c42ab87470e5629242e1860307f213ac0ac84ef1246110c2b480dd08fe0f5c02983e5102e03fc001847d15ee049c3054257925224b435f874b06761f1c3dd8485045e24ac4fd8a5d0002296c21385ef0ce2155c025844507f21d1c39585c30c0609fc3bc84eb02b213b4277846512460fb422187e90ad20374585847f11160f94100852f12e60a4c34a88dc80971d2c52e8001054a125c2ab867114ae24ac2f781a503522d4450887470e56170c05d804b0506180c13f877909d6248c04a825709da2c8c0fd83dd04be18f2117c6a70aae22344134105821624b403e850d0a1e121449482a506a624ac35c81050e96133418c8498820b042c4948353125624b447685ef0a1a143c242842700fa0d5435c89610aaa0412116c923059609b414b421d92e60c82082c6711236243c3298139041e182454e81bd0e8e170c31a828a805b2234287850d021624b4476802d06be155c24285ef1362041410e83c51316248a10ec21d0d4e209a10ec961123616520abc50d0a1e1214085892d0bde)) (q (ReplayFast.packedGroup 6 0xa8404e89f6805315cc01440318f8e0cec27a4029808e00c401487d112561fdc4944031806200a43e8804712561fec49440318ace248c0b08497125201d42b380290062248203ac92d00521f4449586b9008e179406a87370f860df400e87050f6900c6491816104da048c03e82cb045a0a8c5338696805728ec40c4029808e179401486730afe21ba014c047005217941fe85df008e00a400e80748053011c062892d00520a944c681a680530314491856702c2125c4948029018a011c2f289210ace24a4476801d1456047401588b312460f140b0892d084200b4012801d092e15fc1d8864d0c22024c4ae849b0f8e0b8404284d300d6110c28f825300a6014443f853f09d612442b040298062069c49685671246058424b83c51242011c2f28757100a15fc3618551059a10e4298802d004a02ac05880290b06039c32980530cea0f02055c5e50a6210e421e864d0cea18444ae857b09360214269851f0f9e0cba018c921125a011c057833b0eae069c166843900620b5a015c9210ace248c1e28161125a1084016802506be011c00e85e50d660ed45288093082e2764109804500960e1c055802a823b24b4210802d1246058424b8921069a02bc19d8b5b0a66105a062c501008d00a647685e50c861904286850f09fe121425f855b005102f649487c306ad011e4c580468127248c0b08611082d01861e38342808f15cc023402b925a0a94490892302c20f1424b8421005a00940158241052a18440c683dd018a02f2023c061125a24bc2b3835f008e18ec4918929078a15fc04981b91256284428940938ace0184496892f06be011c31d892302c2248452d81a90459018649480611256047420d892f0ace21f451587c30a1e14342ec8a7f078624144b08aa9086e0e9442d813912460f141af892902c2081c184814b13c20872045c92f054a15da030c5671246011c497835f078a248413b851304e20e6a023c92900c224b41838c950ace24bc045892b175e248c49089f9164e2acc17d811d08362a841908383190a31341b983590f06111c398851b193a32bc3c08047114215c44528cb708da113c04983550d72176468181611aa230dc62086650b36159422f8d0b117e15fc43e8a7f0a6206e442d8cf310ca33dc68389e51412224c2438d190c2210341c887151289024e2b3892f00c2248c0b0892d054a108401684970bb2106c058841316b60afc10783dd070e15fc329408b92460f144908161125a0a94210802d004a115c22e805104ee0d4c4a380ab052e04b40c18903031e062c46d8341127202140d940619252248c4908567076e057c1d4892f023a1f0c361808b0c5e11d4188832705ba02c42b1841300c1022e08e892f1242022c36187c30ace248c0b08497078a115c22e89970bb20d4c1a4895b00d60c9c4958a7f0a1a143c39a80f1078610dc2aa8139030606340c7818b13ce1064261816d070228841c783708117022c058841a8117248c4908567076e057c1d483c5125e115c22e89970bb205842098061083629fc286850f120a0a6c21b82dd0272060c0c788db049a0a5c045809314e6051a030c92302c2125c1e289211256038c1288051049e018446d80ab030604b4074411d8ace24bc245811d125d122e49182991256058424b83c506be2484057834d0826118c159892d0a5e0cec4fb8421009618844418107008a02aa08ec567124224a43e18923015e0d342098161078a1b0c24588610d3a2d3c08e448b92521f0c49183c506be1b0c147814b06122d3a1e0c92b0d7224bc245802911960f022b0c56112550e0e1c185ca87d717542eb83ea8ae715fc252456b8042007c00c80af0b0106ce0d9843b16691576372867d0ab9159e49486c307ef191c53f841a8297248c2118207026e273c0a583f68ac727f45a9456189062bb4160455d8b92173a2a6c6730a410b5e49083dd05ad14ce109838707b900165c68321000a2c02298c65713850b36476874b0e9a0c5c40285e5070e079c1d88a370ab6281a05fcb9b0c6a2e6205ec2cd017a02fc498452f8afe06e4494451b96e62cc41fd43cb879624a21f5cab906a1082e152849b04150f9e2a6892a800b0fac00243c38d1a21f42df8563036e176a0f1c5d909be18a41f341e18a1a0f0a0e0c9610381032e0f081e30195145e47b85c287df03c41f740f981f224820dfc33b127a09cc0df450b8b4607ba27ec4fd191114164b582748a071794497429984e6118c14c44f782aa13da24ac2730a2503de07b89ae870b1cc41c243fb98820fea08ac72f0229058e0b181610929140639b89ee87f70db41fd44f38b5a25ca277c3c5125e0d7c1cd812107ed13b643e8a7a89d71d3447684bf090a2b2a274c6f30df61eda1c1c1a50a610d961b28382883f107c49744c592460a5c2d7826c87370e6c49744bb9252059c4918927059213142f88a970a1a12ea266c1d90bd62baa262c927008612d433883b107720922260c4630ac112ee2d5811a870b282c1c241ef83de2b5225bc921069a2d0a25ac92902ce248c017892e89630d541a68abe853f202c14f44ab8f36325464c44a5924e1424529449980fa266a24bc923078a0622249c87d0949067e5a58b4d0332067c1a84473884225f21e8c05307a111961038137078a11560b08a7488932ebc49187ed164a07e44c5444385e6263c17c44378536) (q (ReplayFast.packedGroup 6 0x347c196415b9a3e1cca0a9cd1d0659052e67b87948283310c1b6413d8ae20cba091c1b90f050476468830e821325cc56988030bfa234a019c1090065032e2ec80ca822f26241904115823a249a086c2d7124d042607c821081ff2d2c5a681990e0d03e60c7802881ef155c479868104c9039649780e5103d00ee01d892e81cb276c3df40df83722e3206ac87f0ded033e26f8629135d032e47a85570ce2188a05ec3070d0902a62a68920813f0f241bd8381029e0e2415f409996e22c9418f8b791246084c2268ad5098e2dc41b38ad513560faa049c5ef0e4101ee49682a500f60c141684081849e0a0a03cc5ab0fc900562b6801480cb0e1c1e8406180a60402028c6130aba0eaa025c921045210cc216403b8fea0c52019c0330076142c5028212808b1a9c242888d06fd00ee0f7803397062e3456a84f106cd00a618c8402804b09144db4023925221a43a7875108110066490834d0825005643486c30979000e0018029002a065c4944015804a000c0148019004600cc00a80330052000c2d38928802b24ac0a98027092e248c0a089291242014410c872d0f861b0c00a4033804a008c0148003003200cc013814b00a603e2019c9230532052c02980f880470094091802900320d7c49080030e5a17640198023124605841e28189007624ac1ea805112521b0c0e185990622258455483550f9a1f540588a7f0aaa2ab42a88139008a11f4393865d0c82027a022c54902f2088c1bc403b806600a400185a71251008e01488f50e5a009c011803b12560f9c0a58b2b0fa61aac59e8201022a201c348846f0ea61d5406582c0806700a447a8003093a0064012804512460a6449586ab10fa24a40e1875b0065011601480250006009c01d892b006624a2012c029000600940cb8928804b00a400180250fa224ac0a586cd09da014c07c83db03c2143c33f40258052000c490804b00a2009449488f5093a176439686c303861664188831706aa1f343ea80b114fe258408c85510aaa21944b580f7013d00960258929005223d4001849d0bb21b0c0e183170232219442e80250f9a1f543d4896b03ce195412f88d70a8624ec04882eb0c5620744108850804b1b0c0018029093a070c18b811910ba219447a85d90e5a2cdc287896108160c842aa887b00c20e1c022802480c3000c3e18921069e02bc02885d90052097c1ca8091021a26bc31280cf109a25aa025c029000624ac36684ed006624a2022c5fb04e900ce0e181c0804b0e1c32940238daa1b4c24e84b8800700a40018023053e0d7c28140238006202c577892880070af400187d10045006649785e505d9000e01484e7000600a43a181a7003a106a001c98b004624844918123125e00cc1e28277000624b42108923004200940258470800724bc091898b1246008c019892d125205841e286c3005223d4490805103c6018424b84210bb211f420d850f0a1a02c453f800300320df40228923125205841e286c300320df41a0807906b61a943a08a7106420b7409c810909ae060c1bd808113ce0b140c380a8808b03fc0328081055a0b0c06f4003805223d42ec898b12460afc46d8003006e28e4190874113f601145d182c080cb29fc05888f5072a03fc1c3809100ca26f4123855501c900ce49486c307ed009649682450049008e014892b0d561f4c43e86cd108e008c284813d00661d0c2f288eb100a168413e88c304d619bc2bd40338052008c0ba892b0d561b343e9887d108e052c02980bd006624bc28486cd10fa262c491892d00520a8c06a8a7b0662057449489010dba19642de85ab15ca062c2714033960e07840ad85ab022e216c36e8928804700a449586cd10fa1aac3e9898b124624b449080930e861794019820d100a058c1a285f305da0ad41b8852d0ad6008a049c98b005224ac2ec8093024624b44978421124200a449586ab0d9a1f4c43e88471316248c155856b015e0e0c0b083c5092e24a42b7871b16de0afc04c824511b205541b2438392561b341fb409382b6024c53f8766812724ac36681e1125e1aac3e9887d108e052c3d984e9150e1d043e383170c9a024a0adc92b0d561b343e9887d108e052c1c1815a817b00a449586cd10fa02f4494438392561b340f0887d14f61f4c2c4831714e216ac2de858f1251056e0ad811909d21b74494437d803e180215ac7430a1a0ad21b8c1e10f660ad600e82b4831f0bec507818e86b3340c45e434999ee0d221abc7931a350d265318d0c8687327c658432f993a22ba005c00b08a50cb66a88424864f354420e43218b5610da16bc5d90a61032e32d80ca853f0d7c14f42cd893224b2148c1c90521018622b8060857b15cc49342a3898224ba126c3c9080908561df8926842706e419641af878e06ba061c50f018506e618f832081cf19744328522808b2484083804501cd00ae10a893102e616144e9402589ee2362011c1230bb2008c3188025005502f649587e1093e176447a80bc8367090447d418f87262d520c5c2d902820af414b416d8ae222aa0afcb27063d052e249892a82471ad4494409f8bb2141200ac3d50c9e1eec0588355002a205c04f411d8a1219cc328409f86aa1f4c04f40e58a1e29c407241178a121f5c2c3884f0b1229c43d940d5925e0aac23940c592421f6c29040bd8ce6045a055c94701d101d62fe80bc808f) (ReplayFast.packedGroup 6 0x3cc5378043030501e6107820700f1022e1038131037a07ec3a340799522248a036c9730de2060a034c9270ce20192018c0311251010613d816b008101961ce892680c3248c1e2828e80a3248c16584c4801b108c006404981da012200fca8d029e101a001c003124d00261af84ac800b24a449385d9000a15fc19c8a4500f1001600487a71706249c0018baf003e2b5400289f9057a01b2002c0090f4e2ebc00f8ad5124e000c4c58b2717062ce4558820316ea2a84002401f803e0af4490401f80d233cc4948061125a1f0c641801f192a249c001800913162c9c1b989230ce217645c18b39175e27e4045855706a615fc36182bd0672057c07384870dc204345228ab315420d8c0e88123088e0dbc43f8983050a16ac2dd806500a221dc5d98d0301aa03dc472893b05ce02ac231845708ba0ee465b8087012a0e44056863f06a203fc1c58a8c815b32dc0a081ef12ca11b457a835902a624644c881c1193102ae4938061125a0024001857f0bb20ce452285ab0ce2035447b808b050a262c491827706be2c341244095924600dc0ce8930811724a449586b900c224b43e189270006002433885d90afe0ce420d80e7110e291408685570b5605d4482887703da045c1d281e904721d1c47284d9095e24ec14582330f1101a649386b51251018603082bd1241018649380030012018403480951316248c1e2835f003e0d4c2ec8a450aae0a9433889290afe1b0c15e833910fe121c37080650b562b3c362863101aa20c447b86630116126c1dc81c6812b249c338857f076101a649386b51251018600489270006262c2ec8a45003e0a944918671125224ac02586b9111a15fc19c86b502ea106c2438653076204342d580b10cba1b1443b835f078a2b3c06a88f711ca022c38083b90cc6071c24d401f924e000c00486710bb224a42a5855711ea139413a80cf124e19c42ec857f130614443298a45019617ec2d581170d1e292a004c929124e00242bf8aef14fe04fc0f1400980120af44904009924e15fc004808f088a08044948927027e143c03080ad06a60444544835f003a29fc04a801f023617c42f08ae512462bcc078869307fe09dc034833504a6096c1dc82f30626062c14b4095924e080409f80610012000c286850f14fe21fc1af835301620af404784450fce248c0d68277125a1adc1e280ab0c5e1cd407882bb0202154c14883b900a616ec09c8095032a060a055c00900c2249c00182010fce248c13b80ad125204fc544835f003a11e435b81ad125a194c43f8353022202c415e808f088a2e7c03483b901560ae41f4847509660ca409285590e160572055c92d0f8619743618a7f10ee007443f84450a8a298411e825308720ffc26a89610216154c1d28291050216ec307860480d3248c493800312520024100813f0a1a143c1e28061035a24b43e182770d6e29fc00e887f06be111423d847705ba059409689f312c20fbc0c185590d2616ec11b85cc80c3249c494892b040204fc287850d0b16007c03085e101e227f45724061924e080409f850f0a1a24a4495858b003e0d7c1cc89270006080409f850f0a1a24a4495858b0fce248c1e28653041e087c00f835f01620024258806901560ae415b85af01720edc4fe896100c2085a05cc201027e0f9400e89268157249c49480091256080409f850f0a1a162c00f87c301ce0d7c44386c3036602ac46a8463173e12bc53f8876815724ac4b781b280d3023c22282a508422b3c034869f028e0afc16380b8803f0d7c2228201125a035c1528421081e00b42f886530fce083c49183c50156007c09982210a7a16ba0d9c9290d72249c09f80b100061294047844509620bc434f825309aa077c12a8053011e111449484b10d3e0254171852683170c340c541ad8012035c0478445040209dc0568353087e1adc34385af024a082c088c13f094a02c408840ab836624b2004c9270afe02ac496872d12521f0c100892700121b0c07381c3027e258453f85e110ee0a44329821f0a861812055c20d1252249c06b844504b202ac49386b5125102ae20781ad015624ac35c854103c215fc222840f124e08041af82a5084217c406b81ad015600b4494892b0b3e0f1409f8653003a083c04585ab0a6a0ee40e381b388fa17c4210813f0ca602c41078acf0f920a5401a81b2841b08044948927124615a432d86530be217942f085e30b8a11141068927124615a4100865b0ca617942f88af2841b24b43e1872d05de1eec3b683350d26258409f4201924e19c20f7c3850f1e2dca0f3c01d12a5058e2d589a082bb019415f415382a6058c0f3415b8bb22a3a0a5cc9913220d241ac876b08d6052c0ae815b0851079e193842883c7249c33841c78266135c079842e838330dc0c4406190fe0b240308524814b014c05241bb8f861d0c4b0822e8373046c53f8310834f1b0c4a8405180a2184c479825c80cb01944904199878a04dc0e389a481bf1f4c35c87c30e5a1eea036caa11566080c59c839f01be28145a34005800a26745a3406580da019451941978d0a12ac1a1400595620bec0028920830f027c2d4415b864e061c0ad418f8d4e05420c5c125057d012e338892b111a012a004c7d50011062620884fc830f340c1ab41758fb222120b1cd1902b500ce5b880330131024e0498926808b06ec0ed804482bb)))) (q (q (ReplayFast.packedGroup 6 0x5c40b78387096e03f402980c913ea013c16a824706060c2c03683cd053a093202fc92d041e0cec1eb8671125e14ac40c87af0a1e0254056405d925e24b421c804515d202bc1a6804705420cec49283c5011e017425a803501b6085202ec92d08720cec0578acf07ae04cc29e845b08c20a844ec8929078a0d3402e80730b5e1fac05584d7013e033444c838d070e288a02ec439125a0cec0578acf07ae04cc22d8461054227641e2811d05aa03644e28247060628340c9809f075e1fac1d1818305b209340cd85470b8a1c343ce8ad2809f24ac336867909b21222022c439015e233c58488cd125a081c19d82a1153e123c06b80ba80830064395892e807f1d2c3a687af123610f201ec3c502660ba421c8187070100ee47b837714b61a1a00cc557007624cc00c403b92660acc231803b077623dc1af8376807717c412440198bde23b41dd401382ce02d4292400f802624bc00382731256003c0fe8331065609ec2ab888d013a13bc52d868706ee20a447b86a7055d004e007809d0e55003e00785ef001e17c4048833306620cac13d806f0901003e49482730dae0274338800f000a24bc32589eb0c520a2c3d187a905d217fc56b400f800e0274338827312562234048833306620cac00c892906620cac13d82d9045608c4441803d05b2220c13c85af046208ac28681db036e0724103809d0aae19c40078921012209cc4958333063a0cac36b864b091a23b40098883025609e42d7820712520ccc192827b0d0e0344328892d0c9200ec00f892f078a0ba426e853880772a3402e812f00bd004e01d82e9048610e413f880b0652091c01f88ed12521f0c4648012807f24b436f80a2807b24bc2778687123a0344038892c80330064325804511da08d40a8891b101e042a00cc2731256223413d892f09de2744441868705ba063c414401384120422007c273000e138449587db0dae049c34c8150800f0064003892f08c609ec13c839a800f000c0038019001a24ba003c019125e118c003800f002e0e6a003c019125e0204231803f007a1a1c1bb843b066e0cf422089e70f8e006449784630082001c00986fd02c2241c28c8137153501064a0892a807b24a40038013003224bc2318081059200f42b7890112562484029804f0d1a1aec284848906be0ddc43e88f70ce602a411387f8807f006449784630102098c4908673003224bc2318249003224bc231808104c6001c0098161007e0b2401e89011256014c34680c50a7609b201fc019125e17c449085090026001c231808105260a5c34388f700021c8442480410fb60c5c0e48739099613840f8803e808300644978463109228ac00081a50be2004c003892b07aa0d2c137849504a20a342fe89290fe60c5c1e5822504ca1ce4265854f0ccd00fe3f986a28027006449784630102000c496833b01a2022c496800300fa0064497833b019e0bfc18188e70602020421380f501a2118c2848673007e04c415f804111fe110416d82e501060ccc00988828107010401b892f084e0cec03e846313ee02cc35880a10106044c341403f925a24bc23180a5000624b4103842700fa06f401f833b019e0bfc18188e7035e058422080a102fa025c01b81f50935029630a88fe8117248452d888304c5010605a8040800f006449784630102000c1038161151a04dc1e2842306be00345898455082a2b8447c801f110611041de80070afe1c82003c3cf02d22484057834d0b520d1c29b8a99030207dc4a7800680c319dc2cf84d08033006449685ef11da02040458019125a0cec04080610049022e49084350006081c496807d067602bc36d82d3093604c454f808a814724b403e8207015a1efc072880b0872269408789fe804b081c0b08137078a0094481817a8107081c0b086af010501862f7811480331cdc00c8805015900660308019125213e414c892a8033248452d89290d0e006439b80b88033007c057801908620a643fb892a80c3058401a856f124214242da8060810318bc159892f100a02b2038c9431702244a010c929124e00841af80ed125e12ec13680a50fee24aa010c01f125e00844948927003e24bc07b84dd0bf217dc2e28435125a0e643e183c50b4210040dd89210a2a25841da808f059201c44b6814902aa0bcc47b80f8804324ac1a58081049e023449983c5026e249c1398179051a21fc0108207125220141d680a3033209b421c8645086a055c1fa85f10bca24b447b87c3072e091c385823f1426074c25940f9900a055a038c929124e007c49780f709ba17e42fb85c50be210d4496839917621f0c21c8207048e050c11f814d14261eb40388207124e007c49780f7086a24b41cc8bb109ba17c449487c30872091c50987ad047e023425981d303aa20141fa834b0e1501c649585a1089606ec4908961076a01c404782f303aa12ca07bc3c5026e1c0c4d240ed811a1faa052c3c5026e081c13984bb133e00f401a826d016a24840bf85690a4a19dc05240b9919a23b405c40b792422acc4fc80f8812f248c4f3809680e301c405b40e78232038e4b389ce81af14a40a68256804b009449640cf925a109c15282d2819724ac1a980e2812f1a0c0c1405985a6016404b8a1e817317bc4f8405d80ba248a056c92f11da0bda055c923078a04cc0c180f309ad0256491813310160f1426b880d101e) (q (ReplayFast.packedGroup 6 0x15fc2ab805d034e248c09b8037005606740c685ba80bb15fc4b180790a1e0562026c13d158205b201fc92d00a2007201ec92302c2010201ac92b039206dc0ed85db1251009649182070096017415b84c48043001449380250afe001c00c806f02b600f40108072804b0014493850f000d008630384da803b24a400e81a712450076493892d003a00141038025006e01f4523857f099e17c40104025924e00744968005006a0094213829501a200344cc4035804a0074496807d12521b0c02680350936033c528826115dd00d601a801d125a24a42bf8509124201f410380b101c211f421386c3007d013601a8025003a24b4213820700fa24a4361857f009a02c428480e1124200fc23e404d8afe0b24154403f826e091443f8814804b24b4494801d000a01f42138207021e15fc21386c310fe017a00ec927003a0066012801900c1007600e8927015a1ebc003401d924e24a401f804d124e00fc286850f06460074037404d95520132030c961000d017e0718854808b24a4434805e800f01140308007124600bc494406180c224a2022c03f124600bc494403f925200fc496805900d100ee02282ce800701b4001803a80f70a94330892e80e701b43944071800a0a14497406f80da0bda019cb3908b200ca004c0030011003e001800e80db23b449740658006052a030c3e1125d0176001841e80b314ac4974055800608f2017c02f125d014e0f9892e809f000c124404d960a24ba023c00315c100fe555892e807b28dc497403180060dda012c811125d00763a5892e80371cdc4974019902624ba004c009125d005e1e28037007a016c12885ae800724a4001880515de249a001c0171242249c001892d003214244948a2b12a5000e00b8927125224842f786730026142408a809300061f1c2e083170d8616e2001c923054a00fc01280171242249c33985ef007e000c01888cd0036133c491801d0ca100c639b89270495006e49385ef002e24840d581a9022a014200bc047007e000c49189270036005c52d820701d2012c0688b1d1259006e00b803f00360da41388031007e005c4938027128e24b2018c9411245005e01f801702c2248c0298928802f00c40268927003a24ac49682a512521ae400b81dd14b6013c1668a510e9a1fdc1d0822c806324a4495804d125a1ae4493801d007e006400182a5084e00c4026892d054a109c016403180aa01643e5803114a2021403d830500d61edc20980ef048e299c1fc805d014e248a02ec6b90f6e25cc27486f90dea030c2754059924e24ac01f87f70861015601f8003009a24b403e8a5b00a6248c10380d116be1dda029c9270fee24aa027c24112590136495892700321b340f38928807f00fc493404b88460d7c097892302ca0102009c013000e0f4a01fc57f007e19c42f784a0808f249c2f78671003a1942022ca2d00b101064918207033100fe499892706be006c5c4892d003a2aac49440218ce210f200cc007124e004c00c89230bde19c43284019925e249c23180070026248c12486710141004e4938a7f000e248c08d8928800f249c003400f86be12b42bf85f10879001e007892f08c6001c1af857f056624bc211837712fa12b447b85f10ce20ce452285ab01a9003e009800f11da201417b40138ce215fc1d8400f801e004c39b88b70041004e007892f08c617c4124400f803202bc0098231001e00fc00982310f5e1d2c48d843d0ce100fe4978463069a0f7c496873512361bfc3384019924200640308019000e248433b801304621ebc317892f08c600142cf813b0c4e03c4000892d01a206fc02540198bd6004c11885ef125e001423185f1001e006400389210cee15f4251887f067d006614d80f1000224b419d80d108a201f4067893d05b60f7a009c019125e004c2f7403d82e62b6c0bb401380262484284867700c9004e00c892f002619c42f788ed007e1efa010c92d0a5624ba009c34d015e0064497800f087201040478045078a011c39b88d1040e0084046813702d219c40098053003224bc0208045008e234409b808d0042081c39b808f087202bc02681850c6e17c40d081bd00fe01dc15f805512521f0c01e8035018e068c07e800100d900f60038137040e0f1402e83610b4a269412380f302e615a4328858d0ca61ec402f401380261fac4d1807100020ac4494811f0f86013c2f88979037a01fc03b806f168603ec10d81070079013e09b820715d2023c0c2860b028a041c03f81030d9e073c02781cc80e304dc10381a3030a182c25981070396040a01ec03d08f901be364862680db223c313405f8b3a1b9a02ec137040e0f142d784c502fe15a40ca847e80ab013409b8207004218dc0de8077057e06140d085f100a603ac0eb8929026e081c0de807f011a2ba439b83c5011e0d343e1805504ee03a43f583b30bd2094402786ce80ab04dc04683c5015e12a402a892b111a081c18d80d310f213243d4891f0ca2030202ac05505621b442d24055852e00d40f5404f8f0e0bf2026c053026e023410383c5000e00dc02a8adb125205fc2b480c30b5e00040448a6e808f24bc0228439015e24b4574852b1196231c02e820f10321424023804d070e15fc3294047925e24b4295820f10321ebc28487b10f3a1ea410280af069a011c22d846112522ba4150833b011e0f5c099805f019a) (ReplayFast.packedGroup 5 0x4c0028009124600341af8069009600fc49487c3080e131408f81210252091c4938a8d026e108c01e82e100ee06f404d8067003a248406580df0d720bd417c821d11ee01ac2418a7f0b210076009800508460054004835f007a248c09b806900ee06f4033809b003e2a34232805f001a012c01f89290f86101c262811f024204a44938509176e13d417a892b07e60372004c927125200244968013084600541af801d026a06e200ec009125200744958013125a1f0c43e803500e226842d5880901860794274851c803b2e0c01c8c9515420c64009800516e20d740058c37002a2ebc2158023001224b449487c3190633cc65b8027167200a43f685690ce2129c223836b07f601340438045164a0074004892d0ce224a4283803a803b2484559844913f20624037846d003a21a40198735050e260c02e82a90c26099c03287131665011633880151252002449683090ad21f0c361805d008a11a201cc929001224b43968033801224b400981b88047008c4948009125a249c33b85070075008e4908ab313f200544938023125600244968027000a2ebc5508032804700541af892113f22acc034800508462ebc0118aa10066026400f8a8d078a04dc22a805e80472ebc0028b71034a2e0c0118ad512962a8405b402386be24a435c8009125a1f0c2118b99017e26ac0d88075090613ca004c01300fa015401c8927001224ac49487c30aea21f403881b5006a0f8c01185aa80ab01a400281a90c6500e649380090ce200e4164892900aa004c49489890e6a06e202ac6510d86017201dc013099a183201cc009124e004c49480390cee141c30684cc807300544748a5b12410026493800912521b0c02e401d8d8624a2004c0090ce20282004c00508460074152806900fa01540048a2d13ae24a41dc83a9076e1b0c02b8005054a24a443486c3084600b4034807d145a275c123824100760fc4373803900e6119c2d5811a80e72b7c4904057802624a400e835f08460b44527829505be0b6c3db823b00ae1f6c4908a5b14ce2c7a01dc01d000a00241db83a9084601540348a2d12521f2c2e3862100760b7c16d8a6700ae248443e86bd08ce058a038ca7f176901be0cb80bd125901a61038929124e248c2b4807912c6076402e404786ea0192009c015124e118c338835f008e004a018c35f008e145c0184061878a0ca4096810480bb21a453f8910809301dc3ef402b8a12001a00ac01d002a22c44934015802a249c2f88929067229142d58aee802b108c494887f003a01c436180151246081c09b81c5124e15fc01580e700ba012415f405f809220ba02ec0e7029e2052015c87f0ce2))) (q (ReplayFast.packedGroup 4 0x4017400f800201b2006c00100b1002e00080528013000405640058002157a001c01b000324a449386b50026001421180690012248c006801506be012c203803f098a249c0948929023e1f0c0008ab3156214245db84f51256004433b8353001e17c41f9891f159a0102000c927002217c401180110be2249c000857f0e45000600a8013000a0024491800d06be0094493867100d2012c01f89290f86101c123801f00a204dc21185f100021cb406f892b0aae0d4c13a801715ee06f403f84fb0ede1d8a000c00307e6005422b845d0012248c002800d00d2012c262835f080e17c4522819113f2047c0008129124e007c64a8867033e009c6798013196e00140048923001a01a400a804b007e2c9c1b98b7106ba002c5d7835f186e10ac17d84a7088e0dac0288c8307f601340438025124e00743388b3917061314000801f026e143455081f912360624037846d0772016c4c18aa30b6e011a013c57f0551008e490857f0e41004600a80050012248c006835f124e00743388069009613142038121078a2a3400f81370846013c024805f008200dc56d855700860e9c0b983ed00c60f641444003800a0024491800d00d20054025835f098a101c00e80250be2291449386710022000409480030afe0aa42ab887f006229fc585401d802a) (q (ReplayFast.packedGroup 2 0x133c0078007000a248c21a8ae9001e0034103807d177e1d1a002c017144e001403d801b0016006200bc92d086a248c0108ae9002e001e0588006803724b4153807b007d006603085970651005e1038001124224b4567800f001a10d401682bf04d207fc3a34001800200aa003c001000d004e00080188023) (ReplayFast.packedGroup 1 0x249c000800300260022000c001002224a2000c001125a248c0068207124210d403e80150042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088008000000008080001000000000000060008010000420000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088008000000008080001000000000000060008010000420000020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088008000000008080001000000000000060008010000420000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 53, 58, 76, 87, 101, 102, 156, 175, 183, 219, 231, 235, 250] 0x400088008000000008080001000000000000060008010000420000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j10.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
    exact (j8.mp hpred)

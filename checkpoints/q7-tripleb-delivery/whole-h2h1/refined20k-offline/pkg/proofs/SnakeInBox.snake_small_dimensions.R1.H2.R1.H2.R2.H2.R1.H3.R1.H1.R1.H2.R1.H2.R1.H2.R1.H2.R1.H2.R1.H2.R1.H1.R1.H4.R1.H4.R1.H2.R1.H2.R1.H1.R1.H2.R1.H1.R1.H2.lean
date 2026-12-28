import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c6588b)) (.fork (leaf 0x102159) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2844e895) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee39c6b8c7)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d61b43582b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d638c658ab)) (.fork (leaf 0x19623c45883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc9d8c240)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x10a163) (leaf 0x12c828))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61cc3583b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xb9d6c236)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1bc2782f) (leaf 0x133836))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xba15426845)) (.fork (leaf 0x1da2b44682d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1161ef)) (.fork (leaf 0x1a62cc49883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0xd95ab248)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b6354698c3)) (.fork (leaf 0x10915f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb1d5c2b6)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3746d8cb)) (.fork (leaf 0xfa1b42682d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xee19c1b827)) (.fork (leaf 0x1d22c454889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd1d9c244)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844e821) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a4738c9)) (.fork (leaf 0x2022043e879) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e61dc39863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ba3544e895)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x143856))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdfdb836e)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 9 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de33c6384f)) (.fork (leaf 0xfa1742a81d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1d42a835) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1be36c6b8d3)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1d61ec3584b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1111a7) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2744680d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xcdd94242)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ce19c31827) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x6a054)) (.fork (leaf 0x1c22844f891) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021fc3d877) (leaf 0x13b846))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11d88a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61d439853) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf61cc35863)) (.fork (leaf 0x1822c4568a9) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2744c895) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xdcdb224a)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b635c69853)) (.fork (leaf 0xd619c31843) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2023fc778bf)) (.fork (leaf 0x17e27c4781f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1021e42c839) (leaf 0x139842))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xde1ac3382f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16224447889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd5da4246)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1d21c434867) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1322240c809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1111e9)) (.fork (leaf 0x13224444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc658523e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe2dbe24e)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d636c6584b)) (.fork (leaf 0xc21742681d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1d639c718a3)) (.fork (leaf 0xfa1d439835) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3ac678cb)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61bc3582b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xea1541a815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15a2744688b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde14427847) (leaf 0xcbd9031e)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b235462855)) (.fork (leaf 0xee19c31847) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x4f01e)) (.fork (leaf 0x1822844f89d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x10817b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbcd722e2)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021c437851) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2744a893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xdbdb024a)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e635469893)) (.fork (leaf 0x1021842f821) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021e43b869) (leaf 0x11e635270))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x11a804)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe21bc3584f) (leaf 0x107607262))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1da394668ad)) (.fork (leaf 0x11318f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x123896)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee3646b897)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x12620c09803)) (.fork (leaf 0x1662ac51883) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a472869)) (.fork (leaf 0x18622c41803) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc4581300)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x116a2b)) (.fork (leaf 0xf61cc29833) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1da394568a5)) (.fork (leaf 0x16e2d459893) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe0dba372)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe17c2781f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfe1dc39837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc728e3)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1b43584d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x7a0d416825)) (.fork (leaf 0x1d22a453889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x122814)) (leaf 0x10d1bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee19c23827) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x79072)) (.fork (leaf 0x1822844e891) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021fc3b83f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc0d7a2f2)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf61dc39863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c456831) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae2644b893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdedb624c)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1c61cc33863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x2023e470881)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3a473867)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb7d68236)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1722d41c835)) (.fork (leaf 0x15a2ac5288d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x16228448889) (leaf 0x141852))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x124898)) (leaf 0x3883906a0cc19031442044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1d21a433829) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19226444809) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc7d8830e)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1722844c889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe3dc037e)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d636c658c3)) (.fork (leaf 0xc21742a84d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744681d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21d439835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac668cb)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d61ec3786b) (leaf 0x130830))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xba1540e815)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d638c5586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xcad8e240)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ce1a433827) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7)) (.fork (leaf 0x14227c4e899) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1de39c63867)) (.fork (leaf 0x102a03) (leaf 0x125643274))) (.fork (.fork (leaf 0x109147) (leaf 0xbbd702de)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3746d89d)) (.fork (leaf 0x108a0f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xa213c2684b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023c4778b1)) (.fork (leaf 0x13a2644a893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x12589a)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b635469893)) (.fork (leaf 0x1021842f85d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x10ea1b)) (.fork (leaf 0x1be2844f88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x106a0b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb2d5e2ba)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x106605262))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x10d18f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd2d9e33a)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be3646b897)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16629451883) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23a472869)) (.fork (leaf 0x12622c41803) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc357f2fc)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61cc31853) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144681286))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe05b9370)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 9 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1742681d) (leaf 0x129822))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21dc39837) (leaf 0x13783e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1d239c728e3)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f23646b899)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1422741081d)) (.fork (leaf 0x1622a453889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x10f18d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xced96242)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x72064)) (.fork (leaf 0x1c22844e899) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021fc3d83f) (leaf 0x128649276))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbfd782ee)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xea1cc31853) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023e440879)) (.fork (leaf 0x1622b454831) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2744a815) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xdd5b324a)) (leaf 0x10d1c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e635c69893)) (.fork (leaf 0xe619c31843) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x107145) (leaf 0xb6d66234)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b4558a5) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14224446889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd65a5348)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d21e434867) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de3b47586b)) (.fork (leaf 0x19224444809) (leaf 0x13065927a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc758723e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ce394718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x1722644a889) (leaf 0x146685508))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe35bf24e)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19e32c6384f)) (.fork (leaf 0xba1542681d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13a2544681d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ea1d439835) (leaf 0x11862926c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ba36c6a8d3)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c23646b899)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x121892)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba35462855)) (.fork (leaf 0xce18c23827) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x5702e)) (.fork (leaf 0x14227c4e821) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021f43d83d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbdd742e6)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf61dc3a873) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x20238440861)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xdc5b124a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021e43b839) (leaf 0x11f637270))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe21bc2782f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x12223c46889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd4da2246)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae34c63897)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x18620c21803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d239454869)) (.fork (leaf 0x18624c41803) (leaf 0x13d84a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x11f80e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023846c8a1)) (.fork (leaf 0x1e61ec39833) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13225c4a889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12789e)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb0d5a2b2)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x10e1d9)) (.fork (leaf 0x1da1b43584d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d22a452889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd0d9a244)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b235c698c7)) (.fork (leaf 0x1ce1dc33827) (leaf 0x12e82c))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x610a212422843084)) (.fork (leaf 0x14227448821) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d239c728a9)) (.fork (leaf 0x2022043f879) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11e80c)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x110619268))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622b448831) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdf5b736c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1aa34c62855)) (.fork (leaf 0xe61ac31823) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x2023c460881)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239c63867)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb8d6a236)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17a2b45582d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1121ef)) (.fork (leaf 0x16625449883) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd85a9248)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1d61b435863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x11e23445883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x120810)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d6394718a3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1be35c678c7)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b22e44c889) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe45c1380)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 11 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d633c6588b)) (.fork (leaf 0x109159) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d439855) (leaf 0x1368bc))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ba36c668cb)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61bc35863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2b452825) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d638c6586b)) (.fork (leaf 0x1962ac45883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xca58d240)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1a433827) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de39c638a7)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x124e42274))) (.fork (.fork (leaf 0x105147) (leaf 0xba56d236)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x2023c4778e9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13e675282))) (.fork (.fork (leaf 0x10c153) (leaf 0xd9dac248)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x10aa13) (leaf 0x12a824))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2844f88f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x104177) (leaf 0x138840))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb255d2b8)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1da1b42682d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22e454889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x140850))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd259d338)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14e29451883) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2022043c861) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc357f23c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61dc39853) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x10e1b1) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe05b924c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 9 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ba1742a81d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21dc39867) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b235c64859)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15229c52889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xce595242)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee1bc33827) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x6b056)) (.fork (leaf 0x1822844e899) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbf57723a)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023c440871)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xdcdb2362)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 12 6 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e635c698c3)) (.fork (leaf 0xd619c31823) (leaf 0x12b826))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1be27c4781f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1a224447889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd5da4346)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21a433849) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x15222414809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1de3b4758cb)) (.fork (leaf 0x15224444809) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc6d8623e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61cc29833) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1762d459833) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422644a889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe2dbe37a)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3346288d)) (.fork (leaf 0xfa1742a84d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d639c71863)) (.fork (leaf 0xea1cc2a835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1b235c6a8d3)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1d61ec35863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15a2744888d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x121812)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x5602c)) (.fork (leaf 0x1c22844f89d) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021f43d86d) (leaf 0x126645274))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbd5732e4)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1aa2744a893) (leaf 0x142854))) (.fork (.fork (leaf 0xb215429815) (leaf 0xdbdb035e)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021842c821) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be27c4b88f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021e43b859) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb4561234)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21bc3384f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1762b45588b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1da3945686d)) (.fork (leaf 0x11518f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd45a1246)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be35c698c7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x14620c11803)) (.fork (leaf 0x1c62cc51883) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239464869)) (.fork (leaf 0x14624c41803) (leaf 0x12de54278))) (.fork (.fork (leaf 0xda13425845) (leaf 0xc4d82302)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e61ec39853) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x145683286))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12781e)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1be17c2781f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xee1cc33837) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1de3ac738e3)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xda1ac2682d) (leaf 0x131832))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x15a29416825)) (.fork (leaf 0x1622a452889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x122894)) (leaf 0x1101bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce1dc33847) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844e891) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239c728c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc157b2f4)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf61dc39853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e22c456891) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e27c4c897) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xdf5b724c)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e636c69893)) (.fork (leaf 0xe61ac31843) (leaf 0xf15db256))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x2023c470881)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239c638a7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb8569236)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xde19c2782f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1722dc1c837)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x10d1ef)) (.fork (leaf 0x1a228448889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd7da8248)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1d61bc3686b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xda1341680d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1922a444809) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc8589310)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1d6394718c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x114e22442))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762dc59893) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b22844c889) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe45c124e)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 11 3 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d636c6588b)) (.fork (leaf 0xc21742a81d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1d639c718c3)) (.fork (leaf 0xfa1d439855) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1be36c678cb)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d632c5586b)) (.fork (leaf 0x15a2444688b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xcb58f240)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b235462895)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x87)) (.fork (leaf 0x14227c4e891) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ce31c53867)) (.fork (leaf 0x104a07) (leaf 0x125643484))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbc5712e0)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021c43786d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2023c4748b1)) (.fork (leaf 0x16a2644a893) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb215429845) (leaf 0xdb5af24a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b635469853)) (.fork (leaf 0x1021842f859) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x110a1f)) (.fork (leaf 0x17e2844f81f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10a177) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb355f2bc)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x10716d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762b4558a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x11018f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x123816)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c63897)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x11620c05803)) (.fork (leaf 0x15629c51883) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14622c41803) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc3d802fe)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11161b434))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe0dba24c)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xc217c2781f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfe1dc39867) (leaf 0x1378be))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac728e3)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f23646b859)) (.fork (leaf 0xe21b43584d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x14227c1081f)) (.fork (leaf 0x1722a453889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e2444788b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xcf597242)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x73066)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc05792f0)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61d439863) (leaf 0x134838))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c456891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2644b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x12681c)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 8 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 13 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e635c69853)) (.fork (leaf 0xe619c31823) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x2023f470881)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3a473867)) (.fork (leaf 0xfa1ec3983b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x11b806)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xf61cc1d833)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16224446889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x124818)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1d21a433849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3ac658ab)) (.fork (leaf 0x15226444809) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc758730c)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x114621440))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e62d459893) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x10f1f5)) (.fork (leaf 0x1b22644a889) (leaf 0x144858))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe35bf37c)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21d42a835) (leaf 0x118629450))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23646b859)) (.fork (leaf 0x1d61ac3182b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2744680d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xcd593242)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ce19c31847) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x5b036)) (.fork (leaf 0x1822844f891) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11d80a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xee1d439863) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2744c895) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xba15429815) (leaf 0xdc5b1360)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b635c69893)) (.fork (leaf 0xe61ac33863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e434839) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb5563234)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde1ac3384f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62b45588b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14224447889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd55a3246)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be35c63897)) (.fork (leaf 0xe21a433849) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12222408809)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x18628c41803) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x11f88e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61cc31853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762d459893) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422644b889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe25bd24e)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae35469893)) (.fork (leaf 0x10615f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023e47a8e9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb155b2b4)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1101d9)) (.fork (leaf 0xe21b42682d) (leaf 0x105603262))) (.fork (.fork (leaf 0x104139) (leaf 0xde19c17827)) (.fork (leaf 0x1722c454889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd159b244)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1ce19c23827) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844e821) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239c72869)) (.fork (leaf 0x2022043f861) (leaf 0x13c848))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11e88c)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xee1cc31853) (leaf 0x110619430))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e22c456831) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdfdb824c)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ea35469855)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x20238460881)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13a844))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xb956b236)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x20230440841)) (.fork (leaf 0x15a2ac4682d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x114a27)) (.fork (leaf 0x16625c49883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd8daa248)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61ec3686b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15623c45883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x120890)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1d639471863)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x115623444))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de39c678c7)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x128820)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf7611282c087b720cc0ec41eb83d629321ecc8dd11510f5e3c2821905850bbe17782e385c6295a1eac19303bd0f460d581de879f20ec38085c2879b20e40ec43c7873a2b0c1cc43c58dfa29621e1c2430a650f063418a548147028c52785eb14a50ee617e82ca87671dbc35683b2876f13e452c43b38b1a269436243ad86c20d740eb43ab949a05ac25882de830721cc0c18878872305ac230438f949e057c13c438d85aa0864163438b842a19d4354866c87130834165438794a61f34439437785962adc162436f90f62c0443c436d83ca29321b5c90d121e07621b1ca0514b10d6628d84f486af233c46b8a6486ab293c28d8353814209ba1a8c11f0242076a1a7ca4f04f22a8413a434d877e0ef40eb434b87420e9c0ed43499dd63bea170c2e11a790d1e1708d3a86870b8469c434185c234da19ac2e11a69095612a8c4c86670954625432584aa3122191c255188d0c8612a8c4482df05bc61f431f82de30f218ec16f18750c6e0b78c38863305bc61b426784ce308218bc267183d0c561338c1c8627099c60d431184ce3062187c00b18210a261448bc0861b0a245df430985122ef2183c289177504ee09d8ba084d309a45c8430184d22e3a136c26d170509761368b8084af2dcc12b825d16c90bee12b8b6085f3291c3e942f3948e1682178ca470b3d0bbe522834082a729040a942ed940a2742175c83714a50ba641688d511490b966a88d5305c71f4452942e19a62000469942df83c22932168c05b14990a6e488891303b10a460e286cc85171b2c56d86c8850f2e645cd809981322942133cc15042a305a0b7cc33186a05b6526816d02de293c3468a5684c7308c54d8c2484bf313c62882598346293212acc41046a310a129cc0117fe2a545eb400b978a002c130828917f6094c5d88bc117a2002c144813b17f6094c5fe8be317ca2f5c5e68bbf05162eba129cbed174e2a345d4400b85220a6c1448bc304c22ed41438ba504d22e5c133825504b2097c131825300163be477b8b268017002c59a425384a62d0a131c2631699097e12f8b5a84b309645b5425584aa2dea133c26717110a6e5e28bd485230a24130813b17ce2fa45eb8bc517a22f045d9828b97422e645438b9a84af095c5a7820916a1095e12b8b5285132edc1198bb884c304ec1438ba282770a24145826104ba095c5ba8b7716de2d8c5b28b5f16a604ec5a8428b84da2e12144c26917250a1e143826d04ce2e1a143c269172909b65be800316fd09a65c5820b1719099e12a826116f1095612c825516d1096612f825916b1097e131825f1695098e13182671dee3bd4592426780162cca131c2531681098612a825d16cd095612c825516ad096612f82591691097e12f82611dea3bcc591426180162cc212fc253167d097612a825716a9095612c8255168d096612c825d1de63bc4590425d80162cba12cc2531679095e12a8b4504ae09647778eed163909660058b2a84af094c59c425584aa095c7788eef163d095e0058b2c84ab2cec129ca45166d002e5208b288013002456c800a84a3002456b800a8487002456a800a84770024569800a846f0024566800a800f002455f800a800b001453a8006846b00145398006846700145388006800700145378006800300045368002842b0004535800284170004534800284130004533800283bf291c5218a6083b729145208a5e83b3290c5238a5c83af29045228a5a83ab002c51e800883a728c400541d1945e002a0e7ca2900150736510800a836f287c00541b3938a002a0d7c8eb001506ae3f4800683331f9400341938fc6001a0c2c7df000d060e3ee800683031f64003417f8f42002a0bec6a3000d05ee350800682f31a7c00341778d36001a0bac699000d05ce34b800682e31a54003415b8d26001a0abc5f7000d05462f88006829316f400141458b6e001a0a1c5b5000d05062d88006827f1604001413d8afe000a09dc57d000504e6003857b000904de0038579000904d60038575000904ce0038573000904c6001856f00010496001856d0001048e001856b0001043e00185690001042e00185670001042600185650001041600485630015040e004856100150406004855d001503e62ab800881eb153400440f38a5a0022074c52b0011039e294800881cb10a400440e186b2001206fc355000903761a9800481b70d4400240d9869e001206bc34d000903561a5800481870d2400240c1868e001205fc325000102f6191800081770c7c00040b9863a000205bc31b000102d618a80088167060c00240b183020012057c17f000902b60be8004815705ec00240a982f20012053c175000902960b98004812f05c40024083828a000203fc143000101f60a0800080f704fc00040798186001203bc0c1000901d605f800480e302f4002406f81760012036c0b9000901ae05b800480d302d4002406781660012032c0b10009018e03e800080c301ec000405f80f2000202cc071000901160378004808701b4002404180d60012018c067000900ae03280048053018c002402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x294470d840f1c3914962f380a30bbe1492298c531149d153610580a10a99051e10a819d02ca051a040c20b018e0284040463d93421a0c365455784fe053c2ab8554877708241dd4481842a1202299ca4f02be14ca31dc2150336059c0a345c38416170a31cca0514ae28245058391149d0f3e10583ce8013002451a463786061e5a1c4c2d5071113fe1618aa7058d13e652c84ff156e13e2216c42d0231060e0c18a52818b08cc06244fd89fa296227ac4f514b118ce27f8a5888c3118452b462f8e66293a315c72f149d18963988a4e8c471cb45274007800e1e921f1c3e314a1188600087a8847708ec4e4461d9296295a30cc95314ad18364a68a568c0f090c51146059292295a2a7c95114ad0946128854e8bff08cc2ff460190f6294a2fec87514a517ee43e8a52864f000419345f9842a051a1f0c3e114a10f961f28a5087cf0f9c52843eb87d629421f4c3e914a117de10580808beb082401641e783ce29321adc00506b5118e2318a5688d711ac52b446988d2295a233c46714ad078e0f18a4c80e7000c03945f3842a19b2139c273149d09d613a8a4e84e309c4527427784ee293a2f8c92914a917be4958a548bdb24b452a45eb84a228aa2f4c87914a517764398a528bb7275c52c45d5801228d22e9c9d114b117464918a548b9b276452c455b93aa296227bc9d314b111ce27b8a5886df0dbc529446f8416170a18ac0090ab50c26237847314c509b618a83091812094c5ff8c01181619345f68bf117b62f141364309861217341848bc504da2f745e383070ad60a1c180825d0b020bec5ae8a7916bd17365eb8bdb178a09b22e5c20d05ee0b322e0cdf709ae37e21b3c36706d2075a2dfca4d033a059416f45bd914a2c0c45545bb949a057c0f781ea8b73264458289888b0316045b845778aee3afa2dbc5771d790c261848bf6850f0a1c5ce456b8ad62eaa2dac9ad132116ce01d805906f912f674c8e9b0b6612f452b44ab897212ac53145b39d3226d474d45b19b460ea46d245af99ae1d0466c45ad99ae1d0c66c45a786f603641be45a3800a076a2d0cd17060634522cfcce519ce335c66c8ccb1576330a2cec72b149d16665058a0514ae0cec235459782d611a22cac38314ee0dfa03ec07d00f60b7a2c9c9a10ad107a60f48a4c8b230c0c52684bb00b60b7a2c2c16714990d661ac8a588b07065c16982c8861f12d40c6849484cf1aa435781d884c708bc11681d684c3065c161425587ee29420b7c6b10d66076209dc2090b09002e131858304aa05bc1348c3104ce002c5e2813b179a0c3c1298bde80170c3c129826117c62fe40058c128b07097c62d426398de31b42c18c5d04c5160e1348c2d063e0ccc18bc25f18b109a618b858306122fe4134826117c9160e607830917ea2fb46068c01152e2ffa184c26917c22f14136c257179109a612b813b179d095e18485830b2209a4136858104ad16461438b9e8b0715ac5d64581949a2dbc02e8b6c8aff348c0038d248afb357c0028d608af735b44048d6e89cb38a42728e268af3295474789ab1d2115de52a8ebb0a1a3ae2186cedb04a23b72144cee300123b92130c13b17a60a242b58261176104ee1868577050e04ea2bbc56b175d0b966a98d5105ca0cfc52b45758502092c2b9c09314a109be1378a4e8ae30f340ec87fb114915be52681f3009a0db22b6ca5907fe0f344e8456b974e028c5d442d997fe300432e865703bd079668082d91a05078652681e1014a07920c0ca55030a0604491456993222c244c543bb8b1216121dac3bb076a076a13cc279149d159e03280690491159603c80710491158e2868a5489f713ec52c45618696076c02783c68abf2964502890513a1157647d88fd03b114364f2850d14b11566107821103ad126624b849914c5155e544824c8aab09fc0a7824e8aa70d440ed803901d515462878283049515361088080819b033406781d68a9710f421d81d68a930e6c1cf8a7e8a8b0d2c1be454385860b3455e87608a6b249452a43d194a621f41e888728a6709fc13b453184de09d4053852f8502076a296ce6f12be39c2295c98911fe2952294c24915060932293c2fd03120dda232c46b153e1192292c11b03be00141a8451d8cbe198453245118db61b5c53245098db21b7c5324505949a108425a8409072a078406180a503b50f3641d83cc89e728145048a570756293a278c7f103b113be41d88a689cb236c52944e3905a294a26bc8991126077a26aca9d03cd132e4b0896314c9132643b8a52898f242448381d8898b322c65044c199ae0a1466c44b7882e298a254c87d15ce21ea253c5c5079d129652681eb153e0db2251c94d15fe2542244c2fd0235121e35384818cee19b2236ca57140a0dac4a6444b9d4608ec752444185ee046a1e8c15107a10f7617a83dc887f0c1408d43d78ede0f5a216ca8b022910ae6e38ddc846f38cc11b8e34883f3b1420f442985fa0452213cacb09f9109639a8a4e884312d41cc440388063b3a20fc4031d9910764ac895714c910564a78a56858b0b1455882c082ef1dbc35686c702ee1b12209c6ad1321104625a839a82af294c502836f0306055c0ef43d582ae0f52204ca4d096a0db2203c89514c9100e76482431d951006382870303b10f6e41a83da87ff1c0437f81d887db1ab44c843df94ae24144a48a0514a5)) (q (ReplayFast.packedGroup 6 0x12c44c647d98342068c4c545278196149a3ebc4bf0962264a1c5c1d9098e1a2c1c5476d91f2276a33ac1d904ce19d40a24185830a1db2024c02f009217d22e1c5e10b851f560d082fd05891f4e5268057149a12ec0b5819f05bd1f4619d8326881f103c52847cb806a17d23e4c51b0a011e4e17a87928f8b294c50487bf8bce17723decc85040a321a3dcccd70e8a3362143cc9104af31cc19a425384ae094c14347b798e60bec5268c93192a1ea463d8c5d04d91ed66d687b39b06365a3d8cc850daa321a3d6ce6f12da39c23d4cc8503ee321a33dc67b0daa1b2a3d3ce511cc51d1e3a381de8f4b1f1c0ef47a3995a32d2111ccd70e8e33620b9c62502e61672110c2210446075a3d0ca050a3e295a0a8c5fb02a2177239fc7390e7d1e7e17e81108e7f1cfc532479b9bde380a3cbcd3f066235023cac9a114a91e4e0d082c0867b0cf419341458d8a0514365478b84ce262a3c1ce671cf11e0612a81da8eff1b5c32d84030cca0c5c20f83328efb0c240ed452785b6149a3bbc73d03bd1dd665a8cca8ee31b74361476d835618023b2c5c908dd1d661608aa5058d18be0be81750c5d1d5652c82190ea7142c23947518bc611ba198c33114a11d3e45b88c508391d3624d803d06f51d2e1398a9d04e91d264db85d48947128c52b474185ea0b3239bc6ab0d4e076221cc91514b210e44858a568e6b05340b385f88e6705340c385f88e631a9c24041998bde066429a472f91ea23dc0ec472d8ed21cae35687608e53109457686248e4f256c4ae81de8e3f278c27b44d5949a13541b6450d8a16143427b471b8d5a26844ca471994b2142c10f84fa8e2f2944285808d07c508a6115822903ad1c4e0b285f88e2310dc21a81d68e1f07bc0f981da8e1b0bd416d8189059911962328a568a1b143452a45938d5a164a385c033034a17d2384c80711491bce0a682468dc7103c528456b9ce615aa36dce4f1cc919ae7278e608683390c70f83408cb337ec70642e585ca37b232bcdd11bd919566e88de68ca736a46df46519afe364a2bfcd7f1b3115ee2bf857a8c9f3374678464b99ba33da324c319198d19166588cc68c8732c466642ed85da328202ac05518f919066318c7c8b43015463b433598c631da18dc3010cb237f2180c2e50cae37a2172c2e50caa374a172c2e50ca63702172c2e50ca236aa172c2e50b423652172c2e506020c6c19a8d4685cb0b946c043018bae0c043278d088baf16ac3258cf28b570c843248cde86430c643228cc886330c643218cb286330bb43208ca285db097c1908c8c84bf015418c8c7880ab0c4412f8c64805b003c006820900aa0eb401642eb877e296417582ed14a5129e10585d7094d121e10a89030e06121a2d4c8e90b5515e64df85a88aef289c44f4547944e1f5a291ca250f79108e51286e2868b108c1a243498a8e148a14fc547053d095e12b866a850f095c5f882870af2301a188c25706220d245f9444b889615da331c6630aed199e22586668daf198c33346c99cda39fa360ce6b1cfd1aee7368e7c8d7339ac73e46b79c92396a35ace491cb11a9670b83468d4737d470446a19be6382234fcdf51c0d1a766f98e068d37371c6ef46999b92377a34bcd9f1b691a566d08db48d2736846db4691864a362a2bec57d1b190b8667e82e08d1f33fc170468d99aa33a2341ccd319d119fe66a8cea8cdf32a465e400b80163262336c00b192d19ae5f8831084af19ac12b8bca8cd72f1c5ee42899da60a22199ced105110c7e7698ed6862f3b4476b426984d2320217dc26918fd002e134800b190509b617d8c6684d319ac18b8333063e09b41348c2e8cd70bec635466985f631a2144ced50511100e76384028aef3adc2bb46679d6a15da2dbceb30b6d199675885b688973a3422546639d16112a2c0ce890b01196e74385808ad73a142b544e59d0615aa1a3ce25068d0d0e7118342846f388411b84e51c5908de11b8e388cb3379432bcdcf0cab36f4329cda70ca336442d0c2e51af90c966a683248afb353c19243239a960c8a18ecd49063915ee6a2831a85cb0cd42bd857d1a860b946aa457d8afa358a2bdc57b1ae10b8668882e08627343418943079a160c1a2bfcd0706010cd632783350afe34142d08d188aff15fc693464f99de192e66d8649998a19166578643993e1906644832198ea0c6612f8c6086233014143425f8af2097c1908319184e300c188425f84be314a2bccbef06932f1c5ec425d96be0972186cb5d04b90a261a48289061a3b82144c2891dd10d261a48579061a3b7a2bcc2891dcd112e2258ea10af23a5a225c44b1d5516062c08e9f0af23a522c0c44b1d5115ae2b58e9d0af23a4a2b5c44b1d4d0d1e1a384e51c610d1e11b8e3c86870d0c2728e2e868708dc71d4341868213947154341846e38da192c32506820b946ae43418afa35aa192c57b1af10c8e191832505ca356a192c57d1ad10c8e2bd8d76863b0c7419182e51ab10c8e2be8d66863b15ec6ba431b86360c741728d56863b15f46b2431b8af635ca170c2e106361684690431b8afe34ba189c3470626168468f43138afe34b2183c343060e168468e43078afe34aa180c3410602168468d43018afe34a217dc2fb064a09b4615831c85f7097c62b4287850e0c8c18d831318510a1e12f8c5484bb0c1c2b582870602097417d85808c7f) (q (ReplayFast.packedGroup 6 0x3732256cdf707fa37e2093cc0117fe049a1a0cde1121a16f46bd826d178a20f46568dbb09d2326c70583110d4a19041438ca7194a32e465a8ccf0b3e332c67c8ce1062633d419183071b0e0c746c18d9d118224441a087ff1b1d0d06705890d0b7a13a426d84eb1d5e16c46bd883d195a326c1368bc5062219041438ca5196a332c6708cf5060e0c746c18d971bc236ec3528ca71972333c2cf8cf906260c8c6c3866f0d060b843488d9d0d2610ac34e863f0d6e3b046d68dc31baa37ac6ff8e0f046e214c72b811d94aa392c7288e690d921b5c20187e3083e1994411865a81eb15cc48a84e909a2232c153856711d61cbc150811b123e1fd467689131982240462e8565107a092414b8bc517fe0b545eb831118e60cd4526890d0a820a9c150811b1232363c0f28cad09d2326c3528ca71972333c1368641050e329465a859f19f20c4c1918ccb19c233d4183831d1b1219bc34182e10afa3a0415182cf0a7a03d46fb8dbb09b63b0470584eb1d5e35ec6c18d9d0d26200c2d88d971b8a36b434c8dc31bb61a7c31f8dcd1baa37846f88e4b1c061ad4709811d0686105c4288a63068212b42bd836d0c9e081c3228c870989247e48688a511b2294a48cc7ff11ba229248ac4e909a20aac46548eb80da23aa489c4d109d2008400c852f049215ca397c05b14991b6e3ff88a48cb31cbc3d58620876305b439843af9b462b246d243419b1e19446d78dc31baa37ac6ff8e0f046e214c72b86db0682196432a86531b4636941d783b114c51fbe32c83408db7394c73486c91c961b5c36d84031cf61fba488c8a5121b20c4529490b94c612b40fa836c920313a4268890100de0b4c126490189d2134416982468fdf196c3f747f7900a05ba278c7f709e123fe2968e631c9a3942477c05b022523b602d8a4c91d701d412448e981be15940ed4893949a068444948e78d6224244c448e1917e076440288a491bf2f141298bed0c9a032c5eb831091b70bdc08b48d38b921ba445d48d1832206540eb48cd81be076a465c24700de0932464ca4f198216bc463cccb19c1207e2c6881e918321441a18e131c0637bc6ec88031b8917ee14d88050c4114be13f852e88d3294c2fd860101462b9c0628281149d118623080d708d122fe415882f03b122f6402882b114d22ee41785e508dd16162c285908fa30ef4196835d0fa1167e673859f1982332a45cc2c915220b0245aca5711e622ce393854e915f20b446c85bc8aa308342a848ad865a0e1244fc58902750cfe3dc822303bd0b8e19f82e28b670dfc560837c818f031c06481d68b4f169c2d981da913b1b8c455489590a23952449c4b505bd224656083e691171e1c3c7874e88ef11dc4af8a56911304445478112910f23542ee48859412276a441ca5107d62a141f248818f1a1672210c05b084121fe37188a6902f106c40b4867949a219c43eca4d00a212d41cc805908111f6e3ed800303b521ee37e8a0713b515161af85448a53052c13f852890f31f34310487793c6276a43ac2e911aa20042b84273949e09dc545827290e729340f38a7d03d121ae0a682e7048d21a646188a690cf016c282474d881a1d32432c8a50e1220142004863860a0b7a42fc8f3140a276a42dc32d03ad216604983e690af045403381108fcb29644248a53105a156a3dbc8c3115102ae12380ab04951dfe197838282bb052c0ae85f88e331a044d086c489fb296427e843d0e32152a27eca590a1613f4319821d06991c661a687188efb142c1f1446b949a05840f781e6814b295c230846b014a1df2352c30d0f6d12f625e877e8cc712f4331463f8c7e1a921a0c7e50c7e0d022b5c4bd0ad5139625e84e4846f18fc11b4669861a19a22bdc7970af50c763cb831c8b570c3412e85ab19ed0c8e3cb83228d231e5c34842fb861a0bea136c30d04d9015612e830d00a909a618682688c930c3412e864886430c3412e8320860309743cb830d0601168612e830d0b41175e186825d0bad215612e830d0b5633c2176c30d04ba0bb212fc30d04ba097a188c30d04ba0c42129c30d04ba094a18cc30d04ba0c64666466f801619ba172c30d0f2e097417246d7897a1b5a225c4bd0895199e25e86668b0312f42c0465b897a196a35bc7e50d6d1ad63f286b4868718fc1a143478c7e38641a348538fca3912428c7e51c8d05a60b485f8909f0bdc1c4484d90762292425c19b033e075a424c7a114a5211e52b884582d609da421c4c119c921064cb899d14c91b363668ae90d8d20fe0f18aa903d520f666b829919b120d61d38039070120a652c86fd1412174a27fc2d509fd1936600864d17fd209e0d0882585ea0b22411ce791cf614b472f8e629043162440fc77b0d890b1e17b80cb058d207612e830d18e60bb240dc8f90b9920661d183a514c5205e140827f0ac2204e1a58339073d20360478281049d202e0b581e8844f1bac3788a4f044e0bd416548038b6236c23fecc850db11fe620187ef8cca107c3f147ed8c462bcc2ce47eb934a1e2a3f4c95f08f2295a3f0c4b509861fd4336c99f1325002e186866d0fd231c43f387e100151fa617d800a8fcf1ea462e47e59c7e10e4720430d98460f04612425d84ba163c18647e39db20a223f0c26d04d117862f0846e8fbf065c25784948fbb12bc230404b809600bc2fa47db92da25ac0ef44bf897e) (ReplayFast.packedGroup 6 0x1f7452b490385a6232a240c903090111a604f846888230d2c208427d850609f4531496b83460f724b4c09f022d259e403885092cb05b413b4163949e09fc0b18272873f0e7c53f839a92c70ef452849618976016c1ca49558eda29524a9c68b0be525464a88a5688f7130c23d899092a312ec1c8494f8502023c118483794b220dc2e9494d94aa26824a5ca4d05ea06841d549499a061e14680426984d231cc63d49478ac60f9a4a0c09505ce091c5578244927b143447c8a54925f166c0ec492d818203541f440dd81c203741f4492b8ed21c621c8ca570a360e423a9ca59069a1d4a494c1f503e2298a493c1db0a5e024c492c5470aca244c062492393262bc44c449198052010c0f1488d941e17523a0c20d0e811cae3c6872a8283162c0a04407911a101a48ac67d0d9523be12688cb015e0d2a46dc2d105bd217604a8246906f20dc529414182821b321ddc10f0775214e1268a89049d214641688d911490eee13383ba908f335c14a8cd8907f29441f48a8907d51e2e402880707fd0b0e1618a9305911a364d0878a8c0f27ac303467f8d1a19fc66b8cd9199e330c55d8cc09037217443088a4902f201c4c547fd85aa1fb610c82cc836f14d40db85f08d6f296427b8af90b991ad646a88168c7f18fc35b4347868e1ada18ec3470d690c1e183831c85f70bec649426984d2325235bc8510d6d0c964288e5686470c8c3cb83251b191f961918d888f870c8c6c34237846e214a1a1ce1506850a462c782908987130c526451f94a6286428f8a4e8a0b21f428246598f8619623f1c51b0fc91e865048a4f140a1e84423473590362962385c1870e690d961b2870a8b2f295c28d8596823b04c408e47d1886a1f423a8c82f0ea11f2e41f8a4c8f770cc452187ba8e971ff464346418cd21902352c5e5079d1a6610a81d68cf31fb452746018dee1bd42b9c807100a0762298ca050b99046608c8a93022513a617e88ee89a328242ad4433886210cc0eb44ad81a217da255ca590a9611ca254c4a914a50df6709834286e7067c1a2c0570be90bbe16b82cf14c50ace52c88070536174a157c5890e310ab633c85f28543241452c4287949e0bd40b28278847f295c4ad87c70c1908c610c82d50495079608e81d8838b1c4452b418580a612220acca4d00b6130c1b682070402298a08ec12302161b9c1c5411b81a2034c0eb40fb8c7e1ad2071c90d01c61ffc45288d514a5038e48684e909a2038c452841b01f6016c52640fb81f6236452940fb81f60a9c150885681f7151c4898113055e046207ac4ad14a1038e071805b1499038e2a087f50b62363c6bd81e509d2134426d8807100a0acc6768cad19362f14093811b00da038c18886a5194e32e4334854705a631743208287194a32d4668859f19f20c4c1918d871b3636c441e866f0d1a0b843488697121a36ec6e2869900ee37dc7408e4b1d82382c2758eaf023a13a426884db100e20141598ced023601b42a382d318ba243415182a1054e019c03a8077101203d41e08021003e1f8c45586e314a20f841df83bd030a330413d807b02a6075c0ac85f5068a0dcc3e982ef073a03ea08ecbed103a3784321869d19c218fc67a8dcd0239017602e8a4c823713a426884db100e20143fa82b319da202429e853701ea046c15381c500b629320e2c231047e24340e381c50fc622ac371857306fa092c1d283a30e9508fe62e88da846313a426882a712260abc07a811301a6106c3e58c5d14a206c60a6834c8237046c02d8a4c823706c41698c5d054213a426884db100e20141598ced121a046c27484d109b6201c40282b319da06c41698c5d121a03d411f88090a7a14dc11888d914a508c64558a51030a08c4660809e8463294c11882cf0542031413a83fd07e20fe42f3860106de20641718a5709560e6a08dc11b022a027c20d8cc11156061452841b189d2134426d8807100a0acc6768809055a06c402d8a4c836306c446c8a52836303d43e58c5d14a205340d8853091b713a426884db100e20141598ced0f961f8e46c8a528f97243426884e9115615d43f14441869a2942156c4e909a2244c156844119810ab627484db09a2244c4038805056633b440480f5121a1f2c20d8a7f1156046c1568a51030a31740a685308f9710a4526444191b629fc22045318f960d32159c02100320afc15982ab0a8e244c29883410f1a045e08b8a7f0235244e032806904952406403880505f123063fd880105f1226e47889b30e35208e6ff880390a6383c11b411d8d6a0c1c18e8d8302391f8e5288cc103091d2e14b828f14c51cbe0108019149e14bc04f874a8d9332142848c868afb32141038c868853016c21445778e96293a2b2c07100f2092a2a3c06d00ea092a234c0210032293c17b853086831ab43b7876105f31bec37c81d8830b06142a08e80830b24342de8911101215cc37180f50782079426884e909d60d045eb88b7118a185430980e30a6e14f416a824b0aea1ffc4028079052e0a3c52783e110320cc452a89a1030a1b140e381c50b6505ee0bd81de830b29544d08a530466260413385f10a6a17940c281b713ea27dc2a38577113611a41b782e305f1038e5eb807501c6092a08ece4b1b1e200c2d88d971b8a36b46ec8dc31bde37547018deb1c2637fc1a18e0f10a208dc72a885302390d0609384ad0682)))) (q (q (ReplayFast.packedGroup 6 0x378432a49b592ba0f42412c189104923f6285809504951a1647e86f90ce61a144da498f8dca263a484c189059100be01781d690f723cc43d47db995a32d43218a428eef32b419085fd13f215ea3a4c22b06a90a3e5088748851b0a3c146881886ab293c182835482d306440b4476d9cde1f6c738472b94121db231dc78b00c508b611680130c751a3e3b7872a8bf7043c09285fa8ce3242437686708cb3043c092865886471a3c19142e185c20c8a348c68f0d21100e1708690863f100c18f431788060c5a34dc7770d35283e3bb8dda94171ddc6ec42fb85f6283a134c269141d0c4e67d831294073244505496d905a25b2090c12114b105a610781688dcf235420d805b07310eee08483ba8b8723dc37340c98b92170a016c0c900591e5e3cb8a5688f7253423d429187820a42398c6f911ee1a2c39841538782054a179c05d05e50bc602e82f0934f297c4fb497792ee27da0cac19514050486285834d09f100de01b812103e6013403948818112020219bca4f0bce2202193c337064d1536046854c810b026c04248558312269a2bdc8550af52a0e3b98767083929fe3ff898894fb1b943b04a7b84de01a413b4a7999c2192a52fca5f12ed29de6f08dea8b57001429743078b560c1a53ac857069529ce46c88aa8f3b1c9c30c45798af21e72538c5570a16249a537c34b03b60cdc1ce46db91aa1b6a164c2d304320b2225ece5d14ae2954725852d097929b6262864294d723543ff88a491631fd446c88b0943336bc50c4a5f94be3382534cc01025a2ffa501c0d31405299e17e82cc94c307cc0394a5f8b5e330a52ec99f14b723c44c8464f8c9e15ea525c3050221288e3ff8a3e864b0c94733464f945e193a373c6e7144529266bd8d8f0b62194a0a1c1430c2d291e188852717ad29166cb8a3a948727dc2608ce0919b33e418944779cde11dc738405980b22332520cc8f141528fe4c68b17131128f61d0877e82d305340b44a3b9b5a286251bcce1146d087e10e821f03ad213e065884e94730e841ad4a379b2e33d41838d82946b2abc1384a3384922a641254a31898a32da517c4c50c8916de272841f8b6e107a516cd851b2d28ae6d68a191ba90cfe14a8005067d27de65b89f69453001416c47b5912a3abc3da49f79982232466589f6944f33d41834a2583b60d2c1ad47f9898a32dc6654085810a17da3dace671cf2196c3fc466d91e219b23c1c7b514310e0e1c18a7b0701175e2eb857a897b1ae444a87830979288e34582ac86cb014c06483648ce319c434389b4805b00cc01645cb81960b542e546538ca2194a374c6e70dd20762510c85703b526563ff8994943f027c0ed4a1d87821b12395c6fd0e55286e4fe8a6482e3295c4ae867d0f2e05c41454a0191e21c6a4e9c2150ae5050e0a1861a8f6b363c6bd85b10f69274613184f4929316043fc48e5843a25222eac8e50ba92736424851b0b990a5666b829519b125260a685f889471a2425142998466077a023c2991402186a017c02f008d17d652b85f503b1170e37485c28ccb199420f423793a227345e28236903b27345e2881c897b274c25e465393a2194a2d5cbc5139a16aa34dc9d10d3510ae4e8842a80ab2f1402a4649978a27343244321978a2734190430193a227345e28949060116865e285a08baf2f144e685d690ab2f144e6885485db2f144e682ec84bf2f1412f4253978a094a262c9cd09890c664e68bc5063119be4e6866e801727340058ca9197d0b964e889cd178a2524172440393a6100a20fc9d3083d28664e88dc2941f27346534a0b939a32923bbc9d11b8917d6263868b0c09011e02385f48c6729643198ab508e51cee39d8776940700d40164a01881e0dea3fcc9d30cce1fe24fcc4c1198127de6718cad0c8927d64d086ad131527ce04a8a5093e311dc23149ed91ba27a63ff88a893cf27345e285a1098a1f9c176464b8c960c1a194c1db06960ca41c049e5934226424f0c99f11f2262a4ebc78d13ab1b9439640298052010c25243af875e363a4e9ca5313a6295c7608a151d85274e760851f1d8527466dc890d1b75167e668859e8533186c56e861e852b0a6414a81da939f063c52649cd9936086c64e4843949e330c6678842939700ec1d385b2939300ec2a24801912a399a3fdc7fb100207624e3c58f06f517f6327857a849f14bc0ed8093049d132652984c9162217f2310c1d9117e18824e2c4b506be0e524e1c52f04f10c465e2831092ef32dc6658976937f1f0c6cd49bd8132091a326c6ed0dde0762147c34b051e2062188c31104a619345f649b783421d0231dc7110c7526d635885f28f2f1054580854e84c30b4c10c8260876b368c1da8da486370c1c6708cf4861b02bc0ed425d936a174a038c3e300e20faa11bc949046e0c343cb825d06363842183c949060d15ee4a4857a86272524189468f92921a3a170c94905c126d657a85cc9357103452848859366264a283c5030a0e24a2128c50704a1018e416888480bf017c031826e934f0b4c3a0499994b220b42e9498f8ed61d824c0c8fd05591e8e672859f0b5e1e8a3f4c8fd0b2511de23b87e903b525ee4138a910f2525e664286dd190d25de2608ce08fb71fa43ed417b828a05ec365497594ae181458a861c92e7042c084887492e300140ef47db88ee1f6a4b7c08f01d525b6200885e8fbb) (q (ReplayFast.packedGroup 6 0x299a1a2c01106890c66085836a85db0bb418c4a95824a2a52395c82d0e552b565998a5495732ae452648f595e229323d7c8f50f5d05f64d98b0c82eb05d40be4a9995aa29323e5c7cb149926e61af8a98931f1e344c744f5898626e2213ca59084e13d2589ca590bb62c4c27b49d993b22962440c3bf1669178641d85e082230c0c088480f8836203a108c211110108b6007822c8bf720e42fd47818f0237da298c53114b12d8e00e80190f792d86011801f0f792d7e527855913852af64a68b088b8b158c4f189f310d50ea62e28abc86870d0c7008dcd0ca908ee1d4823a96bb158c1f14b5196a229425adc8f30a612be657c8a588f7f294c50987be96b308d42e04b5789862642499c9330bb92d5605d808303ad212642487e315c32c642e9494995c22962186c1e900560c3236eca51012a0f8c1f380ab01b6099233ace751d5a25222bcca5511f22ca2178c6370af20bc22c3c6750b0e1b1e36e86c684e301e403582708f0337e407a8780943b0b4c4e589268eff287412440fd81fa0d3a06fca51065e1dfc06f883e96a715942a94b51865a0f8a5a7c05106d92d3652682fd0add2d2e3bd8718969307c4100828a90b3076c38782050515143e528850f07f221622bbca4d034212d417a857696630e841c0880906c225345848b308aef13540f480510aed2d1e4828b2a805707a401582de96132c244c64b45956a2d0e55181e2968305b416f48299052296259fca59133220b458c84d08aab086c37e86f10aaa293a585c4bb00b62c2c4b04b3d91f227d259dc07100b20faa4e1c9c3149d2ce652c8b37905a20a62688b191051126628c8498966b022c0404b338d02278c2f74b3194ae1c4419c8950965f0d2c1468a33812628ca394ca4f0e7e1b943944b2d905e1b6a351cdf10d4603ec35c86d70512199432d8e791cce22541be8a771c092cae4d987ff12452ca62b1850b0bb52c9e10682d30aad152620d854915020e72522c56313c618ca271c41b09c6229242ec2d50a16086442e48978432142c055488f911e225c53247af8f5e21e228eca450a3a17f22f0c7010bc119ae061877e8b2b23cc52a40c181820e842ca456b8cd615aa18cc319144d2c9652988d509510e16197838490ef1bc443b4b2391b20e1a590c163163f076c1a58339073d2c0e0498b031465272624d801900362722439ca4d0e1e076c0b0887284f705ac182827a963b01bc581442582be109258bc9810ae5217e4f1882d10bd2c56526818d096a2bc2577caef14b12c3e52684b500b62b52586c4c305a20e54585cac5072d2c2658d898a960f075c1d6834590960d12448ca5111220f92581ca5100f222445814ab18cd229346398c7b15611ede65a884319a21e8a08cc7f50f6d01b6582811900ee01b41f24b0580ca01ac1f24b0380f201bc1f249e584b227924d3c1fd14990c66188866918f6290465b8319134e0c1a57fc58d13521b3a57ec6ef08dd2bee4d0898a813b293c2ac852f013915ee661857a949702845254abd8bb211ba3dcca5311b21ee23decc85190e29343de8abc8223028c316811095f31bf42e94af794b220b42af48b1918620b44584af394b228144cc44ff843613fa578c1f300a213523edca590a821d52163c2d5041a0b1a183c3110cd231ec5208335098a1f6c6568321060e27e432547df89361f7a577c51b076d2b9e1a881db0136045a210cae708410dae1b5895295db19ec1b64ae987322b9e06183948f431e84529480f85c6203c1ca4ab586062ad23e5c15f0f9529f63c68a7c95cb296427b85cd04361e82571c78d0dfa2b0a570c40109ed2b7e215869c95bb05b43064adb9cba116c72f462f85c61832141ca4f04261454141827489e313c4453428d87420e9c146457782be076a04ec09d0aed10960c6870f03d905f60be84250c5d2b6642b850495af1ec44bc81de85271da434086ca851b0a4c1464ad5860a16fa569c51908320c5236cc6d910e52b360b6879695970ce40ed4ac990420762563c17b0bdd24962b98a0084cb14bc49281da84b7096c132824c95871dbc3b044d194b21bf42684abf952e075c02b83aa957b07f40ed4353860a0d4a29ac051073111d64d088f90a6911c623a847114c52aee20d88aa83f307e453140ad815a091255cc30507552a5e0d28a96956b05b416f4293852e0a4c0ed4ab38a961252385c21d0e152ac612b8aaf8fce2902554c1610f9707f43e54aa58c4618ac57b8a4e8933145424c4925811e24922f1c5e30bb9226e3ff889a953f0b8c3e7839a953b0b8c2084a9b949e146c0b5826e908b293c28d8844918f32d44638a269533126c18742578c82095c5014a9586d621e24b4c54101962a5206cc11f12d1030606080d9073d2a5e0ce81d6952b068417e87fc9527338418944158c322bb420a4a5f8f86297a548c16f14451ca63948a4e951f170c2b98a3e951b36c434d4a878bfa16bc3bb4a458eee192452243d984a60f645f64a458b5e17f223bc01b08ed1ee62f385e8863f363c2d88a4485130c7c14446738ed61d822f9c26301962a1a28ec7b905b108ae3f28d9a810308ac040442595ce1092164cc010a3a2ffa130c19704c22a4c16443338ce617ca18bc3170665299e10c82d30236299a464c8c9144d2a2e5678472951306543e88262950f0b6c0c48a66950b094c19a4a5f9b36290e6d88a0a9423) (ReplayFast.packedGroup 6 0xce41cd48a194a226a4068894d0ffe29544d0897708721ab44c884c31012228415d82b10696034c4cf839e89d3244c2a384e89353011c28582b50552024c465856500fe2244069834c933f2d5446d4977887610f408d494d8d5a29544d08439131610ec21e811a914329343568a55134210e415d82b101a6034402d854b1322130c0f048718f1a0d023c8c7f517111dce4d08589155914ae0b7852a8d9f29442b28093163a0312103cb491252298c103828a8d47130c54f464987422dea301c3c1169e21641b645ed94a202542858b508b8726743b988c513be17aa21aca590e062bca1c0ca590e0a2bda0eec05d09860b7a0a1c98909860b7a023c1dd0286011c37786ed0ebe15cc45f88e10db6106c01342798bda2bac2f841dd808e050c3af843914aa268440b41c591522c444534143808e1bc452c843d0876046a03ac6810d9d019e5268a810e1e019c03a8278816f0cbc59840838fea267c58440478ed610e452a82bb0562026c35681c5008e106c46a80cb01a603442a58027010605b41c0408391422c4452b89810ae617243b283a9028621c44378434808f295404d86ad038a295c02389a908720aec1588a5101a603442a5852b010605b41c04083930229341c0805b0106046c1a680b70176268440b8991117e130c0be8b73115622740f0836d082e180c0ee8b4a8b0f295c2e487650752050c438886f0e4e236c30c44358e4e18321c0ca5511b626444d041c5886e10d408d406591b21d4447040478d5a1dac03280cb1b9a237c334826900162fb46008bd7156232ec33f85871086170c08c8d7b0d2210e452a809b01a603442a5871114ae14ac2d88d8f0d2e10ac6618a4f0a5a3a040e28eaf1cba294470589a91c960aec1588a4d18e6016c4f3897706261f0c6cd8db114161a8c6ea831f1b060e040658a4d0872016c3b58a5505760ac44d08b751322130c46d836d14fe020c0e185730236172405b8046870331745a582af134219242c78991190a2d8426188db0a1629fc04188bf02360d3444e80b716760e0238dc8bf0db5192632484c10c95170e0658a5501360344069854b0ed610e415d82b10836235435680271142186c2e48573055a05b446d89911341161e52a809b01a2034c3888a570a9610e415d82b111a6137c2b9858708362c4446a802702de00043e688790236020c46d8415122e264a2c3c8d314aa026c06880d30a9610e447086b3102e253226fc6b10b85019646c875100ca2d044c7406591b2295404d8439017a1a044d087890f221c6c52a89a10d0202f43568a4f11b204645268a510ea2026c4d4876b08720aec15a82b1100a15cc10a82ad02da2a042c384390d5a1d442b982ad02da2a0446c8119149a294404d81c3038207bc2d9834b0742137c03245879696161c33d86cb0b1e07f41028025088201940ed834b000a0cbc0ef83810b9e1034207861a8e3727d438d88a9085e22dc4628a57083a26b45824b418d622b0a582c5ef13d62992012c16d05760ac401287d311262ad452b84c316e12b0e35988e08d331ffc2b98a6f0d31133e4d6879680cb2b0c0328069099e09da032c06b00ca29445828ac107cd2b0e1378279099e2c7226fca4d0872247c26f87f70ae60ab40b68a8104de09dc034870e83bb29440ee839b0a0e2cea2eaca0d0f2226c42ea4a7f96820ab24d4c48d101210e452a89f48137026c52c41c590be071404d48db8986236a1c7c27f071d26964478df88c5f0e841d389268a5726cc53f402781a20aec158852b09860b4416f80830236009c05d8394817b1ab45614027817a009c0eb439782da18bc0be404f88b20e5c0278a24903f26a4340881e868b26941a24b89918621a458888a885370a6c4cc48698fea21a2514c1270f6228a43de4b87921a1b6c52949d3921a0d344e988a683ff07fc5314b8595ee295a5c1c82d14e52d3e05480971501011e50b8046906f258c41b4953949a07cc5a74337949e1bf419b47518b921d42263c4c712a52e0652c89050a612dfe19885ec96fb201c09d49e18fea27825bdc32f0701014e52681a500a62ae2130c54104c12de6010802306be0d2c19c84af073d2dde72e845f1cbd0d163fa8b74819f09a417d826d0cd231c45238c5c8067033c0198344950329340f48a8103d52dd63568b0896e710640be4b2394a6179c5098b2296e3241c1338b71100e2c22483c907100a264a5b8c267098e264214cc7b105321ef25b7c83910760f34133881696db20b4578484d9316213414d4b6b84b21ab452682f50595105620a8a5696d3157438d409b91f2026a5b3c5c100061e025b2c30d02c2076a59ac51f1412109a599c1d7042a0f322fbc095112d026e4f18b12810f021c04d85f6961b29641318a8a926f397449b8e5e95eb295434089a10331204e40981da90eb042c0848874946b28d4137445188a20b7a578ca050a622bd42e94abf82da224a555c8031423284470042c7858e2aac4274a8b94b22a2c27d424b856a0aa412549558ac62552556c7370d891fb616987ec83db0c1402d81ec943b146c04e480b949a12c44054a178b1e187a406c20d05aa203250ac4c3095e248a28fc51f14ae285452942238982088c52749c786be271a424cb2714390bee17d8c8504d209b462e8aad190d148652b8a4f142e148204ec84914b1005600a809c94cf2afc526436b8312))) (q (ReplayFast.packedGroup 6 0x23b455f424b901215220bdc0d30012295c0ba82b5057e009c59a804f14aa0aec158817b052205ec00482b5057e009c59a82bb05620f4c46f866904d2002c5588cbb0cfe05d46608ccf0f46056c0658bd717da2934639813914ae1f1c16c89e713ee0c4c19182b1057605ec26187cf00b607845b38d8f1b9a1e3c3c38e0b009e0afc0138e4b14aa1e444d68d7b0b621f0c34b8d9b085637846d8869d141603ec6f78e0306fa092c75784bd1d021d544be891087a718340b688da8523236c4d689b102da18342ce87cd0bca21b40b788a50ec215cc3b382150ea6092e41680630b8622ac4ee88b714c905ee15a82bf004e2cd40048a5714aa0ac42a786190f9a293402d8abf02f61d744c889a082f7092c488817a84971d544168709068105ee403834082b7013c3c680bc8013013c15a82bf004e034c52b817514aa0aa40ad8a57056a0afc0138b35009e295441685c312aa0a4445588b700121e1c3c7841c801320b445588a514aa013c42f82b5057e009c59a817b136200220bdc8b702ea0ad415f8027166a013c52a874f15061d843fb85e51176189404c87430495056e0ad8b351332295c4ad88cf11ae2c44541817b119e235c54188d309be15cc0e2874f0f0e08e20bdc7550ea62ca4148899d118a17ac4e9891d075222ec04c8247029a1ab40bd415b82b62cd44ac895b0eaa1d4c594890d122208544558573116e0ea42f288bb0bba0264307893b048e16741e0814d0eba1e1c3c7884102f5056e46984df11c215cc08781c51116056a148ca5712b2255c46788d706ae2a0c3c3823882eb013c52a81750522295c479882d10f6277c4ee83d3119e235c22188d7119e295c390878706ae1074267444388862a0c11c4443856a0aec52a802702ea0a4452b82bf166a0f4c20d88f30562110c1cb88da88870aa415a82bb14aa009c0ba829114ae013c42f82bf166a20b41e986db10f6158c47982b10a9e18640b682e31502293402d8abf050e15244778b4f0c5d0f4e4168a5710f627744ef88f3114a1c244558805116e0d0439087870f1e10742678a64852305d415a82bf004e2cd40278a55105a2cdc4aa87c912c60aec08d85850ede08e2135c5e711b2060a11cc6ad0ec106de46c87be82eb0ad415f802708e6295452b88f1084e09ac02782bb0562236c0b9875d149a016c4498991134105ce356876f0ec1056e469816f0ce5013e52886e50dfa29643ab875f0272009c52a82bf05760ad415882a9084e142c3aa83bd121a056c0b981c5114a106c08d88c50472057402785f911ca0f0420d86fb14aa18f44d081450d8a162417c855d16d228544fa81b30db20d7c5bc83570ac206dc119817484731b9437e875514b224340b988a50a161d7c52b8a010986236c1688a4d00f60db447786e706be2af20bac7ab03bd05ce37c86fb0ae5056e46a88c1122104e611c8a4f004e295415f82bb056a0aa406980d114a22cd40ad875b167e05cc5278b3f0d0a29442c2813914ae1a2431588a10e7505ce08d834d075a1f441968a57067a0f2a0adc2b50472293c15f802705520ac415d8a5501a61a145288b35046a05cc3ab86fd0dca1bec52c84270ae6142c3a9875502722e1c488841b02ea05b40ad88e5052105d6311886f0e76013c2fc88e507820a420b9ca5504720ac415a82bb057e009c527868502e62cd459f87d1093a046a0b9ca4f02ea295c509868911e205cc450860c87971a2439d404f80f6114c465824707a60f2c1a58443009d1cee52b895d11e2183224eca4d02f3016c3974139827204cc39d874502f220dc24e48a18bca21bc4368573114920de285814d04991cce47e8a508e5f29340b3868789760b7a33ec58d0d85178e01382bf056a147c2138a508b0f20bc2f143598ffe1b6c174883106b112764d086ad0ede245211cc23905760ac452684bb02d60b7c02d447394b2146c213443386760e7a148c9a10d5a2a0436a86ca84731e442198a5514ae23c45268239050e257411a82bb0562016c2398a57140a2954478882d10ee293401382bb056a0ac4154857502360a44403844903e615bc54084c3159911ce4d086ad08261dbc33e86cb09861b541b64291905a0714528840f065a0e0c31785630a1614c2143ca5510122cf211cca550866295c4788239101227d211cc49d14b210cc5268235004e0afc15d82b505620aa406580d314a20a44213851f14aa295c4788a4d12ba19c42c389f514b2228c2b985c911a62bf428580a308e60d343898239050d0a463a9850b0e260594317876f150216cc36a86ad0521161e3b58a5711e222f40e288070ae622fc32685c915fa22ac2c3886f15b915d60b28732893b009c15f82bb056a0ac40698a5114aa295c4788a4d00b6127204ec09d0ae5127652687530e2601f4356847a8867009c52a82bf05760ac4219835f0d5a125424e849b0ede19f452686cb0daa0db402d444980022814200883714a22ca4493832b86560c9a219c4b514990f1e587811a86671a1c199409d8c9a1d42023cdf707e637e2013ca4d008e10e452a82bb056a0ac415488a114b2034c0688b37105a293c36d8027149e296421c8433078e112404e897716150f1e527816b00b61cbc299826f069603fc1e3880913e9009e52b8381086a2bcc5c085730ebe158c2718575004e1234433497788362192409c34b097614d4409494d8696) (q (ReplayFast.packedGroup 6 0x16d2394c7870e51168e0938a690b460b622b5c07303b5107e2b5841e906f032c17b80d88e17293417a822503421c2a418ca4d097605ac3b9830500b62d0a412c13107b62a523f9c03f007a1b121f4c3e914b11f8e2f388d90bb91f264e88a588f83373432b8a108f7f032c3ea42b18dca1d8c15847ab8f522932216c8b314ad00c60188045085919462858541085e140225cca3b14320ebc3284315883212e418a469d8d3a294219fcb6312f20cfa3c8c9ab16a11dce526805b09761392162ca570676254201ac1d7006a2c1a0aec8cf02b905e652682fd02f20b123b3c9e315151d7e1fa83ef12511d5e2a086fd14ae2bdc529474580b610223a1ca0907fe174a38bc8810a951c2e5268a4f14ae12c4034454d81a21532384c51f140a109a36cc745050a293a35aca4d00b6224a266c9a10515111e5a182de8187111c06143e9885e11ca1cacd8f0b621a5a061c44f072901e626189b305a213541ca8a4d0732030c38740718ffe2212037c07100de133413a406f80f201bc1f4469d881a17b234aca4d046231743b7869514b2291c558469594a62e0c30a8bd706222ac2349c43714ad1a1e0c483b8835b06240d68c71190a073a342c11f12dd19b63c582b31412294a118c23114a5192e1888bd7081a025406585f70aa508c612b831117ae18543c28b8314e6296452888310ef6025428580cb0bee08c4528840d163a0f8c19785528c471edc46645cb90861e8c66785cb1981009e5268189004d18863f987ae8497092c52b461d89f62b441db452b821e0424295428f8e7e12f4147460f803200844934603804e2932270c4390a3e13844ec44a182de26220bcca4d02f2046a1c8cb590f01035e2c486cc80d3293452b85970722035c03442dd934a37da137ca530f9e221a0b1c82d14a50436527816b060a08340ad816304de0434409425185ba14dc25082508bf329441df8716886f10dc38545e38d261a541d78d9a8b5b016c25a83948b3b0c4419a456182d6013a272ca4d02d6218a13cc4c305a20db20e7cc7b1481073613c8a54835f073c0d781cd14c9133e40383ba897b1e3c39f449993c61f8c52b885f14a511c611288248787298c1e1895f08e2295a234c9b31329114e52b860d16361872228c573042a1f440eb44498f821eac3104443918a0712210cccf19c9104e534833e87db157457d43d3838a22ac4178572879721a45888118878f1fd40e243978f5a2d9a1a7c80913950c9e52c822508e50c7e5a688728577002452942b590ba2942158c7870ec10a664bc8298855332b426085d6817b27d448080bc850f103452842738ac627cc1f1425b888e1142127c9f50e6215ca125c727082907be3fa866c83db26841f6417b9342104a0aec8b711550496404835f147d02d61e58a56804f057c0f78a80804b05745284009856a0afc01380250012293c05a847314a101a6527816b0056211454d806916c903fe527816b153609bc28f85d281fb05ac02e81dd075628fa05aca5511f200245278a4d004a05ac01382bf05760ad41588359105a12ec0f680fd143a09bc139809f01fe02bc409880906be2cf2012c6ad05620ad415d82bf004e00245268a5114ae293c01280b501a6295447889a11322236c0b28752816b0024527802505620ad415d82bf004e2934528815d14aa295c4788a0510ee0a1c15480d301a2016c4d089f50826205c40284c311b610040f081650abe25540eb834d065a112428083270032180c12d402585760afc01382b1056a00245268a5102ba1b6c1af84b5092a295c5278a55004a0424092838101a6016c58783c705be0784204834d065a0cf40b680b511b205ec2c340b5849e106c373850507460dd459d809f0ac6044c4b680b50495093e52b82bf004e29440ae8a55114a25f40bd8974804b0024527802500020f1a012ca55149a009c15f82b1056a0aec0048a5102ba26e43b784b506be293c154824f14aa26843b782b5057e009c0048a5114ae293c157864d03b2217c3b08215130200943a9424f863e093c38184870ec22ad402d424f8ede1b6c25a81d90e121dcc02d841b07820784210887d049d0c7e013800914a2293c52c87db077a0f1a125c499084d05ee50285e282eb05bc52a88f113421a044fa8991102e17bc2b989350c9a26020b9caf114b1057641688310ea903f60b980d101a600240138a5505760ad415887030e0a15cc4fa841b149e2de41af86b501fa0d3c19d809f03ae05742b041738012293c01382bf056a2944239882d10c9056e2348a4e81fb106c52783950d6a03f2004c00914a104e619d8960809f1a1c52640098272013c15a82bf004e2cd44cc80d101a6002415d82b10fa212740eb41398012013c52a82bb11f229643e8811b0b0a05ca031c76f0471002652a8a5711e205ec46a8d8f11ae233c20d815b1c16032c5eb8bed11be19a4134800b009e0ad415f8027166a002452a8a570a5a39740ba8cc10272392c15d82b10f2235ec2d8806314ae0e5c46d40638a9e18640b682e30f8e21845268c7315620b646f08df91b9a016c65d89e7112619fc66789f71d021e8c18986910f861a5c6cd842b1b621a7450580fb1bde1ae4701837d112a12f47338eaf1cf2018c42f865b13ba32b42258645062e107c2728e751cc639444018dff1bd6375418f8d830c9616b4423883d10820d2c12589928523) (ReplayFast.packedGroup 6 0x64402c810d195a0224201869119da03dc6568089080633b40588a4d0192296406780c902c629644f18a5482c7134452940f7998203dc3d1410d949e1a0c201869119da020465d810d14b207a40b182531561064665c867f08061a443db8ced01020884676808103221ffc07b8ab107b218540dc41919982333c672819104a62ac2110c22714b208845f6422784a62ac2110c8dd15c61a9c3558571079a178430888aa8323211c41e87ff05aa2fb446e89ed0196294448886e3012a142c0c8855283d3032452641ad84a619a20b1c7ff0d5a293c1068bed11ba27b417b8a5112221b8c04a850b11022d4452a8a230b26226c2618a4d0872212c034410d94a61ffc17440f78d5a2ac4129898f17d9033e4168a528193068416a854105761d02058c089080633b4356820d195a016417b80c914b229343ff810d057a02c402c890d14d6294a058ca55113626844fa80cf14ae12fc21c804d02d6146c0f4859715de1184058823d01ee076a086c20d0ffe295444d89f514ae10e41ac8a5281ef027c13d40cf8ffe1ab444d89a114ae12fc27240c994aa23e42c9408985aa32b402c887d10de083404482c701960e245b580c9149a1ffc2938c5d04ae094c1ec8bed01ee1b8c5c385ed1095032652c8a4d0d0e317412b825317da1ffc52988e3019221344d08a548193166c1dd408993ae2fb41298ab08103293c66184c10841016602c82bb019e09b4134887705aa043402c80cf04da09a4005816300b2275c06480590ed21b94067826d04d22fb4129825710fa32ec348859f0f4632dc6608a4d106e25a4529823911a61ab41588c730f1e1c8c38a8335098a32146438b610f6225e43de86df069600140ef85cf035a016c25d87730672066c585839b083620241d68911011202020d6ca57023a15cc5ba89a3080e17fc30481c482c732b465c867f0d221edc12b825317da08c40b18269195a32e40d68ccf198206e20d6c25317da1e34672883d04721be437d85730359058e52c868e821b293c6618683041a13043488ce5199e32e465d8cad04ae094c5f6876b021a29344b48a5311b22dac528840d1102058c528840d11b21dac37786ed0e0e15cc470891f021e16242f68a5502ea075c349871882c71d843a88631099e238410a844110c1043652c86f10ed6094c5f68a4f149a08e431686310c6a133c086880906ba03dc59988a4821b2964378825317da221452b810d02c6294c28f8765053508465278cc10b5e10820dcc21904a62fb43c682d504721be437d8573035a0a0439941ad84a62fb416a891f14a2103404a864b0a16064619783e28193016452c8a53166e295202cc0cf04da09a4005887719da100c43e886f0d0619fc12b8cb904a632b45f682d5041a032c1c481b901921a1c0c881ad18e231ec5208c8516c20c3c220803d05aa032c528840d0d0a0844468832d115a016441f40c984a62fb434a8a4d04a6066c12c8bed0442089c40288070dd2094c5f680c9121a0ad42f6840d14a10ad60b18a5881930324528838b14ae1f4415a42279096082c108890d08820ad2110c2211152184c113430f807a032c16a8a5914a2103434285a7115e294a15ac66d14b1089e38c8a548443236452941b984a62fb4404835d149a212c07bc211121a229446c8a52819f06e4404835d019e3174110887706ba31744508a5904c603dc1af880918ba20c452b879516e903de5278ab10576202416d803d04a62fb44eb891f14a2103410e8095075a12b407b80ea8443088445988a114b20d7c35682bb05b600f443e86910f46330417b8a4d1062009c52b834511262942110c88718e60bea067c0cf19da100c43b886f0442317416d80cb0d0e29320dcca4d056a0aec0dc866904d2317443b822709360c3c62e82b5044e06240dc866904d2002c5588cbb0cfe1a4442187a31982172c4188756861f29642a0830f0a9608bc3868a4f198221bc3488ab10f45033e13480cf0cd229641298bed10a2294a341ccc3149e002c2608682916731cc17d48a186be202459e8a54910f32ec43e88430d2121f60058cbb0cfd089e0dc866904d222840dc866904d2002c459887d056a221c62e818905760b6c1138a5310622e12459ccad197219fc3488ab10f6d22865278cc110de1a4455887a2910f06e4334826914b221f45278cc110de1a4455887a39976333c3d1487d856a0bd415d8c5d05b61ab401e80271062295c1a2889314a10ad60dc866904d2002c67684030cfe2ac465d41b990fa221c45086ad0ede221c43e825317da31740dc825317da221c356876f18ba29344b48345056a293417e896901960b6c01e80271126294215aca4f0f1a1d8437c86fb0ae62dd44d08a548373295c526883105fa016c52784a514fa06e415a48a1819e0e22449c40d1102025405b888b86a203aa443c87d04a62fb462e8a5918e60bec00583890d1e293c66184c10d061a446728ccf197232b4442883114ad221652c890516da294a1c4cced0806032c43782f7071121f662e8189149921de1b0800d00662932439c2fb195a002c65c867e90df3304527800b0d0619fc2d78cad197100c601881da830f061c0b281ea8af70c842bd486d91860712435c08703b521a616884c3149a078c55188da90c72934181816d168921862f681d6843b0254285821d10d515ee543857a908b016c52545b59336))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec12e813f14a6234c3c78a5502820624181805d11e2137c2b981c5088622dc09e814302da234c26f8573038a22dc2218a1303121e3c3c38303151e2c2429b853d098626b4420836d0e7e090c0f881f503a6298c20b845483d7295c418849d009e12ec252816102da15bc3ae87d111a60afc1bc8981056e14dc29e80350ae6021c0e281db081e0ce4197875f16160fac20b8506827b23c43c78787060604f40b781eb08aa126216ecb2d04c606f4261844684c71b6c596882b152104fe527807b0606017409f8a57057a158209fca5511e201ec12e86ad13421a044fa813f11e215c415f8a530606017440282bd0a6e14f41e6836d03b222fc2e48afd0146044420b8283040d06ee16e85c080f7294c52a807b04ba234c52881bb037a062418180090fd907764f1872a837b268434085930fd223ec36941bb84ba295403d878f14a6234c0a0805d03ba06ec3ae83788377097452a807b0f1e294c469814103120c0c02e81bb14a6295403d825d0f1e234c0a0818900ba1d7446984df0ae6284c42f88f10f1e1e1c1818a8f1612050c0ca89ad133a05b40e288b7097a074c12d87d108ba1f220ddca5709761f4439784a508d6218c4a9875d0312260408d819504c615cc01a82cd038a021c0dd81bd081e0d2c179449994ae284c20e87cd0c320eee229816d10d10de6486815d077a0efc0c488d30012065401a89d3042a1614462857314ae2c2451f89111426265c261841b097a04441dd42f383b60bc6197837883d7106c47041dd91a61e3c3c387210e2a1c944188a5709be15cc0e9ca5711e2071422188b70e9e1e5c22989ad1036181c53241418ed61ab44d0868102820abc14582f30aba16a412781ed138206d60d984f480f701ec1818a53031200243f6407b94a201ec21c8a5504ba294c3b586ad13421a044fa859303da0504157828b100a074c0d982f302fe0bc42d285a90c521d4429189c10ae613d44c0893f128624d426481cd03261eea03dca4f14aa294c181805d09320efc1de81dd0eba06243b582250012150c01a871300f606d40f541dd84ba294c181876b00ba1ab411287190012212c2c78561160e295c389807b11e207740f64499949e2954112850b0c661264280468f84561a3a391cdf707f637e238fc7b105b10ebe6c183ae8cf728c451482e088ab164422f8b0a85d7115422e82de84bb15040d0875d04ba10bc52b843d087611f421c830300ba12d40f08ab506be10245288a5514a61dac4c080090cf600d410582eb045e15cc16681c50376103c2a280868cf7050438c82af1342163c33d85b3160e0d2c10582330ae60a6e14d81de84bb017438f84b5156a0d7c5288a5514a60c0c3b589b90d5a1c6415789810b1e00241b9825d0f1a234c470841b15b10976527825d0b7e089442f87528e3f2954529889b14ae10bc01286da83ff37dc6fc839107f60fcc0ff468394621a0a386ca3114d91b4e39b8ac885bb1b4c16e470b94ae05443ce470782d612ec22346f98d020eca1d7c359075d01ce10280728dd316c452f46a79366239a156c8f70559115e22b845f088d1a6e051879e8d330aec6764695949e14bc3d0403190ae00c2327ca4f1986130432746938b4e3942347c5b114851a1626088c68d07332c336c4c1063519a665685ce8ca31f04401464b812a1df21a9c353149d191609387bc8c87202420d88a48c8312ec526463583e601440394211842232b43db4631857610a2114c00f0452051a2bfcd850afd119e52b8463159e119a059c16b02ce293c1a68b3914a502b605980ac8c4b12ec2cd46238ac61d9a10bc71f14b102160688217010918765278a1f13850eee31288630c550a061408a32875f290c1dd83af1b2d185657d8a548c2300cc0eb437f832e0b4c16641a990320dfa025c1a90095131e40384c70ae5183e3128ab5154917fe3408a5489cb096427245ed927227c2163c2c7140631cc2ce4447888e293206ec0dd125a118a2f1c51f0a3618622f0c5150a3220622cbcbd70b2d173e536831b0666172e26084408b4f200c5b38dfe8b37293402d82fd03c1165e2ce8c5d05a61a1a2c3ca410fce094a2baca2f0fce0c3a2b8c4c3096a2642218c43106761f72268ca4d05fa1ad2267c2bb0599131618c8842864f29642a08326895b146c109865084df294c417826e8893235441788a4888333045174421949e330c2608ccb1525094e1298a0318e62a12203c2e114621eac62e40898cde0222058c00b063219fc10880b087c7002c18c867f108602c21ecc8090d310f3647b8a7e80ab06b402a43bb9b66282a1c7cdb3141d0e2e6d9869a87131f942f143598fca367219ac7c30bc50c4e67183128667338c51342fb85f632e2134c26919710c661348cba801709a40054311903a190a187c81d0c890b8640e8cb6858f0c4432042b5862219a2129c2530c8103f607e8a4c853711240ec406980d2293a13dcb65149909ae3a18a58802b006400a425d8e16293a12bc7e314a509463a28a4c847b26cc52d423996b62962118c01f0c1d089e1c78a4e844309ac52941b7836e294a0bdc8f902f500ce1b08032841f1bfc18c41e9821e20920dcc25d14b1064630e8a5882c7102c128410d91ee0cca07bc20f0ae9033e52988d90b0d03263f8882b0f5d022633f80888163233417040898c460b8202cc05918e60bea02cc0590016) (ReplayFast.packedGroup 6 0x1aea212c8951cd10f366f88e04875737bc350400b801619fa1c2c66f0cfd0da675686d686ab3ab4332434f9d5e1b5a194ceaf0ccd0c56757866486230264237430b81a21092181c90b14990b8658a834e85b71bb41e642c58a3e17b2048c4d501210afe48985470d9d061e0c38a4c8283050452642b784a619ea0eec6eb03b90ac63c7888c8527192c528424f8e0e293211ac62514990056006801480970da4025420f946a293a0f3c43114ad07560dd83108067003401941bd8246083a0ddc2c705c106d617e884b0ff9015602a8a40831f23c44cb89ad1325062e215869e821b170436881ba81b30e841c24007800e03f452940b78a2e0c2c18a409d83ee0db2048c1e706da05b4181867880e71424540406f949e05ac3a44007800e1ab2018ca570e220b140eb400780de001c5278073013a202416d8a51007a294c2a1840d0062047c048800901d500c601e840d0c9222044188a5711e2062c02d83050e1e061c01881d7134220d4194899102be21a204ec06f000e01cc4d082930ed22014403864d0ec220243ff8a53001224ac01f83730a86063c52b88f103da26c42da8681028a293c528840d110202dc06c862d013a184c3a88215021a260428589d30062250c49f888309ae132206cc17f007e016c527830501b218dc3cc8423028221641a8834b0ad5063e02d8a4f060a05ac25d877303c607f425d8a4f0a3605ac18282250336067c1aa8a7b03ae0d2c219407380e6001c529876b038a184c38c8831149d01ce52b806f11e22bea018c88110b5001e039806f14a600c40c786b10d6622fc00380310d661ac4039818f14a6234c11a845511c2106c02d84bb161611ac19c83510c61001e52b88f111a608d40ae87f702de238422181c50836235c02d860905fa00244d084990d36264c0ea80070a46130c1d5403180de294c01880730dca01bc52988d30ce6062403d81b50ae606f44c0403194ae137c01888d30ae606d20dec16d0b2106d646981c50c262df42ae898b134101ce0378a53036a016c35687690e321b9452984bb00e6234c3398613156a2c5c0e241b594ae23c4469824e80e701bc529807311e2234c1274073897601bc02d876913421a04356814505261fcc38c86e514a6150c4698673055e184c17e82b1037a067c3c7855d038a264415f8809036606d44c089bb02da294421181e3081a274c22886490282021442c406f94a6150c0378a5700e6150427a407380de295c15b8a4f14a6275c004807302ce0bf435a40738d5a268452887d106ca075c17e8a51081a016c1af86810ed21fcc149864915522b9c1a883a700e50ade0378a57085e0b145288881152e1dca037ca5303d6296403782b70a8213d215bc05b06ca01bc47884b514a607ac52c87690d02294420687d1056e293c50986ad134224ac0a281a1097a11743938563039a0cc44e3847f14a20bf435a80b316190ade52981eb14b229443e88881152e1dca037ca5303d629640378a5106ca0d7c3a6832d0a8217ca037c35f096a294c3b4868114a2103402d81a100de284c4d086ad0fe61b2c32485b9046612f418282b708fe1f2c2a242b786ca294452981eb14b20adc2d245b98ed2268434086ad028a23c45298a1300b612d417e829115da08fc0ef45a98bca1772037c36514a21034340876906be294c0f58a59149e0adc4d086ad0fe61b2c324806f0b4b23c452981eb14b21da434089a10d5a1b2c182805b14a212d458781e109aa0d341028a4503b608cc22e406f86be29442068649149e2204182805b06ca12d458781e109aa0d340eb8205065a293c528840d03b6084c04f806e8b272944206834d10c1148e3948a4e846b23643c6898f11a608d4561409d900a0272179c6ab113d08a621e822883a70ad463d85230b420bcc0e9458783b21cdc44f45078f6225e4283447b980219745ff404d809a12921a7c8f5098611ec4c485b9069d161666c86d919ad0ed601180210769158600c801b0769150e52c86f10135148e55782c68a0f25c43de45018bb2171c57e44658a3e11920c5c18b005913d621789b8897b293c37285df0e7a183a137ca130bca09ba003c7630f0e1ce4003445d94aa1ab44d0868115ea2b1a22ac8bf0db510962cd886a884312e46ea440f98f6161a018ca5301fa00c21d5c1f709a90e3e112828e86f3330c3418a4e85e70b843f38a3085bb06b4262825d0f5231741708420857f06842b989f4806300c452b8a590de22bdc52942b786ca1c5a147c2f500120b320f5c6f110bd00c6528807b051e01ec0f5805d0062294a147ca4f13a9098e21281da806312d417a81a103c2102415d8541044a0b3411a8a5506be1dac39686ad0bfe26840df86ef10421b4c36288e1117a163c20d88d90dce103c324803084bb28c421042358dda1ac433941eb94ae01ec39686ad0dda1bbc2b98b09134229520e8c1d11435074e665866c828308d40fe86e080f71d6c03d413f9b9a290a09eca3b071d01ee03d8a5301fb1fd443640e589260eaa03dc07b14a6026c52a407b827a04fc3c787870f1a01ec12e8a530606017436d8b2d0ffe235441581c5088605bc45b82bf057a14dc29e80e51366098c52a40e594ae129452a826305ba06f407e89af02da0a3c532824313fe24a431580a30d360394244413d827e1e3c03d825d14a60c0c02e88d314aa29440a0818903d6)) (q (ReplayFast.packedGroup 6 0x2874526877302d60c1425d805b0342083c272820d15f60284404802b02b5014e5298a59105a1b6c52a88f906022ce45278a570e061c14432857308361904526877302d60c1402d8b0b09ca0cec19c8afb152e0d7c02980a10be62d7a1aeca5913ba27ec2e642379bc208da015ca4d09760e9c028802b06ba212a2c3c7fb0b0d19e66e686288ceb162c3634673949e083417a816b000a270c34a80a30305118e23180e107c10c4e00c831287df0cbc1f74353949e0bdc52687730fa612ec02d816b03360d741a981d6855f1dec157466f949a1dcc0cd82f70fa620b445284e311b22c2c19d811b108a075a1ffca4d02d613420adc15b16410c067258a550cde294c52c882d1c1637346768e5f14ae2f5c15a8a4d18e605ac2198319001619cc6c785b109761dcc418805b09a2068c62e8de11d0227844d0859d11f235ec3ec881708062024402869707fe10ac26288cd137e290c1808dd50f060de45b18b61062617b2339ca5304f629621ffc3ff14b119be52c8a53149e28244168a550ab6295c12bc6ff0e0219bc504882d11f21e2c45284e311b2268408aca4d16160cec171805b05fa1f642c8811b04ae00a601481148cdf1fec174430d861a2932026ca4d040a013212bca4d05fa15cc12b87d9046a177a334c0510821015602a8a4c8ccf0d7c3ef466590120e7a319ca4d0312164408d8034855f1abc157458d8ef6163446186328947284c251441f94aa392c296841e8cc32d8432fc7b10b4518ae33487a904bd18961d786251baa18aa2adca590ab6174a0dcca59105a282457081b88cb7296447c85d287770eec20a4263860a098a32bc9450bb90ffe504826b07fe156e58c855a861b212c3b943019bd618941e680fb06fa2004360830d0601182630481d88c4320cc310464b8346062440f46459b9a18a2045c1890115140e08d82fd0eb106462818515032118d6133881e8c67172430b462b8f3637ac1be83470c5511ce38884728c57208c19286c1069e0a2418a865b1c960c32314c65715550f3653b83cc8c4b37841d546238d32215230ec2bb136d185636c87468947295c4ae84a28c1f29344258178861f20f4187460987fe0f6c1d441bd8cee06f2303c7850ede0b0a300c7790d85173e08d87d4837b1aa40de413797ae097c0938cad17ae31741638cb50b9e180409b85068c0332b45eb8c5d058e32d412f871f0b9d0f7e0b683de8be7006400d88128bdf293c0b582f50a3629ea22ac2cf08a9171e0b085c686bb0cec1ae839a805f0eb401745ed929a076a14bc82d14121ee2062c093052e0fe406245df80b62c2c42b8aca85671e2c159425f995a31741638cb503aa097c2e5c31b107a32b42e7831b061f088c28342c5807618d2129ccad17da094c65a8ccb17ae0b1418d8333000a0a54534830e8b8f269c0f145c185a61a1a2dcc82b04cd16162c78b06858b094c65a8bd719960c6c1998585058916a62a087d48b4b086c109855e8227159c47581128a3b28f41068848899709a4005421798022ffc16c865f042d11ee152885288c316c4329445585ae2062189ca4f05ee083400f802102b62a8430e4135995a2f5c2ce8a2f026907ce54985cb062504d628e813503e5104e534847b07210c3673c852d08a90b1616c830e84f720b436d42178cc2132a0f9ccad0bfa104c2bd41b994b220b4504855a813739e47288e63086219d2045c1f3009b0bf40264007800e022c0b98a52800f022c52c8a5513c6026c21c81b90116296400386f70dea15ca0dccb1314a5001e10b8a5314aa268404d8439000e1f6452b816b05ea022c52c89e30d0217bc25d8b1304361bac186883303722b944e6802b14f60b1419c827a861b10e410d86f71172122c34642178116296452a89e3013610e452786eb1626294a04dc08b013605cc529409b8116296404d882d14a5026e52b808b14b229544f188f91342026c0dc82170d6e147c10d86f70dea293c17a816b04ee29ec2b987d708c20c322c9c8f915f5164617e849c8aeb2d8c3c044758662295434089e308e9026e52981a30342022c52c8a5511f2026c3008afa82e72964416890502e515ae5298a090b510c061b483008a8f0d54144454384162c1a1dcc0cb077110ce21982c68a4f3a0432d4523839e231a0ffcd7b075e07fa28bc931126513d6529882b164513560d081a3161112f642c81e289332464075407380e61b0a23cca2f0c8a15d2235ce4b0f4d117621c861487eb26144bf8604811725a4003808b109e294404588810336067c2c9438d8ae61a32045c00705fa032c04582d506ed022e527808b023a29544d081a30336067c58485730416164a0fece5d126e188c2f7408b800e0e3455b8a5714aa294417e80cb05aa0ddc0cd819f069a1f44425808714a2001c17e80cb06ee1f44425808b081a067c0cd834d034612ec02d852713421a04149832f0aa6058414581fd03c50fbe1f78a38871b001c06582fd07190fbe1f783f514c5115672f8a571cf239ec7378e710f5a398c23c8692800f001c52a41ff8f0607fa1b3ca9906ce219a180c301051111460a8850688671f9c0e743fb862a0a220ffcdd507f507e60ff800303f10fee1d58deb01f60f341fd4425917615ca02ac2530fce01521fdc6b906fa1ed21f9ce51084907e66fb8df90f020fec1f981f88603196c1aa42378602380411b4431912a) (q (ReplayFast.packedGroup 6 0xa8e7408368852f3a04331428b951a0eaa137c38b075508b621583aa837706ec2cf42299462167a0ffc4b91bad075651d8dd6836719cc5264031806218aa0c2c47314b105ee02a82dc82cf128c52b415b885e1172058c26f14a501ae4d882b080a7005c114401580420052018c055080d00a602a8c730b42101c5268a6d0fce075200cc0530062014c528806b003202c4529882d14ae056c25787d1149a134402d82fd0342059c0b6816104f60db452a811b11f200a41eb88a502f2261c3c585c300c6121c455816902ba1e3c21285090c161b32058c01914aa23e40298a5100d6295c3e88a4d00b612ec17e8a5304f602c44d0817b0c1e05e412b820b04b21f642b98677099a0efc04285c7024905ee4d0882d11f2014c52b82bb0dfa170c3b786ad167a05ec031816902ba20143c3878f14ca06cc14586cd0c7a19dc2c7822d0a860e32045c08b149901ae52a806b00a6006452981dd006105a64ee89fb13b502de0ca816903ad01de21b830080d729540298a5114ae02dc3e880190a8213b427584d3149a294c01882fd04ae04ec0928093057e224415383fd00ee01ac14b8116824b20b452682fd0976016c1a5818504b21abc354849d023600a44528809024906164d088f915f6205c40489a1149a12ec02d834b0bda049400e84810cee05b425e413b949a08d4151884b011a02aa092c82d073e1b9c171856b11c102de00c827b14a5013645f802f91aa1fec452401994aa014c0188053043202dc0178a4d14a2295c02987d10032142c54583bf0c1e212c356892b057616442c2402f809a293402d8a5709760bf405b89a114a6014c52880190fa2142c54583bf0c1e212c35682bb0ede08d40278591005e00a405983ad160e244410485ed0b1e20143628871078223ac2b38184816f014c5288019009a295c058ca8902c6293405b82aa813b293417e87d110960b042c8811a80eb1f44319405d918a26742f5404d803229440298a570a1608645c38a8a803329545298a5114ae014c02e87d1024a1dec29e8537156e2934155803105fa016c15788d300320efc4258591046a046c58380290b1e238435487188033049452b805314a22adc29b853d00ba0aac1578a530062234c2ae8c7317ae31742ce8a4d056a10cc02d84bb05fa1f4434089a10a820064157855d18ba12ec5eb8a31056e2d8c5b08bed11b2238409882150d521a3408d8b4b1012163c58f8087160d006600c877302d60c340d182b90fb2078c043828b101208142e38b1e8033295c02981250a8201740188a4d05fa016c52988d314a22adc29b853d05560abc2ae807519da232402e85b11b1e295c02981250a8200c452682fd00b6294c4698a51156e14dc29e82ab055e157403a8ced17ae0ad4639843301621a5c6e6842b0632084446683cb1af6378434089a10ef6382c7408e5f013a01742d88d8f14ae014c09285410062293417e805b14a6234c5288ab70a6e14f415582af0aba01d46768bd7056a31cc21980b10d2e0c6410888cd04562a3434089a10ef6373400c864b009a19f200cc05d003237840298a531c1615047408e5f1c9607fa04ec7830c4a29343c08391046a068c0a24075857a1b944fa804f076215ca02ec0530a8204943ff805d055e294c59686db0b720fb202ec0530a82293417e87ff134204943bd8a570312294c59686db1056099c25f83ed0b1204ec03a805d01390aae3e88a4d011618cc17e81890976016c1df80d1010e08d4185836d06960cbc19c875f03e20d6c5858417061107fe155847703fd0c7e46183c6855735ec3c181ff072e1892126c1d706221bca103c129093e298a0acc28d165e053c126412594a2295c02987d109ca29340298a5114a60cec52b84bb0fa204946568a4d17ae0ad46398433196a33046658053063e150474082fd14ae2944529833b1bc2016c3e885b11b1e382c62e859d04d21edc52a8e5f04b21ab435786a90b2208d467688bf0236022446685cb0d2e08ac5468dcd005222943fa85731af61e0c1058625005e1e02092c125077e212c2c8823502360eb401780e3163d04966568a4d17ae0ad46398433196a3304665831f00a60bf429e85370a822adc52b8a5114a60cec25d87d10b62363c62e859d14aa268413487b70a16081c52682fd00a614f429b8541156e2944529831f0676016c52b84bb0a16295415e82ab0ede08d416f82bf06960f9427c8459024a2c2c1cf882f0c850496526805b14ae12ec16f80530a261164585839f082e2024092815901ae0fb2103cced011223342e5869704562a34103820b1096164411a811b075a00bc5838377163e163c3c28093163a1dfa103cdcd1d02293417e8a571bc2016c25d8e0b1342014c528850b1cbe153440487f50ae635ec3c186770c4a133407a80470e46171c103834b03c60f941cf845909f115366e68e811c16397c0e288c31af61e0c3128df71bf203d444c876d1c9607fa272c30d089b0efc2a64029949a106c46c80290bbd0f96226866508b90cee52a89a100a62cb436d87ff1056099c2a0898d07da205444f431f94a2295c02987d10c660efc526805b09761f442858ab70a6e14f417e82d3031218cc15f831f094a0234197875f07c90c0608d85c082b710bc3334031949e0bdc52b8a4d0ee61f4c037819b0061014e5298a5506022ce45278a59105a295c47c86db00a6) (ReplayFast.packedGroup 6 0x392c000876b00ba00644788a5303d605cc262805f1b1e01c462e86f9055e1ab42da81ed13ea268434083ab0b3a01bc6bd89b1100a05140868e5d1c161a443268dcd0d2e018c0bf808300e2000435683ab055e006447889f5100a1934031817f0ed61a044d0814503da26c452985b500ba1d4403286270c5a05d433882ad13d624d449f894314ca17c445b84c907aa186a041cbed0c6e37843cc8adf084603ec0a082a706fa1e6c52189bf04ba197c0bd4071803223c400080710dda1bbc2b989f480e300043568a4f149a0c14000818900b60064478807105b6130c0f6407180be363c0008019010635ec5278a4d060a06243018a5311e22944170878102e6058c3b58761001207ac0388a5114a600640b9800102c61dac3b08a4d0312293c418830500b6017447885d511b218b43a8878907a615cc45b874f031e050c51f81d114ca05b426180910486114c0fa81f105c605f45b984b680e3022c5268a4f1bc22fb42d88bd718e60c2415a84c50632002c34886971c1620c472e87a9060a016c7258a53003205cc0518111087e106420b8dcd15be03ec153837d0f36290c4df825d0b4201c4600408b811615cc4fa408b8b9220bc57e4071825e0a0c181405f803223c40008a530ffe14ac353871a80770e9c01d8a608003000452a4055845e03441604001949a0bf4639801914a6017c4698a1319da07740008c5d055e1dec08e807103ca01742b988bf1af61f3432c8dcd0192015400c89b3055e07944d0811d11e213d40454055816a0b6472e8e0b003226cc2d88bd7056a0c2418c800b0806363c34b89b10b3a2684478852d05fa135445288db11b2233c0b68bed0c1a01544ac88cd0d92392c4df82ed0675032602f8a5311a6006400082af03ca2684483408b8ae6229420d811480ef0d1c1a74001949a1ea4529805f03ba0064478852d17ae0ad463983090632002c17e817311a6284c2d78ced1c9608642e08e0b079635ec20180c90262043c000882b100a1f3443c86590e36238403b811b016a0eec6e6891705b2363c46c8e5d120e16c434b8bed10d2168402a8165119a33044df87f901150326529801900be234c064408b946e0aaa03aca4d00b606540c4816305fa006454487d1061601d411a808b08ae013c252850302360d3404381db088a07c40fa853d07dd015615a8055063208a43f381ba819323c408e838c80e316343bd80190192192c340863504ce2bfc52e81f704f1017e52983cb14a600640b9805f1c1614dc29e8a4d14a206140378e5d1b9a006452a88f1134201c46c78d7b19da2f5c15a8c730612131446689bf0b62290c1f186970a5a392c15587b3004e31742ce837916c62d843c0818b01f60a9c1be8de10f3501be3e8806e804f016c00c8a5511e226840388d8f1af633b45eb82b518e60c2426288cd137e16c41f186971c96293c17a8189004e378414580fb054e0df43cd80470e462d9c3c08303026604a41624185803229544788a5302e6017c5278a4d05ea281441684eb09a6217c37a86f70ae6229420d88d900b6268423a838d12462b5426a806d00021f3426188db126a166c0b283c7069621141d686e680bf0adc2d88a4f14a600640b982251af6293417a8a5119da2f5c52a88f113421a04639805f07ba25ac3ac819b033e279411e8c5d069a363c2ce818503fa29520c2cdcd1c162f5c15a801914aa31cc18483e3098a233419a852d1c9626fc0c28a4303961eca02fca51149a294c00c8173056e074c6768bd7056a006452a8c73061213144668d7b134223c40388d8f137e382c068805b00be39741f183350a5a392c2d88a4f05ea23640c28dcd0f66290c0e5859d18ba11c40df818702360eb419682f5031211c40df81c906da0fb4354857083a72fb46768bd7056a29546398309098a23346bd89a111e201c46c78e0b00be39741f183350a5a392c2d8832918ba16740e9838a8653293c17a89088397392c1bc8b6316c21e040c58de101f61e6c1be82a6830b04f470581ca80bf293c11282f50a3605ac3e9805f03090ade5298019140a24140b98a4f149a29544d0885f15aa1bd437b838d0ae62dc400087cd15f624d44b583c68397373419441c988e207240e5837a854f2954725852d0862200415382b7062a0a2218bca551c9614b418b43ed8dc60f4a1f2c2ab1b990e5e52a8e4b0a5a10c41f9839687af0c9436082a305120d5415b88ff05b90c362bf842080df293c526806f0619074e6618a4f17ae0c241bc866103a50f1e52682fd01a2046c425830d02ca236c30243b194aa392c296880108620e5a1d5c68109990e5e15182b70a8d0e2e4df87b3027a0ca46e6436986fa18a440083178f4e39d418b432994560d641e6832886771ecc15543178d820b741b442ab827a28ac1ac83cd06750a5e6e68a2a84df04f40ea83cd06fa200415b826f01f61ae414b8317055639d432287a680bb27bc02e436985560a5c144435b83462bea15ece7505790d666f0826e865303ec35c8328817b1e3405e433b81f60df419d42c581ea0e441a582c4869f0c9436082a705120c5423582dc8677200421882b9056e0fea194c2a706fa0c5c40082b706290c2e526819b0b210c2615a8433149906b652681ad081d0c0673d844a85bb39ec29342bd9cf6160215cce7906510ade73c8526856336141ac42ab9d0216da153ce81069d)))) (q (q (ReplayFast.packedGroup 6 0x71c4de861e80df2944000850b0432058c00c8a55149a0bf403c82d3121214f40ac85b11b1e2f5c6398309056a32b41348ced01121a5c03a8e5d0f6e23340c48377032a382c3d4852d14a60c7c6bd89bf006a076c197838300de106c0788107113a2ffc5f6882d0b42020c05b406f8002009c52a8019149a06241698a53063e2944285821902c60bf403c89090a7a05640ca803503b60cbc1c186e3038a201c45e8a1306ee034402d89a111e20e641ec806f16ae052435e86bf0c2d020e03387b280df204c537839d07320b8c26185f5041620bc2f2824c806b08642858b03036200d2024c2fd01a6067c0248a2080cf1c3433684410665013e526805b12c2117c0274065876a158414a405d86962a7a01ac2191205009e00c800114aa23c45eb82b5195a09a42658a4f198602042608a5318e60c243ba8a930646009c62e805d14b2022c4168b4719da14c41ae8d8f072a0c6c6e689df0b6208ac52180671af61ecc1ac8a2b079a00d400c805d14b22d1c52a8a5315ee086c502882d149e293418288f1044e14cc05180651cba2b6c3b98b0b13ca106c32b40658032017452c8b471b1e000452784c117ae0ad465682690102330c52a8c7306121dd45498a53011633b418d822b0b62373452180671af61ecc51583cd09960c8c1ca83591bc2009c62e859d16c2193c5248065068e0ec201ac0351012248c70588a50cde26b44d8837d0c7e23644678e5d05922fb436483d705ca08da01ac067149a006402e8a59168e294c57b821b006a006425d8313069601bc1a940359cba378400c805d14b22d1c6c78001149e13045eb82b5195a09a40408cc314aa31cc18487751526294c0458ced063608ac2d88dcd1486132c1918395045a009c62e859d1af61ecc0388a2b1bd6382c1be863f07ae00d4048406f88b60e7a033c01914aa294c02e8a5911e218843fa88c309de1faa02ec00114aa006452789a1149a0c1452888f10426016c02e86ad16ae019c0af827f03c2078c05482a510a5019e0008a55003229440378e5d1c16293c033805d113637842608bd7056a32b41348081198631cc184877515260d146bd8d8f137e132c19183950b62009c62e859d0a5a3734521822d1c960f9407d87b3054e29e41be8a2f0aea1e6a033c001149e13045eb82b5195a09a40408cc314aa006463983090eea2a4c02e83451af6226c6c789bf11e207b44d886ad0b6a26845ba8805100e132c19183950b62009c62e859d14a62944296882d0b8610040378dcd00c605a4705815d1cba378452186c9059229941168a2f0f1229e45f687b30106175c0388a491c960c741b4405d80ba019c6768a5100de39742d88001149e13045eb82b5195a09a40408cc314aa006463983090eea2a4c18d802718ba16745b0864f056229340af84cb06460e2470589a1060a23c45958d8f145a04f41ac807106fa18fc1a780910fea07bc26a88da8123293c2608cad19862f5c18487750636363c5168e0b1492075433c405d80ce29440378e5d19da16c45298de1063e000452784c1195a330c5eb8a55003231cc184877506360ad41348081152623c45958d8f0456132c19183891c16009c62e859d1af61ecc09e835900e20df431f834f1b9a28ac3148deb00b900d601a882280cf000452784c1195a330c5eb8a55003231cc184877519da0c6c15a826901022a4c5a38d8f0456132c191838914a201bc72e8e0b149a16c4109802718ba167452983050a5a019c5b085330c9e378426e8a2d063e2924725826e80cf294c528831f1bc201bc6768e5d0b6235ec7058001149e13045eb82b5195a09a40408cc314aa006463983090eea2a4c265832306360e245a38d8f04561ecc09e835900e20df431f802718ba16742968e4b10020c5c6e68a2b1bd60da402ec8230ca600d63c08b630c9d009e5eb82b5000232b413480810996293c2608cc314aa006463983090eea2a4c1918a53012200045278a55003226845298a4d060a294447882130a160a0403c8027068a2dd435681ed10122d5c434816502be0d2c1cf8035149a293c00c8305004e000452a88f103da21a40af89a116ea20241a2821314a2142c1408a5300ce017201ac067001211340ca803501760482048ca590116024467683cb1b1e0e5418d8e0b1af637342d8883104561ecc5218e5d14560d641e6837d0c7e0ec205bc5b11c960f92013c00114aa00645278a4d060a01e44188e5d0b62363c10984c117ae0ad465682690102330c63983090eea2a4c5298a5119da17044848b2702c614f418d8e0b04560f2c6bd80b70f6604f4013407991e22caa033c5190a2a06241698009071e11340b184d909b6019c07b81db065600d2033c05b007604ac10389ca80bb0004527801914a620b42d28a510a160a0452683050a660d2c18f805b03120b4c0ca838f00ba113427584e701ee075c196832b067a0e0c0ed86e300762aec033807907bd02de068819505a6016c52783050a1613ac26e816309ce14f431780f703ae0eb4196832b10920e0c538849f080a00ec13e80ed04e9024613d8a52811726844788b75070210d4402838c81070c3463985d680ef37840324071879a0a5a032c1d5079a37ac1a1405f86fa01da02ec44d032a1f4438880b680032954529805d11a6006400084df0ae623c44fa405d8b622f5c15a8c7306120c640058a4d14a2) (q (ReplayFast.packedGroup 6 0x23c4013802b1012000452c8a0714a62bdc41687010e6a293417e89a112461a3426a88db0f9a07a40b6891b04ae1832000c02b101200640008a55149a268426a82fd00b623c449184c306da00d462e8a5316ea294400d80271426236c57d86a90d5e22fc452841b02fa117c0b682e30e762d9c6768bd7056a32b41348c7306121edc466808916560e546e68d8f11b22fb42d185a100621a3c0c5860d12b22ddc46789b11c16110c18f86c91af61ddc1868a49079a18a41be8325068e0c5a01ac02b158a0d845288001149a012401a81c303821c3c37188c305e1017e20a860d02da236a024ca53005620240e2402b804e006452a802b00be29645298af70e021bfc52689a10091017e0158a5100be00640008a5511e2086452682fd13421ab45ab82d10b3601bc039847a80bf29440158a4d0037294c6768bd7056a0004656826914aa006463983090f6e233404489a105fa0864285884716c2006c4788b2b1b1e0e542d8805b00da382c6bd89bf00de01cc42982490f0a0b4c04c808d18ba017c10c850b0fa204ec04e405f8b3a397403387b3027a0d6403a8dcd14560f3402f8629149217f46f08deb1046104c1c883210b162fb4323861e80eb006452a89a1004e06f4352804880e72d3c054809703462d5c0f1406f815e029c0f18a8103462d5a024cb710ae60122036c8f10fea1f8426a859a80931354261859a8057009c00c8a5511e2268452682fd0092295400c8a4d004e0bf44d08a5111e2142c02d802b0d5a1cc405e889b16ea0aec2da881713222d5c2b9880506821e1c01d841b004e1bec00c89b114aa23c452988bf0bca0c441e983ed06de145c462888f035e2dfc1f0404994b2281c5a381bd16de1cd432d805b0f161c0449184e309aa1a34261817d009e0b7c171816d0bf6246c229403b94ea0e62015cbd7056a0004656826914aa006463983090f6e33b4466803b18ba16740248b6300ce2944529806f1b1e08ac013808907120e9c7058a4d00b616c40368075083604646f08d7b0f6604f41ac807106fa0d1c0158e5d069e01cc5b388231bd63734515407580da2f5c15a8001195a09a452a801918e60c243db8ced119a00ec62e859d00922d8c0338a5300de363c1158027142602241c483a70006382c526805b0b62268447885f3073a0e6472e82e309861f84125860516e235ec111882f07521ecc38e813d06b2330451785fd149207541e6837d068e0a9a039ca1311e21a244ae80b50d46153a015c3a7149a0bf400c84bb06160e7c227845f08b600ac006812080db294452a80190092294c037802714260e9c0018a4d00b620b40de80730836138c40388050ae61e2c304820b0bca15ac1e7831107da0dbc54f815700da130c34488b480e7009c00c8a55037a0e9c0018a4d00b6268447885f3073a0e6417184c316ae092c48386af0c1101be00c8a5511e22caa024ca51000200646398bd7007631742ce8a5300de33b402480731b9a1e0415a8cad04d20c243db88cd01120e546f08adf1b1e382c2d8831f1af626fc521879b06fa0d1c03a8e5d054d01d610c8a4d09760c2c3e88b1f023601d41df808680eb1f44526805b0432142c17e8019013a212c071825b05d60eda039cdcd0f022f5c15a8001195a09a452a801918e60c243db8ced119a02241ca8de115be106c6c780271426382c2d8882d037a138c3fa878b0ae635ec1d488bb041617944df889d01320dbc0c18a4315ae1e6c033837d0f660d1c5158deb104601b472e8325062d01b610c850b004e29543e88125013a0ff427583e6809337345eb82b5000232b41348a55003231cc18487b7119a02241ca8d8f0f02009c509803b18ba16747058a4d00b616c44d08de115be0c7c03c882d14aa0064526803b00b6009c50989a111e205740248021000a0e845748813073a130c171899316e202d430c863b094e15ac0ef895712b224744ef88d706ae162c288860080931e040008a51003229346398bd70076016c6f085b11b9a0ad4656826906121edc4668d8f004e0c7c6bd89bf14861e6c044839515be382c1be8347105a057410c850b05fa076c03a8073098605f417181b70092044c42b807d02360d34196806c80e739746f085b11b9a2f5c15a8001195a09a452a801918e60c243db88cd137e290c3cd837d18ba16740138219149a0bf44d088f113262dc431d80730f8e0a6403387b3145637ac4118325062d01ce0008a5513ba277c00c88f113ca08cc4168027142629344d081b70c0a1864125856b09d205b448e858b11ae1e1403940799af626fc521879b06fa0d1c03c8de114a2000452a801918e62f5c01d8c5d0b3a16c415a8cad04d20c243db88cd1b1e009c18f8d7b137e290c3cd8089072a2b7c705837d068e284c28588f10466049c0418a4d00b6006458580c300ea116c48684f8810739741a788231bd628ac3d9825f00ce2fb456b84f50f8e08fc067868b071901e61a58813073a0e6472e82e309860d3c5b88823019e37ac5f68a2b026e1eca03aca4d00b60bf400c830b161604e408d82e3036e215a037c01914aa23c4595403b80020864528850b14aa006452682fd134223c4169818902c6016c01d86ad068a0aec5ab82cd06da14f40e181c102b216ca01dc00114aa006452682fd00b60b4c0c4821914a2142c4d088f100de00ec2b7812d0fc22d5c4e586bd0d7e) (ReplayFast.packedGroup 6 0x293a073c2d516c22d8c010880d0532099452a83c10ac6268447c8198819b1ab412c8048818320b452c409b843608340dc8a4e810720b411c405d84662a740a8404f94a614940c1404985aa0ee2006c00d121a03040d08a51009e29643ed80790432142c21c848d0906295c27d8a550a3e2684529882f1056099c234805d05fe03e402d804880bb1ea40278a59001a243452887db14aa268406081a100f2123421c847d087610f410c850b09f60174529882f1056099c18f8b110a3e25e46438c85040215f45b08b63019a1b8c202840b15820fb40e28a63021625f404d80e901ce03dc5278233010617d2066ca5101da15f451e87bd01260afc287889107e20bba041c2e31449017652880ed04321ea45b082d510ba033447e81530e821ff4079815505fe0d24290404f801a20b4529404985220122006c11b12d2294c0d0801914aa1b6c47884b506be003450982fd00b60a440278049037a106c2718573094e179402e404f94a600640068a1302361b6c1af84b50f5229544d088f1043203040d0897916c20bf402d82910092106c452898712fa2944027842f05d6109a027ca550032294c07b804f0e1501760c18ad6809f08cc02e404995d2013c11f8298801b046c52986db096a0684060815d14aa00644788979190e321436a8b63149e0bd409281210a3e2c044fe8a0d0d92110c4628a5112fa22ac04184fd0092106c02b800d04660d9a090ca4f14aa00644788120824b293c5298a55003223c4502812186be12d452981a100b613443b9816d047e2b5c14c83a10dce2a7c0a8411b94a603040d08c85190e1ea436f89790e962d8452c811b024a294c16a81210f7e294c4148a548243048452741258032295404e835f0a62157c50289a106ba277c1ab88a5130e25f43c58a4f02520544171812482531ea44bc8b6302522b5a090c20d022104762e980c909fd046e36d8a528183150452c80c10ffe0ba452940c18a8229644bc8c87190a1b5408d841b024203041718393023a04ac529854114b212140d082f512960b7c279816d07a2114a095ca4f01761f140a885dd0a0e028c065811f09110306090811b0836150452c848508fe124424587a912f22d8c09581210236106c2a08a59090a11fc248853f0a7206844bc80ed190e321436a82010afa2d8416a80cb05fa016c20b8a5309e6298c52880950aa2293c2928183053216f4060412b8032294c52a88a5120a2bdc31c89a1130e1fd44be878b14a2227451e87bd053208cc094c1b301ed049602d8773082208cc07b41218a8229644168a52823712442d6854114b2295447c811b05c6321464386df0e96294c08e835d05aa04a416a8a5314b22d8c19c87bd053204840618a4f024a06ca094ca57140a14c409089df00420d5c228412591b220da090c2990f7a03b45b08b630cb61cd4528821b0ac6249c2748221149d0476529854114b2321464386df12f21d2c5b1801914aa2414502853115ee277c4ee8357114a05443c5897d15ae06cc385411b8a8229644168a528233082443a84aa822b2944197825507d5044e16a861d12f504460d0828f104d00be45f8449005d01961d78a4300ca29e2087c2850c2a293a086c66903b503de52a80190e4e294c30c81710f49032652c80c315f102a652c85c50471029e1af849b0a39004e0d3800f00261504559409d920a006204bc6fd0186032400080950af2025c26184bb14ae24140538af90bb620e441d816f09422d5c263892114a9025e064800105aa016c07680c901861bf42bc8001012a027404b82fd03c5029e00080ed05aa08640554097812e03b40b080a714ae02a412240ed800e0092064c4b50342166a054c59516510276054809c8187282452940bb9412294a02ccd7b0b62016434b40af841a2daa015c3250d820a8c0158288813b02bc1224073995a2a4c18781f280cf080c039405581620062024ca4f0426295452980190e4e077c2d5804880a70064398858680931e5c2f18964804b030c000805304c229440008a4d096a030c0298541034229544d086810ef608641af8a530032134417e859b0faa016c0b6805504a2034c04e80490a961c2401288f1047e019c119834b0dce2a7c0a8407b900202ea029c0c3000215045268053000206340618a5300120bf43f6405394aa2934356805305fa016c00084b514a601ec119835f00320abc44d81a110ce0b6c20d88e080f720bc2804053818600042a080530002293406189b9087a10ec1b540538002030c2a08a51000217fc356876b14a6006452684b500f6293406180010bfe0ecc356876b06be294c00c8225001206841c78a5513420b3c12082d711e224ac0f5814500a6163c3938373039a13f43a983310a32145423e81a880f7293c46986e5023a0bf40d0872d098e016c1288a55134201ec1798aed009223c414d40c394a605cc00c40bd8a7612cc56940bb85721e9c15e8315051102de51685b1145500ae1aa802b05b9026e0c88a58800f001c526409193062142043c0071499020e52c822507d101e652c850b04322a2a03acc5d04da1e6c0388df71bf203d43d988990a0e148a039c1fb03b501be1698197099e160a036ca530d522382033c42d03be25fc57640498b161dc201ac2d3032e0b0a018ce5d004d00ae72587a6804f0c9452a8e4b0a5a026a00dc31b067e019a000c01914aa))) (q (ReplayFast.packedGroup 6 0xcb42ac805705ea111a030c16514a2103405e84f713e6158c1f082f504e100560768a510ac625040a6840d13e6295c0b582e7007a0bd4127820f00ae01440308a5702d606341af849b1016039c06c80150e1d018609581730c92023c03083ac82eb294452b832f0672118a0b9ca51081a09940ed855904e20cb41f0416f821a02ec52a4169821a293c05d8a5482cb006457b8a52821b030452940f394a61ffc07940db93ea018a052c09501b6296200bc35f0219004600880170149058e16a80070bed021e043802482c3230c278407580ea294a08ec0c30239057e0a1851c814f001c053406d8d5e01b2098c0c30261056e061856c81372adc04d408f93e6023a088c20d022104ee061813a8227083408940798a1624f452c401b803601e20abc02504a504de012813682ab10bc00d8326812f025c21a415380361f6a0a7c01b0ea9052e1af800080e703b40394147800e2172096c0ed0296051c29485630259052663980ed10e5051663980ed195a0bea003c0070049050e0038024828300946568bd7056a09a209ec0190a5a295201dc03b14b101160228a5880f7006c03d413b85662962061c0c314b102460488a588273164c52c4135915e2962099c27b14b104c634a8a58825f214452c412d89c22962095c9e114b104a62e18a58824b20b452c412196de296208fc8b114b1046e4b38a58821f006c3a94107803612aa082c86514b1040e00d84fc8203166452c40f988da296207bc3db14b103ce1748a5881a71bfc52c40d18e022962063c70514b103164798a58817b23e452c40b193be296204bc90f14b101ae3818a588037006c528406380020d6c024404d812a142c16a889701962d4a00dc0e900360004285804d012a018c02783e704320b5444b80cb0aca154a031c01b081a0002026c3bf12c613ac0268a4c80bb031c445404d8036000406581b48077032c1a884e30851006e0588a5306be00ec2a08a4d096a03b42d480d101a6152c13d8d8f19da01746568bd7056a09a41308c5d058e084446681a104320c7c6bd89bf01120e5424a8497149e29447258e0b0b6237846608dcd148608b407d801b0fa205e200dcd8f034203b46568bd718ba0b1c3ba82c305ae392c02d801905fa00346768a550a5a16c41af8e5d0d7231cc204859d00361ecc515804d00e2194c1be86290caa20043d38e75057a0c04144841f0fde03d40fc841910cd01366568bd718e6167451781350bfa2fb441e810710cd00ee52680b100ba293c37e81a100322954398804d14a623cc06184b500b60bf416f816d066e10244d08a51012e20b443d89df02d20d7c15d803b0836138c55d88b7017a117c031806b12fa0e6c3c38a65083a142411d40bd82ba018c3c7878714ca10744d6854e816325a4526404d94a625cc058804c809f013c1f3409d81aa0f8202eca5114a629344b48541013a086408883ff14ae281402e84d102da0d7c16782d714aa016c25a81a105ee02f4285841b11aa203c37388670c1a0e8c1d285e108aa0a341fc83c280bb09ec268816d096a06842cd82f704a225a41af8a550a82086403789a10c0e027402d83ff14ae2814416805d01ee20b41ff8a57140a016c4b4835f096a06842cd805d09a205b417b82510a8208640378607013a295408880bd0a160b8c54f85ad0822115404f8093018a0fe444880f10f2603cc48840f78c1a1c9c1fa867481e72684356867512fa10b2074c0070049039e52b81e714cd038e2008a5881b70b9c0a785550a1a2502066ca5310560e1a041c08314b102ee52c88f9019100c60188a56808b06840d18592805700ac1cb8e5e8083010402280ea814b29441a6869c801b0034526408f928e036c139407f8432296410d820d01d2156a027c0db052500360068001009e2964047807f121a294404a850b01ee036c206829280ff0034000807f012a294203fcb61190e321436a8979001a00040278a59011e00842838a5100fe086452a89a1014a2c2406640a596c2321c64286d512f20034000804f14b2023c010850714a2029403fc0ed10ba142c0108a5310121ffc19780330696103414983e1069a135c06a80e1042a01fc2a485730bb20dbc23285e8814b023c52b8339097603b400287a912f2013c52c8219001a000416a88fd021e21740108c87190a08045b08b63019a0c2c0ad815312a2055414f829d0202040c08285130149023e076804f14b2003452a89a100020b543de8299011e02ec07980ed0002023c52c821905aa158c2b280f701da0b54529821901ce1594047824714a210341f388a5077e0ef4076821914a6038c308821500fe15cc59a85e5030503ce07983c110ba2942079c0ed043229544d08a5303022944285856501ce03cc254890d112103de486889081e706ac0c985d081cf03b420d88d909d102ee076821914aa293c2f7880d129e295c1e0856311e20662027c00d000225e40768c87190a1b545b0804f0042141c0068a5511f2294c41689a100020b5407387ff11aa15a40658923015e204452780bb02a1039e0108b61069603ca027c7bd0532013c527820d01cd03ce52a8a53001a000416a82fd019603dc356825901e6033207bc50711f2294c41689a116c22d8c2c98b5710122c7c1cf86e714ae0b8c502815081e70ddc04d404f94a602ec416822105fa032c08f842900b6106c02740e98186) (q (ReplayFast.packedGroup 6 0x29440018a4d00ba00440d2819d091e043a008c05d00b2397452a8a570a5a392c705814901d205140408a4f0982330c6568c7317ae0c243ba8a930646004c1ca8dcd1b1e003c528800314a603f401c802b01f61ae46bd85b11bc22934008803f0c46044462e878513421ab42ce800b0f6600ec515837d1bd601ec4118df71bf203d4023872307ee15dc033867505de0e4428c80408023016472e8a5514ae14b47258e0b029203a40a28081149e13046618cad18e62f5c184877515260c8c00983951b9a363c01c802b01f61ae46bd85b114a2000c6f08a4d00221ecc01d8a2b06fa37ac03d88230ca237dc6fc80f50ca60fdc3de864f060a09442ce870f18b901762a0800280b329440018155149d004e5288003149e084c526801314ae10bc25884ad077e0ef454b80690609004e52a889b001f2944526805b0006003c07483a70432150452681a106be12d42858059077a0bf42e7859b00fa004c1a588e906ea0dc404983e080b3000c2a08a4d029e10ec21e85ce801f016400c80030a822934529835f096a1b9c02e878505a6003c526805a801f2a7c0318541149a0ef402f800f0b9d017e1de890d14aa268400c88f10a82293452984b50342040c1a6851f02a217740308a4f0bca01b417e817904a2017c33a872680c7053c21d843d0b9d018652682f50b7d01765268541034208641614059800629344b4405794921942028c08d020d013609e86b91af6382c52481ff1bd6208c725807a801732b45278cc30982002a025c2fd06fd01166c780388083012c081403f801233b201dc5b100e100e66bd86e8806f0d2c3738a5280673784145813e805737346f0822c8023293c661868480171dd401b400394aa00fc05e800b1342262c35786a90006293452980f700fe015a005c7f500070004065803f0006030452940039342013412c803f017a205c7058a4d008a20245ab8991154e066c00082d514a2103401d8095007a293c0058003008220d401c805100c20cb45298b0701d60e6c20d820b12320b8c0b6816b01f2295c49889b4801701fc526803f008a201400889a104b202f440b8b57154e05140768cad18e63174136800d039e1edc01d800100660b542d88a51081a363c02c8d7b012a3734260805d14a637841358cc30eea2a4c00589bf01c6290c676822d063601d43d9837d14560d1c6f5802b104637dc3c083c90155017603f800105aa2944206805d14a500f6402803d02750186020853480bb00045288a4d01da025401f86dd0ac61cd4041851f0262295c0b580dc809b294c026800105aa293401f809b00ba294c526804d013600fc0008b390091017652782f5002a0b2a026ca4d007e01340928a52809b000416a8741149e02f408e403b807e02f44d085690d52293401f89a1017a013452787ff024200ea026c00105aa15a405780ca807f004402686ad13420004528809500ba0b540b18147078201843b783b30d8a00fc30980eb00c62024324835080c707145294061881a000202ec2bb0099015e3fa80da809b015c52880870a16000404a8219081a2244027804c80af2944526800104320ef41df884b009100f6091810902b500ee06180bd0176156c10d8062802300ec0008011007a00545268048807b086c52a8011041a293c061865b002203045294011800229440b1800114a2050c04a82e70022087401e840d0a16015c027805c80af050c5288001043a00ec1a6802d000100ee0c48a4c806f29e40068a2e803f00543ff88d513d2244452886e30a1602540274015949a001e003805a8017293c57b8a5702d603040008a51012a01e452a865b143a05d409881730ab202b43c880bf0201001e52980c1000e293c4148a54800f083417a80c10016000400386ad01e6295405e813913422ce40458809100e20145ab8a57050e2524071816b01fe158c4f982d5122602ac2f6803900121262005c01518ba09b40038cad04d2002c70580f31b1e12d46e6805701e6007c52980c1006e086c03580c7078a04142b9805b10fe0bf401d405797ae00645298a5502ca03f409482c70b620d7c1508381012e24940608b3906ba086c0828d7b0f6e1b9c63989b1135a05745278cc30d92106c46c869107420e9c02d859d05920bd43ba89c517da1a5c297807308f20aa418389bf00ca28b405b8a4906b20f343148077068e00c4527816b08b609da01dca4f0836236444480a10182294404a84b506be27141b286e715d20e9c1a581310a6604b452a81d70e6a0cb405c8b5c806f294c060801f000e294404a84b505aa01e457b8a57006e03f45294037881a295459c865b149e147c17a816b041a05d405581310072151423f8112803f29440038a530182007c097809111b2046c402826b020a293c16a850d041a08c200fca53006e0304010801f0192260c01d4037906e293a00aca4d01da043400a821b00d6031c1e28573149e229c3718057149a043400a806b018e15cc45386e3020a106c1e28a4f0436294401b8a5280af0064529800102960584150853100b612d424d89c914a228f42b1828104c500de0768a5505ce155c01e812f00b60c144448161013e02841a5803703b6192441883ad0152295a00ac01515ee294a00aca4d01da05bc0b4816505ce043452b84bb02d6295405e8a1d09ee29442b189f3081a029400a89cf11ea05d413281db00c2) (ReplayFast.packedGroup 6 0x5268001005e000c00281a1009201fc52a4005802e294a000ca4d002a003467680051cba294c00b8e0b000e2fb40128cad00322954009814100022f5c17e800f18ba0b1c00487b7011223341c480271b9a00442d8801d063e363c6bd80450f6600ac51583cd06fa0d1c01086511492002c0148291114a006c63988d712ba085c3bb400b94a60c7c00e80191b9a382c2d8801519da003c62e80091b1e35ec3d98a2b004a32b40a08bd7058e02243db88cd0712011401583cd06fa0d1c0028e5d004200345278cc3098231cc005401b80b6000425a8a53002e052c002801914aa004c01884530f2e203c4be88a4801f0054000802514aa294c00b807f006a14e429f82d30032004c013856314a2052c24d84b502b21b9c44e88a50b7a057c0148a4e800b00b4007800514aa294c12b8a58801f293c1ff80008013001c004831b13f2055a005cbd70b3a002418d8025195a28bc2fe80b708c21942003c007003a294a003ca53004a32b40a08385001e02040048a4f09822a4c1918bd718e60c2400d8c5d0b3a002c1c48dcd1b1e1a3c0158a4d000212d42d88e4b1c16007c00b88d901f635ec45287b314560f341be830500b637846f5801b000e003c527801914aa004c0008a53092626844be898701ca07840b885a70045006e0008a5514a60064528800f149e007c00b88d9113a009c2b180a6800f293400385b10066397452980191b9a31cc5268025195a05041c2800f0102002452784c115260c8c0008bd719da003410682f500de0c6c62e83890b3a193c1588a43005600dc6c78a2d016e0f34725831d0036294c6e68025001e293c260800919da0c6c0068cad17ae31cc0008a4d05ea08340378c5d0b3a193c01b8d8f016e382c18f80568037008403b801b149100de00e8a528067003c5278001149a05ac2684031800a0d8a00ac005002900be0028014800f0014003402d800a0592014c0050079009e0028082804700140184021800a009a00fc0050269007600281328037001408f4017800a0302009c0050189004600280b0801f001452a8a5311b2030400c83630cb6046c06880d311c10026007800917da00946568011000a00645298a550106158c52880c111b2227409a8001014e3302008c77517ae31cc184400f804a32b45eb8c5d058e00343868c730b3900260028025195a006452a80c50002294c5eb8a4d18e600a41848bff024e1dd46618cc116720c14006820d03421c342cb8a8501de03c462e85bb1572168c0b3814b0a09001652880030026001421d8152800b001452880930026142c44883fd00122954007801100361cc4529801d14aa003c008801b0e62294c45f8209043e005a00ec36f095217943e681d90412087c00bca510a16000c2a08085020d004e004800f14a2243445588a50ede000c1df8a4d077a2a5c002823314aa004400d873114a6284c35689a1100e20142b982fd00260be42f2846f04a2060c305867502ee077a002ca55001e006c44d8009149a016c0078003096a2954008801b0e62294c50980050342166c26882fd0026076c0b68251074e1dbc00b835f040a2a7c22f89750d5a25f445280d7117d00265298005001e000c526841b11b212d400481a10b360bf431881db00860942004ca4d14a6016c46c841b001e002417e88568037000c00c89691499004e529800f0006293410c85410012012a002ca53149a000c4b48a51003600bc4868a4d001e000c25a8013007e008c00e86e3000a0084008850b14aa0064461832f06960d7c50986490dce007c17180d5067200b43b785dd02a20f84051809905fa045c50b865d016a077a017c01d0dc62944001832f06be20fc06a801e80370074371800f0006150410c801114a2142c52a801b11aa24343ff88a48037006c52b87cf022a0cbc59285f911460464398802e803b007452988d513d1007600e8003149a25a200ec01d1012004c34c8a4d000612d40108023006e007c06a8033121a22aa019ca510a16003c0018a4d02a610ec21e889101320234583858f0ede185a00fc023149a000c25a802106960e7a00ec1c514a5004e5298a4d003a007c02d8012803f007400f800e803b0074016c0110032284c2f388d9006603340164033801e295400c80110e62284c2f388d90042008c528850b0006293425a834b06be016c54f839b09ea177406780d503b2243410c854104120144448402d8022003c00c805514aa1cc4497805314a90076011801d0f02295401083b5000a00446e680031c9605146398a4d01d232b47058bed035a1edc04488cd005a2f5c00c8a13007231745428137071200cc0168a55001e006444d40339b1e2de425a805b06960d7c115868f1cba2a7c0198de101f61e6c1be80fd016a35ec00682d90f6615ec0264039805a0064001849b0072235400180fd13d22e1c371835f01bd00e6001849b0022284c010802314a229345bc84b500b60d2c1af803708222a7c07e866b0dc60fb445e81c50216048c4be85f4805b00e40018a4d096a00ec0d2802c8077294404a80110a16003c5268a5500762434206832f07c20fdc06a80e1164a1f3c52b80b308cd00ee52880950a1610340274039949a016c009ca51012a0084011850b00062934206832f06be027420840118022000c5278a4d0a82044a008ca4f0426))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800081000000000600024000000000000100440a0000820000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800081000000000600024000000000000100440a0000820000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800081000000000600024000000000000100440a0000820000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 59, 77, 79, 86, 90, 100, 154, 157, 173, 174, 212, 219, 235, 250] 0x4000800081000000000600024000000000000100440a0000820000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
    exact (j14.mp hpred)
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

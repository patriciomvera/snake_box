import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3ac658ab)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021e434859) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10ea1b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x122894))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d2394718a5)) (.fork (leaf 0x10d18f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca33462845)) (.fork (leaf 0x1d61b43582b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1822844e899) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba3546685d)) (.fork (leaf 0x11e23445883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2102202402803004)) (.fork (leaf 0x1762d459833) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762bc5588b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x134838))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2ec5989b) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a631c61883)) (.fork (leaf 0x1d21a433865) (leaf 0xb8569236))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d632c5586b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3d86f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x5)) (.fork (leaf 0x1622b454831) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61dc3a873) (leaf 0x124898))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722a452889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1a625449883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd219c32863)) (.fork (leaf 0x1722dc5a839) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b234464889)) (.fork (leaf 0xfa1b43282d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xda1341680d)) (.fork (leaf 0x16a2cc52895) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e2744d893) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1ea3cc5a8b3)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023045e8b9)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec3585b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x2023fc7e881)) (.fork (leaf 0x1822c4578a9) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x19a3144684d)) (.fork (leaf 0x1021c43786d) (leaf 0x123896))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16224446889) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xee19c2b847)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1111c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23bc758af)) (.fork (leaf 0x16629451883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13a2444688b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x14620c11803)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1d439855) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622b45288d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722644b889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1de39c578a7)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d21c434865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1822844f899) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b23544c859)) (.fork (leaf 0x18624c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x5b036)) (.fork (leaf 0x1121b1) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e234466851)) (.fork (leaf 0xee1cc31833) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762b4558a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de39c71867)) (.fork (leaf 0x16a2744c895) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f22e45a839) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a2334658c5)) (.fork (leaf 0xe21bc3582f) (leaf 0x121812))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4768e9)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d639c718c3)) (.fork (leaf 0x11218d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xda19416825)) (.fork (leaf 0x1ea2f45a895) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235c4b857)) (.fork (leaf 0xee1cc2b837) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1da3ac668cb)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 23 1 2 (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ce19c23827) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1ec3985b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1822c4578ad) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3446688d)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da39462865)) (.fork (leaf 0x14224447889) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xda19426845)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61ec35863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da394668ad)) (.fork (leaf 0x1c22844e891) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15623c45883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc59893) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba35469855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f62ec5989b) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21e434867) (leaf 0xba56d236))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x14227c4e891) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x12622c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x4e01c)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233464851)) (.fork (leaf 0x1e61d439833) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d22e454889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16a2644a893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe619431823) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd214424809) (leaf 0x114a27)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d6394718a3)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xee15c1b817)) (.fork (leaf 0x1722d452895) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc39837) (leaf 0x128820))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1762744d893) (leaf 0x115623444))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ba354668c5)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21a433865) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d638c6586b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x102a03) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2023f460881)) (.fork (leaf 0x1e22c457891) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021c436851) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622a453889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a22c448889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d232463889)) (.fork (leaf 0xe21b43284d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1c62cc51883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x202384688a1)) (.fork (leaf 0x19a2b44688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x15222414809)) (.fork (leaf 0x1722d4598a5) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1d432855) (leaf 0x12781e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15a2944682d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d239c728a9)) (.fork (leaf 0x1722844c889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1822f45d8b5) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c22844f891) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c23746a89d)) (.fork (leaf 0x19224444809) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x6a054)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61ec39833) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1762b45582b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x16a2744a815) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x19a32c6288d)) (.fork (leaf 0xde1ac3382f) (leaf 0xce595242))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f63d479873)) (.fork (leaf 0x1131a5) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e639c718a3)) (.fork (leaf 0x15e27c4888f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xee19c1b827)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1422744681d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1d239c728e3)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021e42c839) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a23346288d)) (.fork (leaf 0xde19c2782f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ca38c52865)) (.fork (leaf 0x11218f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x20230440841)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11e88c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422744c821) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19623445883) (leaf 0x12e82c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62d459893) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1111d3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12689c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762bc5582b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c632c61883)) (.fork (leaf 0x1d21c434867) (leaf 0xb956b236))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646a899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x7)) (.fork (leaf 0x1e22c456891) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61d439833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722c454889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a626c49883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd619431823) (leaf 0xee1cc33863)) (.fork (leaf 0x1822e45a899) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d236464889)) (.fork (leaf 0x1da1b43284d) (leaf 0x120890))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1121ef)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2744680d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xba1540e815)) (.fork (leaf 0x17a2e45a895) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc2b837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x112a23)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d239c64869)) (.fork (leaf 0x17627c4e89b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1ee3cc5b8b3)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023045c8b1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646b899)) (.fork (leaf 0x1f61ec3985b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x2023fc70881)) (.fork (leaf 0x1622bc54831) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da3746684d)) (.fork (leaf 0x1021c437831) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1111a7) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16228448889) (leaf 0x132834))) (.fork (.fork (leaf 0x10218428821) (leaf 0xba16c2684b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a232463889)) (.fork (leaf 0xda1ac3282d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16629c51883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846e8d1)) (.fork (leaf 0x15a2744688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12222408809)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235462895)) (.fork (leaf 0x1ea1d439865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2b45288d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722644a889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x17a2ec568ab)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a432849) (leaf 0x11d80a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4c821) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1101d9)) (.fork (leaf 0x13224444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x6604c)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61cc31833) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1da3345688d)) (.fork (leaf 0x1111b9) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a23346588d)) (.fork (leaf 0xe21bc2782f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10f1a5) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d639c71863)) (.fork (leaf 0x13e2444788b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239464869)) (.fork (leaf 0x13a26c4681d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 27 1 2 (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023045f8b1)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14227c4d88f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x2023fc778bf)) (.fork (leaf 0x1e22c4578ad) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba3346284d)) (.fork (leaf 0x1de1bc2782f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e638c69873)) (.fork (leaf 0x16e2bc53827) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ca31452865)) (.fork (leaf 0x1a224447889) (leaf 0x106605262))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xbe15c27847)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d61ec3582b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844e821) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x10f1dd)) (.fork (leaf 0x19626c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea35469855)) (.fork (leaf 0xf21d439855) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16e27c4b817) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21a433829) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1c22844f89d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23646a899)) (.fork (leaf 0x18622c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x5702e)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c234466851)) (.fork (leaf 0xf61dc39833) (leaf 0x12581a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c638a7)) (.fork (leaf 0x1aa2744a893) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x2023f44087d)) (.fork (leaf 0x1f22e45a899) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x10216d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4778d1)) (.fork (leaf 0x16a2b452825) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e6394718a3)) (.fork (leaf 0x10e18d) (leaf 0x130830))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2d452895) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be3646b857)) (.fork (leaf 0xee1cc33837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e2ac4782f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23a472869)) (.fork (leaf 0x1762744d81b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ea3946a8c5)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a631461883)) (.fork (leaf 0xd219c32849) (leaf 0x11b806))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63ac6586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f23646b899)) (.fork (leaf 0x1021f43a86d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x2023c460881)) (.fork (leaf 0x1e22c457831) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22a453889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x13625449883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1b235c2c857)) (.fork (leaf 0x1722dc5a899) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1b232462889)) (.fork (leaf 0xe21b42682d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de3ac5786f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d639c728e3)) (.fork (leaf 0x19a2744888d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21dc39867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b22e44c889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1722dc5a8b3)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1822844f821) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19226444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x73066)) (.fork (leaf 0x1762d459893) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e635469893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762bc558a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13e2644b893) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x15e27c4780f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1622b41882d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee35c69857)) (.fork (leaf 0x106a0b) (leaf 0x129822))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1de3ac738e3)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce19c31847) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021e434839) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x110a1f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da344668c5)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1da39471865)) (.fork (leaf 0x11018f) (leaf 0x131832))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca35462845)) (.fork (leaf 0x1d61bc35863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1c22844e899) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13623445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62d4598a3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3a43c86d0d61a834c49052)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12681c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1348b8))) (.fork (.fork (leaf 0xea19431825) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 105 [106, 107, 109, 121, 73, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a632c61883)) (.fork (leaf 0xe21a433829) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021fc3d83f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x85)) (.fork (leaf 0x1822c456891) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61d439863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a452889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1a625c49883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd619431843) (leaf 0xea1cc32863)) (.fork (leaf 0x1822e45a8a9) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d234464889)) (.fork (leaf 0xda1942682d) (leaf 0x120810))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10d1ef)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ce394718a3)) (.fork (leaf 0x15a2744680d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc33857) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23a473869)) (.fork (leaf 0x13e2744d88b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023045e8b1)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf61cc3585b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x2023fc78881)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1da3746688d)) (.fork (leaf 0x1021c437851) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a224446889) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xa213c2684b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x19231c62889)) (.fork (leaf 0xda1ac3284d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e23bc738af)) (.fork (leaf 0x1c629451883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023846f8a1)) (.fork (leaf 0x19a2444688b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec59893) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3646a855)) (.fork (leaf 0xea1cc32855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2c45688d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422644a889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21e434865) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1c22844f899) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b03806c8d61a83204c058)) (.fork (leaf 0x18628c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x5d03a)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233448851)) (.fork (leaf 0x1e61dc39833) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee39c71867)) (.fork (leaf 0x1aa2744c895) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da344668cb)) (.fork (leaf 0xe21bc3384f) (leaf 0x121892))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4748b1)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d639c718a3)) (.fork (leaf 0x11718d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x15a29416825)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1dc33837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x15e29c4782f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23a472869)) (.fork (leaf 0x1422744d895) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1b235c6a8d3)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x118a2f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63bc758cb)) (.fork (leaf 0x14227c4d897) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622bc56891) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da374668c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1da39452865)) (.fork (leaf 0x16224447889) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844e821) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x19623c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1aa34c62855)) (.fork (leaf 0xf21d439865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1da394568a5)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(conC h 11 (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a433849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1822844f89d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235464859)) (.fork (leaf 0x14622c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x5602c)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c234466891)) (.fork (leaf 0xf61dc39863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762bc568ab) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3a473867)) (.fork (leaf 0x16a2744a893) (leaf 0x133836))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x2023e440879)) (.fork (leaf 0x1722d454839) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d63346588b)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e6394718c3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1cc33857) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1622bc4782f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1762744d88b) (leaf 0x13683c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1da394668c5)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19631461883)) (.fork (leaf 0xf21a433865) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1d638c5586b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235c64859)) (.fork (leaf 0x1021f43d86d) (leaf 0x12b826))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x2023e470881)) (.fork (leaf 0x1622bc48831) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021c434851) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722a453889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x340580a012223846010) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1b23542c855)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43282d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2744888d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x19222424809)) (.fork (leaf 0x1722d459895) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ea1d432855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1da2b44682d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22844c889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1f63ac5d8ab)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61b435863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c48821) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1c23746689d)) (.fork (leaf 0x15226444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x72064)) (.fork (leaf 0x1762d4598a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d62b45588b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x19a32c6284d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xced96242))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15e27c4788b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ba2744681d) (leaf 0x13783e))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1da3ac728e3)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3ac718ab)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1ec3986b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc568a9) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da374688cd)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1ea3b472865)) (.fork (leaf 0x12223c46889) (leaf 0x105603262))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xba15426845)) (.fork (leaf 0x17e2dc53837) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844e891) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3746689d)) (.fork (leaf 0x13623c45883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc598a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba35469895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c634c61883)) (.fork (leaf 0xf21a433829) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14227c4e899) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23646a859)) (.fork (leaf 0x2022043c841) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x87)) (.fork (leaf 0x1622b448831) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3a473867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf61cc35863)) (.fork (leaf 0x1822e45a839) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b42682d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1131ef)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2b44680d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1dc39857) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1141f7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d81b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1f63cc5d8b3)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d638c658ab)) (.fork (leaf 0x17e27c4b88f) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1c23646b859)) (.fork (leaf 0x1f61ec3585b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x2023fc60881)) (.fork (leaf 0x1822c457891) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1da3344684d)) (.fork (leaf 0x1021c436869) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15229c52889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a228448889) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b232463889)) (.fork (leaf 0xda1ac2682d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de3ac738af)) (.fork (leaf 0x1c629c51883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023846c8a1)) (.fork (leaf 0x19a2744688b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1322240c809)) (.fork (leaf 0x1141b3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xf21d432855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1da2f4568a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x13583a))) (.fork (.fork (leaf 0xd219422825) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21a432829) (leaf 0x11d88a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1822844f891) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15224444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x6704e)) (.fork (leaf 0x16e2d459893) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61ec39863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ce38c53867)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba334658c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1111a5) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e639c718c3)) (.fork (leaf 0x15e2444788b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xde19c17827)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be35c69857)) (.fork (leaf 0xee19c2b837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1de2fc5788f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239454869)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023045f8a1)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11a804))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x17e2844f897) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3985b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622bc56831) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1da3346288d)) (.fork (leaf 0x108a0f) (leaf 0x123816))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1e634c59873)) (.fork (leaf 0x1ce2bc53827) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14224446889) (leaf 0x106e06262))) (.fork (.fork (leaf 0x10aa13) (leaf 0xde19c27847)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1d61ac2582b) (leaf 0xc4581300))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15629451883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc59893) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1d439865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422644b889) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21a432829) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14227c4e821) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646a859)) (.fork (leaf 0x14624c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x5a034)) (.fork (leaf 0x10e1b1) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e234466891)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12589a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c53867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722d44c839) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1181cb)) (.fork (leaf 0x10616d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ca2d452825) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x10f18d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1422741081d)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17627c4d893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1ee39c6b8c7)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19631c61883)) (.fork (leaf 0xd219c32829) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1f23646b859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x20238460881)) (.fork (leaf 0x1e22c4568a9) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61dc3a873) (leaf 0x124818))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1622a452889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c718a7)) (.fork (leaf 0x16625449883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xce19431823) (leaf 0x20238440861)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1d232462889)) (.fork (leaf 0xfa1b43284d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de39c5786f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2d4598a5) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21dc39857) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e23a473869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x17a2ec5a8b3)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1aa33462845)) (.fork (leaf 0x1d61b43584b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c22844f821) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ba3546689d)) (.fork (leaf 0x1922a444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x79072)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de39c63867)) (.fork (leaf 0x16e27c4c897) (leaf 0x10e615428))) (.fork (.fork (leaf 0x101163) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2ec598ab) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1ac2782f) (leaf 0x122814))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63dc79873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e63ac71863)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021e43a859) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1ee3cc738e3)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaae1558fac85bb0aac7d542c993aa274c5a542bd871a2cda15dc9cb167903ee59587e50d6e03ea15ac841167503ee59586e101f61b7a159c66702850ac639d865a855b2cb423f826485573e9c0a98fa88237046c59442a78d5e2ccc3f287ff0bca2bfc3e742a38d6e28aa0cfc19f165903be07780fd0285046e2ff8bc30bf903c6078811b02850a5659b8293171e0b12149c2c9166d0a2659587e50d6e0a22148c4c1167d0a26595856114821b7a045c08b0b762ce2135cb2d026611e40c842698266102a133c329064a0502132c1991659098e3018b2884c30eac12fc4ed0979096e485825a84bb0db41a9425b921e050a12cc6071651091e1d58b3d07762cec55b824684af2cc4278809303e5093627884bc848f20ec4eb8992848b22d445c813e84870db4594410f9672238408788e481cb2ca41ba808701c9090613d81d6847f0b3c16a814084773f247ec41b38366388a11cc1b31c4108de0d98e1e846706cc70e42318366386a0b3c1671a6908be0b38d328457059c698422982ce34ba113c1671a5904e609c8d26844704e469242218272348a10fc1391a41086e09c8d1e82d705ac684421982d6341a106c16b1a09080e0b58d0283e305ac68041ef801633e20f6c1a1195107ae0d08ca683d3068465241e78342328a0f2c183190d06360c68c7683c7063463a418f831e31a20d6c18f18cd05f662c81ad02fa312a0f0c1ad188d077e593857e83bb2c8c2b541db964615a208ecb21023907664218b3a83af0d941a941d58d021c0a0e9c2550581074631b86391695073659d883913ae26520e3c05f0279070671a8e37036b095c59b41b39c2e000470c4191832a2cb20c4cb2b0dca2ec4371418798fe32040c0c5b9165d025604a8b3082d733f40a48cfe8273346c68e8135826a1a3c5988139167904d65968135166105a66858b731a19059e694814d1a5505962f68b32817f33ac6748cc316de3312005c00b19b2339a005c1b3017e06846558193193a0644646818d18fa05a40b3816b0302061c0b2800b1fae3f54606400b8016306a0b2c1651851061e0c38c3283030604620416b82d631420b3c16718c105a60c48c6e817f06840c98183031a063c65f8cc1195e32a464c8c9b1922322463b8c69036a05f40b48c491896311461c80bf186d06d662c861318a906ce0d081930306335466b8cc3198a06bc65d8ca91936321c63f8b67190106be6628cc3195a2db465741ad835a30d40a28c36835b05a461c41a1993e052c6504193830606446454183832606840c1817d02d2316c62e8c551892312c6228c39017630da0d0c18f18d5064e0c68c78832306440c7818918d906460c68c7a831f318c0018c64831b31c40a38c728313059c0c18c5e82cf05ac0b38c4e82d706040b58c3e8303061c0c08c30830f061c0c48fd51fa6302a0c4c00b1831061e0b28c268307059c0be8c4c82cf05ac0b38c3c82d706040b58c2e830306040c18fd31fa230220c1c00b182d06060b28c2482fb059c0b48c3a82cf05ac0b38c2c82d705ac0be8fd11f9e301a0bec00b182905ae0b28c2282d3059c615816902d63f347e58c0282d7002c608416982ca307a0b3c16702d23f3c7e68c0482d3002c6094167984205965928c1c80172c84607400980122ebc005415d80122eb4005415380122eac005415180122ea4005414f80122e7c005400780122e140054005800a2d6c003414d800a2d64003414b800a2d5c0034003800a2d54003400180022d4c001414980022d44001414780022d3c001414580022d340014143964e2c8c5a34141964a2c845a2413f96462c9c5a1413d96422c945a0413b961a002a09bcb0b001504ae582800a824729cc005412194de002a08dc865000d04664318006822f2184003411590be001a087c85d000d043642d80068217208400141099036000a083c80f00150416406800a82071aa400341018d4e001a07fc6a3000d03f6350800681f71a7c00340f78d36001a07ac5dd000d03c62ed800681df176400340ed8bae001a075c5d5000d03a62e9800681cf173c00340dd8b2e001a06dc593000d03662c8800681af163c00340d58b1a001a068c58b000d033e2c48006819b161c00340cb8a96000a062c549000503062a28002817f150c00140bb8a82000a056c0070a7e0012055c0070a7a0012054c0070a760012053c0070a720012052c0070a6e0012051c0070a6a0012050c0030a66000204fc0030a62000204ec0030a5e000204dc0030a5a000204cc0030a56000204bc0030a520002047c501001102061c9800880ff09ac002407d84ce001203dc265000901e6131800480ef0984002407384be0012038c25d000901be12d800480db0964002406b84460002034c1510009019e0a7800480cb0534002406382920012030c1410009017e086800080bb040c0004055815a0012029c0a90009011605380048087029400240418142001201ec09f000900ee04e80048073026c002403781020002019c07d000100c603b8000805f01cc002402d80ce0012015c065000900a60198000804f00c40004025805e0002011c02d000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x79c0cc818703c606b40f083e6899319bc59744c78ac6013459444c59dfe0dbc77e44bd967e13ac25e43f59db63b741dd83f4883b0da420e43719456121c59b4083828e024c041436393a627541b883628983051c043808284c3098459f440f8e2a06f46758ce90c6a18bc20780f3165112fe59486011776096225dc5b502961eb449685de8973130459f40af829602ba25bc4bd167d12ce2638b3e8817102c59e44b18ef22cba003c007103112be3738b2a86030c0459c44ad800220a20a8c15114e912ae4c98b3a8953272459e415382a62bb2253c00510cd12964e68b3c82bb057428f44a18bfe2ca224fc5fd165112763008b2889371f4459944998f9a2cca24bc14b0bbd12564718b38844b0004112414f829e256a249c8a3166912464508b3482230524088430386062ce2182c30516710c261848b38872f053c1cb4307860e2ce2247c1470105038e0718b2885330a6459a4035828a00d20cdc19b16590a5e14b8b3484db0014136440d881a2cf2209c413167910462088b3c8913054424e4197832e2cb20bdc17b165505d60ba8b2a80eb000c03a417182e22caa0bbc177165505e60bc8b2a8907052432d41f783ee2cc20fcc1f9166107d60fa8b30843b001c10e41fb83f62cc2161c2c3166d0a861508b34853f0a7c59a429b85362cd2240c995167511ee4cb8b3a88db1b7459544658dca2caa231c6df165511864cc8b3a88bf226c59a445b82ba2c1a22cc89f16690b2e1658b3685830b0459b400980122c3a22ac7d31665114e3ba8b2e889f263c59d444d897e2cfa224c1470b4d111e3ea8b32888b1f3c599420d8f962cca0f4c0090a49013e59d8a49073e0e22026c04f009a2cd42b38b2a831f08340f48cf319ea02fc0c781e919e633a43178cea831f2ca466c8cdd1992063c65680b5195d07a666c81e888872ccc3e68bd70fa105ce0b98b2a88832cf427b8b3d0266064a21fcb290fbe16dc131443d965a057c096819088772cb409381a3033d10de6b6870f1add10d6492892d169510ce52b843194562fc451143e787ce315a0f4c1e919c10f6e1ed8f9c885f0f6c7cd4187830e320a0ccc1991925109e0d5871d165910965278a2a88432ce441e894111c1107e44e8b3488373ddc7bc841b090e2cf220ecb3906da0dcc59a883d11d1106e7bb8a591ef1106674582d71d19105676d89111db901de59a829900ee0a6a207c71b038a050c1ffc00502810fee6fe81ef1bf50fe66e88db51b590fd64938b4a87e70d445b5835a853b0a7459a43f18ffe1f2a1f7c13308250fb659a82a116be0a721f5cb3109ee02440f9419d833a2cb21f4c90d12122d2a12fc25f167d0e961af837f06b50d0e23f815908a10b9635986bb027d0b1e580856c83df201459941eb966a035c06e889883cb0d0c4888b38835f0b1c59b41a18d961b3409f4193890a0e920c1c1450a9d05ae36386bf027d05a6597877d179a1de20b3c6630ee904e674582e51d19002e0b483e902ce04e40c68d1902d607ac0f2800b0306064c0d08cf919f606bc0f78caf195a33ac6748c7f190202dc2f98b2883df321c64d81ef195e33ac3058c9083df32a464b8ca7197a334466c8ce283cb079465b81ef017e33320f5c1ef017e07ac6688ce5001633ea1f4c3d71a8505a66ab8d5507d235140b48d4687d3063468a8223045e08661eb8d40831b08641f481e919ca06340f58cd287d333dc0f48cd919c107a60c68ccf199a06bc0c7c17d196506360be81e5197105f60f483e907d606340c783e702f90fae0c38c8487d3066464a43e7966e0f9c62a857d18a50f9e5968c5500b6314a1f2ce09000e382a1f1ce43000a39121f0cb371ca20a1c72943df9e120af478543dd87ba2cec7b78a4b1ed90f7659a83dd16763db45268f6e87bb2cac7b684691edd0f6e7cc83a91f2d0f667dc815d1f7507b67e080091f8507ae0f28cbd03da06640c98c9883cb07ac1ec818703c90f660cc8c96830f31fc5978c81030e022c59443d79a6e2ccc3678d3883e707cc59843d58cd61dd20cccc8f012a32420cac5550bfd0186596819500c206621e9c93d126e2d2a1e8c77b165d0c46594836f06ca0c4413143cf947628a21e6c5e10bc604fa1e5ca3914510f267a884251ea50f1e59d899517da265a1e2c8df16710f0e3b98b2e87832cc40fd81f30122050410281ff16910efe0488140877b37046e187b1165d0eee76d8edd05ea24bc59c41fd83fa2cc21d7ca2517b228b21d4c39f16750e9e2618b3e874b095420543a392ce25a409f43a18dc22caa1cfcab9165d0e7630f80e7073718a40a143998c0a2ca21cac3b9076e04f21c9c8a91166050a1c8cb3911ca2fb447340e78c3e039c30d438f847e0a6a1c6c8e116710e264c88b3a86e3191c3248b4a86c727644ea89d313ae050c32083618c862d2a1aacf5113b63d4a1a5c92b1262050a1a4ca3910d228921a3c64b0c9a2d2a170c7250e462d2a037cb2d166e0b8423f82ad05820654037806102810cae7cf84fb1f410c963f287cc862b2dd40cd431392e625c409f43118b662ce2187c86911350b161628b36861b35cc6c4430b96661aac3ea42ff91d22ce217ecb2d033e2ddc13242fb890a0b1a17bcf8102a23e0a17acedb06563b72178cf511ea627944f3814285df3ab476142eb9e2a053c78b42dd9f460b72174c3ab09790b8659b847f0589)) (q (ReplayFast.packedGroup 6 0x165430dcbb909391856315862d169516562ca8b2885ff2eec17f461387062cda307cb3b165e029405486690a9e040c1e8411b96521fac2b0811a883f292c59d410d883e043422f40fd88a603f4258460d84a208921bbc60d12920ddc59a460d928a2ce2305c6330c622d2a303c2830c0b0e0c1f945b99d523b0476985b8811b0b6c0a04085811a0212301c707028518067a28f548bff35b40db8d6e833310dc6ad823082fb3aec7678ee2817f05f405f81988bfb022429b45fb847601340c345f39d2a17b67348e7e8bcf35b43908d6e8bc33d444fb8f528bbf35b40d58d6e8bbb3b6c19d8edc8bb72cac332872108c917667998f448baf35b438d8d6e8bab06d418f434b9db60d2c76e45d3948228922e8c8310959173e142827f0279173671282b51c4d0dee77e837b1dfd172e6e087ab1b8516e628e852f0a3e3bd4290822b0b71172633489d9089d03ce6758ce901e603e40a040ff81fe0f42247ced31dcd0216042848e8b8b38940ec8e26806b016401a45c386d20d4a2dfc663027d16f623180d908c916ee51a8a3f169516e62928f290b4e16b679b85a99e923d620f2c1e50281169e26c83df0556136c10c82dd045d16961ab8b9706a5168e6cf8db4889316ac22445a1871203fc23045538aa6060a2cfc625177e187a2cec25f1679166e59a8a390b3320f42cbc45f01b6124a2cac55d0c520e622c9cb3b1472257421045918c4e1704310458f967220f455b838c8b1b2cd42b08a4908bd1626594893f0ac216222c5c62901dd162659485b70fd61282075c45301d60f422c3cb290c4e16c41314421967615242a7431196722adc210424384860db431383108b0b1f741854583896e13c4598423d816202cc09e41d983b208f459c41f783ee2dd40fc457f816202cc0b945778396072429845738a8206722b8ca33145915b659580770a6e05d22b5c557030515a635a86b1027d159e59f83b5876a25d459e4563829a099a2afcb290b66189c131454f9676118423d88390a9b19a40a1411588f604541c4454b92c2258c09f454993ae27640a1454783022ca22a2c1ef0935150e59881fb16d207f218acb2d062a09922a0c215042e2d2201fc22d044900d601f80b302ae00d229fcb3f09e212dc29ec1cb039204f229dc7f70fb2126a29cc1a3034e099a0b9c3b3076204f20b8c17116f605ca29bc1a3034e050229ac39f167514ce2f7844886f70dec4a08b388a630a2c146813c8a5f3b9c77482f51d9e3ac475d452d96661aac3ee845489fb22a416b8b3489df3adc76844d79d6e3b2a26ace911d49134e0e08e7a899f399473d43e59cca3a021f0c3e507c1132e6e38dda87f7366c6d843e79b3636da113c2271b1107c60f88d6487c7352c6b243dd83e2357a118cd4b1abd080e0f083fb1d2507860e083e31cf907060e081e1040608c471641c18382399a0f0c3dd03c2135c6f943dd87ae13546ee43d787ae134c6e443d787ae133c6d943d787ae132c6ce43d7844e0f9c6c5422784360f5c6ba421b83e2089c6b041f1843607c46a642b18d7a258c0a486870cc60ac21edcb030b050f66580872e823f13f408f417d82fa13ba0ccc17d19ba06641ee8cf0843705f410d83d919bd0bde17b83da89bb0bdc26e44d989b21372295cf4f1ebd14a67a68f5e8a4f3d3c7ae45259e9a3d72291cf2b1e7914867958f3a8a3f3be4119451d9db23bb228dced71dd9146676c8eea8a2f3b5c775450b9d5a3b12282ce871d39140e7448e9e8a0308a473841b39bce06ca27fcde9036513e66df8dd48017002c6c044f3801635fa277ccdd043505f6277817d196913be6588cca83db3ec40f6422f9f5e07b2111cfb11f6908667d78fb4831b06346b441ad831a359a005c18d001635aa0c7c1ad1a9d06362778219045e088c0c7818d1a2d13be0d68d5289c706b46a841ed9f6607b2155cfa505550f6e7ca83da89bb3e4c1ed442f9f2210ba26dcf8f085d0bde7b582f689b33da417b42399ece08e21efcf65047108de7b1823684673c1c119422b9e0a08aa175cf0305d60f7c78742eb85d63c6a1fdce7907c7070473142299c6608a2110ce310441087e717821e87c338ac10141c184620f841f18e29038238e21f1c3e31c8d0f861f08e54836737e40d941e79bee079a0f1cdf503c50f966f881e08463135c11883e51bde0fec6ff43e587ca383226bcdd909ab3714269cdaf099f3664265cd8707cf35c41ebcd5d044f07c46a4421b99de06620f8c3dd07ae089c10d8d0f19da07c21ebc3d71a750f7666d83d99962331a0c3cc45030d08ee621818683db08ec0f683d91f7d07b60f68fc6847708ec1ee83d91f790f760f68fc485ef0bdc7bf83dd1ee90bde17b8f88847308e47be83dd1ee508e617b8f86846f08dc7bd83dd1ee108de17b8f84846708cc1ef8f1284670bac78f422b84560f7c788422b85d63c72114c22904560704720422b87c6393a114c3e11cb908861108229038238fa114c3e31c9908861f08e5a843f087c11081c11c7908861f18e4a843f0f8472c42038406087c0e08e3a843f0f8c724420387c2395a0d9c1b304060fec703420387ca38520f3c23903ce0fec70241e787ca384a0f1c23703c60fec70141e387ca38420f0c23303c20fec70041e187ca383a0d6c1ad0456063c6898220835b0f5c69f4199833208a410f82031a2106661eb8d3c830f) (q (ReplayFast.packedGroup 6 0x1c94368473187061a5a397cd4707c62cac6bb8d790bbe3564118472d86de2cd234bc2710d2d135e7718ee5082a3b1c26b43a19656156c1d042ff90760bfa1d0c0d107411c8e12986248d2f0d941ad43b5965216cc313839883272cf427583b5032515ce556815289f313e46dc8dac81d3127407484a08ac7111428a8b3e8a43093c1c18316873f3a2c746841911622cd2193c421167615241cf8bcd156e12040e688410286158c1844323965a0c9c19185390ae5131659d82c916962ab425542338466131210fc2330a41078e0f1821e835b06b46bd4523831a35f2262c6970a4508a634b8f388443088426282291ce51c661108e6e8e2f0884736422b9dee08aa246c2f516720d2c38c871707e9121e2438b3d14ae12345964487890e2cda109c723165e1fc41098b288e472cac3f68b2e8d731d0435b87dd093101be35c806e8e430294390401380261c8a37fc09f0dfd1a262f286888d1b24fc396441b96661ffc20d461f814a1a322f1c38304e20d622c2c5e50fee18ac30f45838b0a2cca29dcb3f0e82160a299c53b166510a639e85af0a650fbe4ae8b3a875b2cf427683ee84f321ac2f1426f876209ba01fc279075a00fa1e4cf511ea60f2421443a98a2a0ea41d343e387c20f8a086ca410219117e41e8a3908bd1cb62db883d156e23aa392cef504551c863908b3a8e4705cc30647218a9219a4255471d96561554350470f8cc6120a2f1c57b0bc51b8649c82c8829f24e40a7445b956a116a0b2c6e1167502d605a816516511c2e1d183ae89c7138c29046fd85be1bf45a4457d8436089c18685df1ab1016e02d857d16591a6677182eb8d323bcc175470793da3d4a152c2a51d1507de0fb8b308c071c2c301470591b2236c1c441018202050a381c01f003a03cc3438b288d0b2cec7968f331e9614ac26c82ab0ca60b7426d868507bd1c06558845a8dfb3a2c37e8e8c8dff0e8c41a84ac85bf3a3474582df166d0b8e16f82e316911bf61718b368dcf3a3420c887516691b96730887f1cbd1b8e595817b16c205e2370c66b14760e22143c287166d1b7e03e81408d0736d46e545ad9656158434144138d2e16b2205c40b00e6104a137c22d04de183236ec54909491b6659b81af171a0b12214c42916911b5e6e0868b1b85070e59a829d170e0a6a0dfc1bf03862d2236acee71eb21b4e77a8f4904561b4634b8f368d9f11fc0c846c78fc2291c22d46bf970e0c12264cb3d08f2104a215c42b13b62cf218ccb3b0992113a15ac31b171a0c620ecc1d9056a2cd22eac84b0ba91ace3598b3a8d732cdc596805708fe0b1401782ac8a8f1f7c2db84a08117022c2a346b58c86000c0a046b389562f2c230412f825e102a358c84b09591ab6425884d08151aa651c86328d4f05dc352c4c91675045e2498597022d0e6e59a883d1472124c2cd8117822e050a0e2c37706b506f66b68d6f037a07140a042538c4e0e6a01fc253007d1a8e03f81408d432cac3358a3b08c5130604984c080b7016c59b469f99b202fa027cb3b1066013a2e2c14d028516e628a84548b4f24ec4a38b4a85ff2ce417f849484772cec11d8f4b0a561a142d3441b8bca111a1bdc23b06f6171474d8eab1d2a16e20c7c41b1ab62cb45958d470bbe063c6b18d768a3f08ec2d344e386f6147a11bc23b046d0bae1bd82ea87c3106c27141c1898a0f820c3c41b098a061c0e08e80843f131410f43d78836061c1eb8de0844313141104501898a14020d6c41b03591a7620d818e83e3061c20d81f0831b106c0c641e1883613140c381e089a7061c20d84c509a5080e0c3841b098a080c75243dd830e106c1ee469b830e106c1eb8dda844f106c0c382268437106c0c3821a817f106c0c380be89b308ec26c42f784760bda26ec23b09b908e611d823887bf08ec1ef45238b8a148a290c5c50a4108ae1bd822a84670dec77d82328d33171479346978b8a3ca234ac5e90bd604fa098c13102211a263ef868887e30fc45994693826607ea2f1c5e30d8e15aa348c3f91b2a367a347ca31146e2d2a346c0a70af20e72345c7af0f56050a344c7ff0d861f5a257c94308b50e8659584af17960e8219bca1514361262197c32f066e2d22023cb3505aa011c14f427d94ae2cf2045c08b165d09de13b827d02791a1e675862f19d105f659c8eb305ea05f2342cf591eb60d547a08f448d071fac231467f9ea2190c7a9467b830e106c10d830d044e10dc6ad467985a20b4c5a44677847e092c165467582660672339ce77166e3a6474d8671883239fc72f8e688cdf0da41ac466d9d2a3a5c20c8e5f099d199615584db05ba194a32dc35b0b4a09fc11e46598a2a2cfa32bc9db085a2cf21a9c27b06da0d4a328c383062d17ee51c8a2c89e720d41c4400b883613cc2fd8d590b9a194400545fb835a002a2e6c5df1a89171679085671e45106e6858b3b0992343211dc41b166d061e2e28187098e08ea2e2cb2b0b8a061c2fd8b290aca08ea2e2cb35047601440c344c58b8a173459a437b9dfe3bf432a84c506f62cd232ac3771651194e7db81ec8ca3063c0c6464f88ee1142326c4371a8d192e59c85b512620f120c9c1931679192673b8e7e8c8727dc4fa814285f72cdc12a82fa8c732cec3348833071118de12a8383063d18ce59d8b350286153c41c8119092506060c085b7060d18c659486290aba) (ReplayFast.packedGroup 6 0xa1c3024829807a015415a47cb9db63b743e58339066206fa413ca2917b628b22fdca3912ba17ec5ed8a28904b1474411cee709c61c942d446d59d32145c3d984e31d7e149476986d490430c346d0481f861a0fea40ec267063d0e7e7458e8d073e22b45a5481b9cd639fa2e2c9310b89206674a87b91d750b6e74582db1d1919b633687b8902f20f43bd4815966e092416782928e2b35b46b781bd02961c5236ac6d50a3d0efe7678698863f0c7c18d8249077d204e6ef81e28d470c7c3a986a29023093c18b44df87be190a150c2a11669023e26f808f063d17ee4ae85fa901f17cc3dc480d8cf20a861508b61053d16a629286d10b52147a2c1cf510b063d4a405c66b08f5194e75e8ecf09ae194c771420f841e05d23fcc83d14721fe233ec80b1675197632e867d0905202e55b859290130f6c2b7441d8fba2cba188cab5155e2d2a076c36d14722adc188841d0b5e1e0407648078e6e0fc2402c13f0853171c21443f18ffe0fc45ef844490032cec3fec83d14722adc1c444d389a6080c26a87fb8832397a3fcc66913351fd626784d48fe720c435843d5965e2adc1ea47f19b8207ac6e1455b8ab61fb631484be8f4f1e9c5a54201840207da3f4cb330ef2110a3f1c253097d1f8641e83c48faf2b0c5a547d58e7212623e9cdd7098d1f4606b82628f9f16dc0b3cab702cd17ce73b8b37166a398420c85f28b1f16dc2c747cd83d605023e5c5dd02823b6c19a8edc8cdb39dc59b8e6b1cfe19b2004c95100111f2659d883b0f311f1e41a838c8e2b1c5438d81428c3f094c30f85790f8b2efc31247bd9b82372a3ddc25304c51e3641a87788f0b052c0a146859db60cc476e465385ea3ac226dc4db05b9109e213815086570cac329452b865614aa2bec7850f1a15f20d9cea1065606ca33dc32b0d0908ee195823a86f73a84195837a8a471e143c6867a8a3f0cac28f44d59d4213520c3c7850f1a148c0c343d78f1a1e141eb450b9d42142a177cea105dd07c63c681f083c31e343c281e089a71e343c284d287bb1e341ee469b8f1a1e1434d42278f1a1e14113421b8f1a086a05fc78d017d0c363c2830c80171e140058d911b510aae19582aa85bb0cac16e47b99d423aa23dbc7851b1d1ed63c28d8c8f673a8475547b186fa0d6a3cbc7b1166a1e5c15047b1927e1594250458f927e163a3d6cb3f09662e0422647ab8bca094c304479786ee1e5a332cb3d0d02276425242038f0a3a843c68e770405190e19584dd0cc9160e32b814b0c8512ae3bc858286331a942558bfb06311e8651d86b7144915d623481748aa715d42a9438b97260a5a031c0630a850496034814082270e2c0f44111824a044c088432b86562cc21fccdbb07f103be077849184c62ecc12c40ff820603fa0f5c20b1661037659a81eb01ba2fc4248479f850e02d41a88383166d1e7628a84988d931b240ad8b2c81df114c07784b08f0b360c39c8d848d2336b46dc86908f071e0c3c28b3489fb3a2c27e8e8c8f072ce41f9835b16520dbc3c141c380920b540e1479b8da23d22219c6c308651e6659d89d708c1131e26581c080a3131c0288b2a8f2f0144250431d863a2da418f47959b82081c6e14793841636546e18d9f0d051e461bb835a8f1f1e3466c868704351a7e34f878d995a02d4657478b9b4236d43a547398e722cca261c4f109851e2638b8e828f0f2ce449f87828f0b2ce41ad83f312822ca43c1c5b707891e06434886b027d1dfe09e877d81260c5a3bdcb3b14721182176c2ed063d1de639d873d027d1dde28987308eeb295c4ae8a28825f2cf40b98255025d1dce43b88790941120e3658482894b0aec5f784a48b8b0cd449585c488872ccc3ef84428ee31b5c399c1e31b96377a0f3c0650281011618080450611078e29181e28367148c27c8dbb0366373c2808de30a0a079c17787170a2e3a0c2718e990a4a3aac399851e8383148c0e0476f8a46079a27fc52309fd1dae29181b283c3148c0f044d38a46134a101c52304051d9e59c814104ce08d418347658cd2094a2e2c5c5028111a620f8469166914ae79f8b3d04523d2411d852b1e66147c79783551eb117f61848305046a17f23b1c4cd09a21cd20aec4d102b900de019803703e51d5e09984168eab00cc18b4753863e010418b47518bca1f7c3eb474f92d21c3a329cebb1daa1474271852509b20aac32982dd09b60f7c7ac8f490da21c943a6cee70a5e045e20a8ec681db03b446a88d1022d195e2158657028115ee2bd856a8d171a2c59747279ada1c9c6b745cb8b962cba3a5cdcd1b2a0fea35ac6570d6904062de810108c904e679f83fd1e8102367458e8d0272023235ac42b0d6911de23b841685ff2ce448582fe87273a2c1c98e8c8c8f191c59e4439890e10e45154647890a09a2234c469167628ec59543b596520ed45d8855e8c83190432382f08a4737b41098dea831b148c0c687491ac506360c68d7a8e9335b46b78d5b16fe3562243c487166d15ae2f5856a8b87144c2e14747967619ac41e844f889e2fe41c44745966e092418f807d052518d631a863b028501c616d8b3680db01b4038830680f701fc03d83068e831d045988b3f09da144c174474396561f743504269967a13b4134473f967612ac5f5847a8e731d0459747378bde17c409f4735835206945a447339d7e3d647698f491dce)))) (q (q (ReplayFast.packedGroup 6 0x2cbc3ee853b07aa16dc3028b288e8f179459d8ab70cd60e2433388350e8e15543bc491580b204f2489c36d047a178a480c2cf1201244659d8a3b12ba199a485c2ef0a2d0d761c1835c920b049c0a045af8b5e0f52481c7dd0cd61192333cb3b0cce27641e344e7842e139a480c249059508be4b0822e8c7b33ac31e8ce891f71fdc1f445998b322cd2477cab709e923a64a782c891cf090c15e835a91cb16dc1ea42b39676152423d87c905650406080847a8e8f2ca43f287e289eb2cec5248746822713d408948e189ee2382471c39f106d18763118bc70c39238612a875689930dfc14a426b967a04cc264415f82be04f402c826a91bf06c40a042c580ae0b1246dca5507a5236611e8358900b07fc33c418b828208fc02b82cc830b2cc40e581850316095a1aec23d06da0d720b0c2451009057e0b0815e8de304d437881908333066446bc5cd10851c1e3838f5091ab2cec33389d90901226675e8f2d0ca63b3c1758ee90e4a087c44c41d193a627540e844e789ce044a469cab70a95234659884ed026607ca467c4ed0ead1a4e59884ed0d251a0e6cf868310250d0e22b834283330f8c42181990f6904be59e84eb025d23360b0813c846f3b1c329852f05d608ac11b48cb80ae0b5436c415f82be04f2464cf3f08023d02463c515167d231624c8bc708a9230e6e5876e90cb21ac0d08864910b11a4442882691832ca42ae86290939101659485eb080922fe2ae849c8f0f2fcc3c348bd9d32142a44bc897145922ee02d8294916f02340a5839291670db42f148b1966e39dc20c885287971e041e5460d84fe1832111c695088507b611181ec915f1ce425b40fd81fa2cba0f1cdad03c50f5e05283d6837f0cd40df48ad948a274c23048ab8fb6098a449cac30ae5224638c8e8290c7218c1c940fd8b6e1f7c07e415d842205721a3cceb068e33a22d9c5b3121e23aa3dec4e311211df63db88928a9704fc2a58663071108be41a86b08433086411746a78d4e114a389c4f10ef9132e2658854800b00143de463599d618d467447118e221c4c5a54405965224fc2ab85468803101420084b691532e9422647cf965e1cec3ef87ce914f1f7c20d48a3817e08c2450ce990f6d059e597873b02cd0cc627584b6837f0cec19881be913f397c3a5489d9daa3b9a324c649106d1d2e1f287b91cee133a2ebc4cf0f7100166d68b310bae00143a5489b9ea21ad47a940e584de039409e47b3845219ea32ec38306a117f659c83750bf904be008800d025d13fe4b9873b0cb9088627f82208ed71dac110450189fe1402155c76b0a01088e155822284330aac10c450b8f66142a439c7b31d811ede3d98ebe835b06b43db418d831a1eda3b7cde50edd1ed66bc87b489f713ec59840ef81de2ca217bc2f71651201e4038b3290cf1ce424c47ef90e62cca2adc55b16510fc61f88b328387070c59a44c389862cfa2bdc6c10af51c8605487208dff0ca427b838301220954190401381361bfa007c00f0025116e3f7845a8b1f219c59944a58b1e2ce218cc319167512462488b2881bb129459e40d781ae037221cc46908710476352811c83bf016c0ef46538ca605f244cc6d10cf52236352813090e321c409841c1911a0702447c313111d2256158878090bb198c411484999d633a442e80f28fcf0da42d2416782ce2cba13bc1c9039609da380c9430e011f4e0ab815502791a6e34d81c0853b0a7459447978fce1f6c164445b9286116a320ced51d7a1f4c42a44df9eb23e3426f436f83e600f40fd436186de0d6214ec79705390bc67a88f5313c63d4c178864113be0d823c5cdad0f15187e12d85491092050a1ebc0a70c3d078e1eb81e28a8f151c5944823967628e441e83888f8b146441183cd9daa0f3475d439d84a61f141ce47a79b82370c1de87a69127145c76984e31dce224639285a99e7e2cf459d8f2d06aa16a2447c7810fe604fa445c93f147a222a346c25b0d190c3618683e6911b365434d488b8fde116a11bc6d11e663d247a28f591eaa0f7c11b488988d210e4442c95d16752126424883b094d05e6427884082ef05e45ae8176831f063c3da472f8e5e1ed2441c5b9178e1e723dcce970f71213e51c86cb0d9a1e04427487584e21812439c5e507e120c673488528f272cb46ad85df040517ce1b28358885f367c3dc8db50e6617ca1e6c7311d610bde12983cd0731001618680050f2606f216ecceb19d220c4079423785ee08dc155842f04460b740f648718d4a11ea0dfc1bf028121be3fb886690db173c30245d18d9606843c085d090cf126c5ed844690cb0c4c2184863829a0232430c6150921132e26581c090bf28e43ba485d800a18d23e6c17b0d4a0e22103cdc11b86081c3e6485b99862ca46a38b2b19b21a1c2be454d8a9a0f1a2ebcdad1b961d2c2eb86d6841737046e186d70416081c1ff48599b82370c1058207047d083e0d2820e90af08a47a444cb903e132a42ace61166a2cdc73b84190fe9175e2eb830c8fa31f44250482d9a8e2cac5968d5b0bbe20b2429ce7f106d21461438605166d213e1d18826909b3b6c76e833106722d22423cde30edd21167a886571ea5171619d85c48dbf08a433d402f805e1b7a421cd770f6921065138bfb144505ae1d1816b145520fe009813c906f3a543dc4831829a18d20e8c1d10a9120b6118830c9057) (q (ReplayFast.packedGroup 6 0x179a465c383119527261c1875e938f16dc30449c580b60a1c12a8383090a0b024e1c2530b61270614181c484db08d413649bd81222cc24ddc68f0ec90a8e51d82a293730a1c139884085d30ba459f49b7824e068c0ce49b5849a2cfa14cc5530b2504a60cc846905322cd2015cb31026600ac34988d1007a04a24d9c049034e05d23a7c7790e9d118618c86b308c211a40b845b18fbe16c24d7c119036d0e2e1c58b2c931b2634595438b890a064214cc38b053126b659f84ed096d23e659d8a3912ba23e42d587808f2f14d443846658cca2cf2162cb37047e1214162867682571e5c164855f02561c024c3c28704e2261a47ccb3b09221dcc314862711f125b65a5894f12d926061678980853311a40cc8298935718b44a786209353016c24386fb03211ba62308bcd090107f633586e880772cb40ce85370076014c0fe49a3966a08d413a44a98a9212a20f9c1f303f600f429b4041965a06740208536805f1d8c017499f846a0a82004cad510062954004476596762adc3e48765078d185659d86270c5218545568592933b2d2c55684208ccb295c3324999870620723afcb3704e21d7a035c06b004e04f24cbc79510910ffe3ca83ff0dad1afe59c82670d7d26563618a57144516c62d88490932716c40a14063824e018a4c8cf3f1299197e59681a70cbd263e3988b34838b0e0c0e2498d8ac2118a4c5c38306b526262ab845e930f17ec59a45af965e1f742d747b38e4a0bac11987b2930b121c36c46a98d522cea192cb330d6e0c924aacb39011225521f3cd9507ce260e34f882c8f0b1fc43c249239e92149c4914981846a0a7a4bfcb2d0a7206723f9c6570ef51e7659987df0ef21e72174c4eb05d11bc659485890fd616dc5e186f08f0b1b5c59880030f2a05020b2cb3b12ba059224bc5b5092d1a364b887f2833b2cb40ce8b63033d10765998739083a22e20fac03b00a607d22f3c5e70f0a06f20f3c73904bd04a60f38129028111f6122868c88e311c423e8b4892fb3cfc4d38f4092f71b242438bd911dd252e59d866b1476045233bc67702810d0e123834316551ef67968ed50a3a25243de451f9d763b5428e84e30a4a252c28f4979807607da4bbc2eb12eb0bd477148a9967e22a41d3491787d2245c35f4569965615a4231451189ee1dfa0f4c51103d124de2d584908ceb2cb423c8674836f2cd40db849292670964248805180a22cd20f4c38503d115f6278831e8a47148c2be8b2a924b02ac05486348e5715843f28608835b06b46b6818d0d3a351c6a28b7d1add11ae5968b2b03561caa20fcb35083e11aa0edcb3500a2076a0eecb29009a0772076c0ed167124164828b2c86bb09c41ae415f82be2cb22a5c54b1675089e11389249157089c49b40a7814a029a111c22316651fe655b87f885cb22ac59440a181420b922b5c0970ad523be4778b2c920324cc59648e1890a2382465c901166d229e4538b32868709cc1a1488588ae22121bcc8cb166d05761bc815c915b22b459d45c98b922cea198c331167d1fce45a87f2918b121c530413187660724098420d841a2cca01ac285006922e64628b328c1b0ec43064429917210a20f2c1e51db5247e48f804492df006c00b81bc856f2cb415c82b7049214dc0cd48ab8c5622aa2b8ca4f0ae1071e133831c805301ac01481c6805b0b2c01682c082e305c459548f98a9212023afc23f0525079e0ce802b03cd0a4e59b829316c60b2a2d6ca3b056503ee5958a410ac203ea1b3c7610ebe1242172cb2b05ca29042d6404386ce0d7c39a4039808600e40fa404180aa01040fa430183b20c020f2cedd0bba0792479c8f311f2188a4b6c25302861704311496b82b22caa32fc05704c916b632f85ac92cb2ce41b480870601257e3188142836f2ecc22c4189828214dc0db81888ad721ac0d0856a852f2ccc3ef87791189092e1258b3c84eb0b3c14f8297050e09d4234892b12a5241618a819d00ae24124adc1b5081900ae0ce802b032108362228bdf041924ae4958a2692b30ee44abcb7b032d098e3ef849d04c615742d8854892ab0ca41824199947628e4595804b166901160cc872e805f0114017830892a72cf40b9824b8496191a2e9c6b70ba5253676a851d09c6149426c81ed09b60f7c4a5cf591e921b44392894985ea3b9a2d7c5af165d251629a87ac875f28e41d7494196661794221491f908610dc39746c58d8a2cca48bc917123e2d2a49bc925102524d6093819d00ca150a1f6c1b7032d0a761f6829c837f0ce40df49338346049c0ce4323965a0c8c1334931824e0f02191c127064524b6596815908fe23ba07fc0eb01fe050a3a3c747167d24ae5fe8a248d7f2ce435f830283330f845968d5b1ac606621a8c0b506a11cb64a0872c925313dc1904753870609543a94817902e2cea492c69f07c2358c421878a841f083c59549239eb224861ef86429237158452486e891bf28ec51245b3927e16ca053c0a70aba1eaa32acdad0d3505de0bb8b2a8c87137432184db118e08622ffc56710450dce1b98654837b35b46b781bd165610dc59685ff11bd23be0d380570629091e1418246911f23bc59d474789da0a42378cb29127e158424f44f5848a223a1dcc1ef0de1091e59f8b3b165e2adc33587dd0a26246c2b383ab076e0ee41238b3d09ea2cd41ae8b290b6e0f5451d87469237) (ReplayFast.packedGroup 6 0x2cec2b383ce923b14d41d34919918e144c15144e993b2152412d85b50929138627084e90cf10b8e17181b6909b08cc17588e480e3213403884929207336434383dc91f3210c2e680be91cb08a433d48cb8706006c12481c68be70e0c13885f290c321845944873903e17341fd484d966e09c44654333890e11fc51541a3834e068c4cc432d8a6e0cb41998734892b2ce455b8494905f3aec26b41958d2a1f940ca481d92062caa409c69f0d211b7e7968eb3167222843fa85190bce138c76a894905d61c9436f415382a6247448c81428d832ccc36083f089af3cb42778ee909ae1c9436882eb047502fe05f88430f6a1d244514045966e011446382710c091ede3e58d630f6a10dc6a388a28f0f2ce4252c83d156e1e1c252476f8a461a7c27c869112d504ae0958b2884eb09d459a476b91f22ca23a8c98f16590a6643582988d531aa459a41f18f9607c2397ce9b0f6d1c6674d88728a173a6c28544d59d3221ca0f0c1e109a9140e38c85028e2f1c6474246cf8e2e140a363c7171d091af66e6876e8d57373440941ad835a3692005c1ad001506360c68da28d3f06346d24523831a002a1fdc52307f519862918da087c71a7c1f143e18d3e0f8205fc0bf07c5098e1318b2881db0da4076437186e21982039c073166100ae0158b2c8cef19dc59b449f893e2ca2346c73b0d79186e40e8b3e8957186c39f422789562cca0f1c22703c518fe4728b2e8c4b13c459f45b18ea22ce2273c6cf1659027e04f89ca849b093459f448b8916139a2b5c5b1165114b655986c6861f0c3c59a442d83de0254312439987322ca21a9c9b3167d002657b800884fb21a4346422f813615aa050c09d0141084e45a822e81e702944f14045940a2134662869f07c22cfc31f8e6104260114397891f0ffe1f7429686ab088a1cf439d80b5166203cc289835281e729043c08b37144e24ac13e8487167a092c1d68cd909da04cc0f886b70fba22e439e873b0e7203cc16e8069085a2cec0fd8a3b0cd607bc10685f10e6e0e8c417848084271a7c1f0818d1b4a375c109876b108e1a42385c7810e15281634f83e1031a35646b1891f042636946eb876b108e1a424c1c73d0e761e02426ca051bae21340c681ad0d3a356c4c18d4694131b0c3f7484d84262132502ca051306011466c80be940b063c36187ee93071aac3f747279ab606b40c782131bae1dac42389830e4d25be59b827103a521363b5884d108d25ae423876a909b3694348463f8c7e063434f83e08f9702fc1f047279b4a36841fc463f9bae18fc15543ff8fe225bc39383fe8c7f002c27c8d951b45084e0058da509f106ee123896a83731f2c0dc81bb109906160c2813c821b084c45c40fb99d618fc67440e996562cd459480e901f604340a14959965a07bc09a895893f709c42f945d38f02174a4fbc5d3166927b627f813e939f28d421249a58a26181a2e1c9a51335021e2e18577010d265e2198b3492eb0dcc1ab47e189de135a3dcc56713691d4655b87e08e373b1c0be4463809a012c23146dd96762adc3d1469b939e2cfa2e5c4c70d36172c4cb45e79d662ce42778974893f2cd42ae80d7093d03a6594856101d110ae7a88f5313ea10ac6b68d6f12de179c2c18b2b0e36177c59645b38dba2cf200ac2450b6500461d885a8801b00540068011167e0e543aa45af92ce2cbc1d187790b5d133e3dc8e77099d08de3368855046d1af635e875093cf12140e949e5966617943ef84988d672cf412886468cc3289414381d28a6325741e74087851614c411e8087010505464e981508c372cec33086b3068320cc09f423b9e5a3ccc33d88c704750cf61a0833d0e69114613d851308a10e6630d83988ad31ce44538b2e8ab32cac04d8097149215642b449e3815a1a2a493cedb124e3b724abc9570321273e1d589ac8ff739dc59b85030a0a1fec38b49238da2248a0e9cb370706074a22fc45f16690a0659b824f05020b0221bcb2d1ab210dc4ee430f947220cc18749b786e616924d9c3a7174e0a42367c1590d9d207629e825e8efb1e5436b8003103919ce7598e770e32140c74182ef0ce63cb43be498f936e2072031c06316612076278881c926b2cc4048803d03f1216e4db8b2c8efb2ce475982f50ef921264d98b2a905b2cb449a8b3090231b0c52b8a2e8f332cec3e48799167220e44c7478b96522cec49f883d0abe23042d08142897b2cfc1d884bc80e72cb459e83ad04d201cc01545038a0639dc7414683965e336405f872f0f16216c4168b331a8e1ce43618b310d06172c3ca88a71092273a351c811027908c634f8230882f1a8c20b49e182660e2a36ac7170a0a3a0c17786d493af2cec41c89d70dd11a0e6d68d951bae1a0a002c0051025110e2218b2e93bf14c41f949dd9ac6210a4e7ccc50a4527266eb88468dd31ba459d427d8ace289451783ab04f91e2e3c58dd710250936289824c83272894495819292c32cdc00f802113911ea61248b3689cf143c273444f889e2cea3d1cb3b12c213ca185cb330ffe0c2a3aacb3f0a2614f4126410d966a1584086412f967a121409741c3967619a408187a90f461a3c23d406b966e0954275875500d504a614381c280ab28e4094403d807a015418d406b876605cc0358023058127364da8b309397025c59787df0ef216ac3348452930f0a0c4c345e78e4e))) (q (ReplayFast.packedGroup 6 0x278459b40af82b622e201ccbc7000618444b18051017616dc49f872b16622cec3ef8491007e1be40f7805b00722cc437c81ef00b6278459b4039967a2cfc4ae828908762adc312883d127e16dc51c87df1106142428786cb166e076c1c1800b0346069c2d881bf0af9002e13287cd090e0384064898706b1000e59f86f91ab6002c66c87cb1ac623e40d684f9102639842808b3516622cec01f88c71dde07bc3ef805b0a26220c2878f610d6e375c5958d47108e056c45186cf08760f9c734871710de02bc1aa800316723acc1b284e500720e0c59b403980723cb40bf8b390a722cc4278840702660c844ab80f5137a0ff43b1853705ce09b20bfcf3f101e3aec4a68f8c80731be46ad800b19b21f2c6b188f9035a13e44098e610a0200fc6eb88470d9e1f7c44186b71a8e228c59583e71cd21c5c43780031d66139459c8b3b015e0d540f7805b02b63bbc17e8f3f101e3aec2898f61118e3cb44a68f8c80072cd437c803f0fbe220c35b8b31165602bc0f7805b02b610ec278850f0a1218445e38b3b0b6e2adc1c28b3704e220541b08003035206940d38537065e052c4de80390afa0c8407e817f025a093c36c823d05ae12fc066861e80072f1c3088b3704e20d8402d881503de1be459d803f0fbe220c35b8b2b02b60f6c2db837d156e2574598843b0fee200c4638265033e1a9c2438135025a11a422d87c90006052c07e845302861a9406686e301920962001c75f028206d41278003057608f42a482c91272157a1b0c35906c20db421f43db9662087459b438587062cda1bec04b126502be37c803f0fbe220c35b8b31165607bc02d8b3d043a2cda01ccb3109e20cbc01c80af02d101c64e989d506c6169c296406194722cdc2fd84870cbe01840a087a900e20b0a0edc42909e9021e73b8e6b0cda21bc73f87191da614743a68922807f3bbc37c8d5b001607bc02d803f1672076c5e3861119b22cc46d687cb1ac623e40d6881309f22cec51c82890bbe2cfc7c684f11b2a367c6da8b3707061a5c72f8501043a2cf479f895d06aa3cb44eb837d0d6e375c6a388a305b63d84508808708120a0c27381a3038a04d413180dc86fb076c59d8a3900b607bc37c8b3105122cdc10e8b3d12ba00fc5e3861113ae3cb41aa8f3f1ab6002c66c87cb1ac623e40d684f910262ce41c186971cbe14046d68d951b3e36d47c685df0d0e3bbc1c28289043a2cf44ae8b3f09e2021c204828309ce068c0e289e5026a098c1be43859ec2375c16d83dd19860da418481550cb50b6e72f8e77166e36547598b39103e1af43fd878905de01ec73486711cfe0f9428f84c7106e0b6c3c2430987060da442883090cb50df650680dc843b04cc2428956810f00340ac8b3f010e032405880b3017a277c1ca837d070a26d43d6876309a213340cf8265043a11c2184c12d135217ea144cb2b0cd60a2211ace7510a5076e01f8b39166a1cc459b40f5834e2ce429c83090d7e08d401c8536807f00fc5e386111662076c4b180bb16761f7c2db8ab708a61a940b487cf0c4a20f449f872b1656258c0288491014e19f407a80150b620da459b83830fce068c32d80c91385076e3ef8bc70c222cd44458b3b0df218fc0ed8b3510ea2cda0edc4bf0176076c2b783db03bd222e06684bf10ea2cda27bcaf3111500fe59d8b3d0df207bc3ef805b166204cc31f8b2b12ae121459b4037966211e409984f7007e00da272c71709c918262d58608843b073c10e45a39b2a168c4664963927e271a461cdad1b6a2cc446186bd07fe246e6ca881e919b01ec1ff87328a3f2ce4759851e917f0eac01f861a8f6b2cac33587b4912f033c06689c6901719ac48d4809819e22fa259c1df1012076a0facb3f09d60eac25941eb819a0962057cb31012207ac0fa80ae8db7052c59d80cd017604cc59e854912ba164c0ef8581058e076c36d880a80732cc4278803890ff21fc44b47b792c61c3a204c1590559101e203840912ad110e1388b36832b1ce42214037965a2cc421e8191006e233204dc5eb0fca155430440998132026c0ca440f8f6e35645968cd91652330c34383dd081d1cbe5948cc30d0e07c2338c8a10ce21cba0a9c1531695278e6da807a9247138c392892292f322c444f422b89de1f84774822b043e248a1f3cdd7165a2cac2ef818f10420f9c03d43e59cbe0f943a5872f0a3d014e029897893971b2c51249378fbe24da03ac1a700ae01d2363ce690d8d271e3ef89c6938705540bd41f9966208fc0fc86789367270c594499986e60d941c649819cd60f9222cc0cd08b11f863f085e688232cf42068ba508211b164c08b348c9b14d445444b1965212c4229858b0921058e0b186c51659103e4108d6f1ada3364207864c88a3115c228439387262cd420c8b36811b023459b486f8412142a3edc5e50fb621ba21bc3e3086e351a4c6c3e50e961cbc75d896a8f6f35643db496b9e8225344b544e58e5e082673b8e7e83f30244272820903f10ed659485e507690c6e278831a8c9b2084326866087032cdc168838105951ed65958a4913191d26399880e8acb0a1c13889f680a3159402843e387c6210c3da87490461263e59986c307e10d3e1a7861a92d73ac459c8f410655255e4ab8b2c8d5709c459b407b9b2a1aac6d6881e80db01ec036840c923f2cb40c88315042e0cf429b43cf896e) (q (ReplayFast.packedGroup 6 0x6ec59d8f2d06aa253475d8ebd1d66215455b821314021f243c2819083772cac2ef8d47166a2cdc6d68b31167a3b1c0d18ed30a5e1c9411988e505d61c6c32988550382330c02580c902ea2cec3718469156e1a943d141919236131a0c4cb3b12ba16b209bc0cd0965047e1b18398820b13ec48e40cb8e4a2132037c821037d000e0018739166201440378b3f0756144c12f406f80a2000c59f8b310e721be40f7805b166e032c0dd806f019604140018b3d0f821844147406f89e20a0c1c1893500dd032e0288b3708fe04140018b3f16621efc39c86f903de1f7c02d8b3909e2032c1a98b3b0f6a10243b1851305060e92089c1370fad041659a805100062cfc59887c10e721be40f787df00b62cdc23f8273087a2cec082824703762adc595885b055a06440d286d9019608fc0fc8507068618441db86db06ba12fa082cb3500a22cdc139847f00062cfc598873903de016c59c84f10db20de41a982cf05a20b4c26684d101960f045a481270282024410040cb8a1a044a032cdb5023d01460018b3f16621f043df87c30e7a1cec39c86f903de016c06581330d260fac30880650f02014459c89630176097459d4065966a000c59880cb02661ce40f783eb167e1a4c37c805b166e12140cb8065047e09c417d40cb8006032c3e187bf167a1cec39e8781125628e459d40cb967a000c3df87c3166a2cec4ae8443020a2cfc1aa8cd90df2356c3e58d6311f2375c3b78813108e39843678f3f166213c47638f611f1a1f0439c81ef0fbe016c59b8e7708320e0c3c489350e8a200c3fb86870c2222f415185b706020df47778321166a2cf46eb8b3f0e72356c02d81891a8e228c0f980ca86433ac44508ed30a3a3cb4271852512423d647a486d10e4a3b9c49383bb0d1e116c21283f486032adc3ef8b2b0e3a28ec33587790f450a8e001810503de1ce459f8b3109e22cdc1c18935167a1efc3e18b351676110c02d874519b21be46ad8b390312351c451830103e70f9c407418996622cdc245895d088613c451d82a3066626141bc873105a20b4c11f8509126104ee16882d31261041659d805b03de1be400187390e761efc5988105167e1a4c276813306de014459c85b70fbe2cdc242821d032e2cac1d0871d14761de412285db106a096c24a40518fbe2cec59b821d05122cd41b28133090a0874138819716561a840328a3b0cd601443628188820b000c08287c30f7e2cf439d873d0f0224ac51c8b3a820b2cf4082895d1675041659b8b350832000c6eb8cd90f961be46ad8d6311f2204c423876f0ff639dc7308789117a041479f8b3d1ec23e343e087bf0f8607bc3ef813b1a8e228c1f3880f09aa2cec1aa83010b6e105428c86870c220df477780cb1d623aec76a8ee70e4a08cc29289211eb23d243688f2c81973bbc59b8b3508321f2c6ad8d6311f2204c423876f0ff639dc7308789117a135459e835504e2177c79f8f611f1a2cfc6d68b310e72016c1b286c51e5a253475e88550382330c01a84f10be602c40cf8001045a1de402a80cb1255067e598813d0fa604b40f9819e86032cf41aa8e770006375c66c87cb0df2356c6b188f91026211c7308789166e2cd420c84d50ede1fec45e8f3f1ec23e343e18b391d663aec7968eef129904ee59e80030f7e1f0c39d87df139e0c8459d82a311be28ec3358ab70276032c3bc8245109620d44cd89a10fee186430b8301120d0c8659b8b350832375c66c87cb0df2356c6b188f91026211c3b787fb1cee39843c488bd1e7e2cf47b08f8d1b5a1efc3e18b391d66228459d88df06aa032c3bc8eef02123cb40b2894d0eba3aec6e18d95085d0c06484890d0601041659e810512ba2cea082cb2b00061f0c39e873b0ba62cac59e80030f7e1f0c39d87df020a2ce459d83a10e3a237c51d866b156e1de4122810909d2266a188c11d101d0c061f483110b7612ba082cb3516562cf400187bf0f86273c59b85650df21f7c1b28b3b07421c7435088df1476077c3bc8051021220742c086c5020a0f640d8866b11aa1ba43948549029606220d8c14d03621ca217ecf511ea61c1c4f985a685cf02ec12242df906e1c62083cb3b107a234a038c10700e10a3e59d8a3904fa10a441e8ab712c602ec2a5426d8dd214d41804265847a1f9a131c95d1472275c3ef8809093a15ac49b82630176050c37484ff0681097651c83a3144907ae1df88e4837f36b46da891b0d7905fe09088c482f72244338411f8e660ffc03d411d9b5a168c59840f59cd21392070c6ab04b900fe41089e28073033c0f5402f81a203342364003967e2cec070835512ba1f7c01f88c700060a24057803916723acc37c81ef1662016c21d8a3919b21f2c6ad8d6311f2204c3088bc71dde144c44185090a1e13c47b080c50d6e1b2c6eb8727166e39dc6a388470706087445187fb1e7e0bbc1f388910ce2047459b895d16720a241b2827101ea121c0178984823b397c7348e7f023a068c29c8f8d023e2ce475983691e5a253475d883705be02343b18954823f15ac49b884f0f0204fc24388330baa12b44ac81b711fa0354254411d966e0e0c59c8265033e121c23a812d130e213c49b866f0192031c0bd8175083e11bc08f811c805f099414782d1005d03d63ef85fb109e21fc43e860881c31f7c01f88c71676000c14480af16621be40f7805b167a) (ReplayFast.packedGroup 6 0x1f74524866b005e1cfc08a80fe817b07fc0f3883d156e02f451c8b291046168433182470afe2cdc21485a5136e1e0407642479662097a0ffc5670661079e5948b371672079c1d883b304c9079e59884ed096d06ee59587dd0ab216ba076c36d01da0b9c22f40eb96561f7433580eb020106060ac8450817b0cc4594857f030228e4198856703760ba441388a909d624742b38b290afe02f427582f30c6e2cda05eca39107a121c0dd84eb00b625bc05e8b3683032ce459487e7166d02f62d089b70c6e166432586a88083179412387df00062cc40df800d00b62cdc05e8b3b136a0ec41d98181048e003459887df000606fc0ff8b37017a24fc44b8b3b051228e44da83ab0e7a1cec3c08567104e1bec02d821d156e20f42d083b3076222a413280410b0e18ca0c0c4a503ce0e0c12a82850a2102f673b8b3703fe1cf439d82470f023e343ef8003166206fc00684ed035e3d0402d8b391d661d0425b88a916763cb47b0856707620ecc29a84d1099a28e414488270bbe1bec6ad821d19b2085c10a86870f96375c37e8d631086204c3b788470a0a0bbc777826519860f7401f88911142010472f8e691cfe20dc28f8f511ea617841e489f50372094c1af889b09220d9c19f838903b20602020cb31042a085c26684d1166e121409984ed008219e405e85410ec60fdc22e848884c7121415d410196762cac35b8a3b0cd6252c0804247801a2cd402d8b37090a25ba0ffc7df0006163a0fcc5ab079506be2f281af001a000c0fc81bb0fbe2cc40df87b904c207fc45441f9801a016c59a81f90e7210044b741ff967614d42fd89a7102d07e600187df0b1d079e4f38b36835f2ce400684eb0006079c39c8741115e22a425e8b3107662cec29a85e5035e06ec2fd8b3714aa09940fc41e78bca000c3ef858e8377271459b41af801a13b459c87391152133426881e708061004099805b166a02f659b82710d2e0e940d78387059e0b4c16a86790a8207ec1b781ff0281010659b82710cf21322006c5e5166200341238b3f166e000c00688c70fbe2cf402081bb165604dc05e84f7127e225c2db805b0ac6163c0f980c50dda1cf40ef831309ea1e042c0857107b22cec33e8ab70bf602a43138823090e295423587590576001c21a85b0848f144c59f41bb8d6e158a006c0bd166e06ec1238b2b08fe010449f8897167a000c3ef805b04c6003405e8041127e225c59e80030fbe09f42c7867d0ef202a405580bb060100361c180350502163c39c824d167e00341ca8b3b0cfa08f404984c1107a2adc325831a84c702f4020893f112e2cf43ef855f0cf906ee59f8003017a2cdc1318b3d0082223c6a3869d09ee3d8473b893f112e3cfc3ef84f1037e20ac3dc8dd70b1e1cf46d68f8d074e2cec796867d0a6a20f41aa81bb0bf602a405586271046205c456818f14aa1b5c180828f0eb2275434f876f0d2202ec7638d95108e077c6cf87fb0b0236d4777887507b21ccc72f846b1cd222440038e7f10de0e7c1bd4263967a010405e893f112e1f7c2af867c838f23bc0e340bd817a2cfa0d2c30d00f502f62f280bd0a2606920d4c67309fa1dc20d2c2fb0a76159c0208b37017a270459e8739166213c41a98b3b0a6a28e44eb804904a6181c131416382c605643da40bd85f62cc4278873d0e762cdc59c8041167a000c02d8781017a231c59d8289147225742fd81bb026e275c512848703420c5441981a30dd21ac44ec88f711fe094c31040bd85f61cec020873d0f022cc439c8b3716722cf4001805b09860fbc29a84cd09a22cec1448a390bf606ec2438a5503f20c8418a85390352069443a87e706120e0c2458369018602f42a08307072e0764171432182aa1f9c058886c86031f7c4c987aa85f7179400187df0b1d0aee27881a3062907ae75d823303d50ab62678eba83f3257451c89d70092094c3ef89b304c60d9c2488421128e24ec39f875b01a207e20ddc6ed0df60ac41e541b9815626ca09bc15b0419042e02d86eb03560c52024c0a501521082020cb3f00061f7c020873d0bd2163a020c5e500b62cd459b82710706205459884f10fbe000c08581f30a263d842878509118e06ec59c85b71d622cf42b180c50dda1adc0d08f8d06262cac09b800102b6010459c85b7167a091459d8ab7106a1c8424a88ed11e2096c067862080833b1c1568edb1dba177434281b906720c5423a85410082216c0968141047e244c02480750c5e0962156cb35166e106473b8dd71dde398437686b71ab62cac6a3818f0e4e177c34e88130a0a211c17787890a2e22847698ee70e4a08cc47282eb1dc63b3c75d880f046200fe6d6803e821717945988b3d0fbe000c0df87b909e206ec59c85b7166a2cdc13883830c0a0d6c01c83770486163c2a380bb074e1de459d8535106a15240c48999026e042c37986fb05750a8e33085cd104109ce3e5881300de177c5958d450cc2230a100c8130ede211c36a41bb837617a439e80030fbe163a0fcc007059106ee2f281ba83e71cec36585b8837706ec59f41bf8e72163a0ddcdad16622cd47778e611e7e2cf400187df00b62cdc73b82710832375c7c685f305ea1ddc39884f107063d844638563102a031437686b703420c4c6ad8b2b1a8e1c9c0c785df02b61a74282869f0d22211c3c488bd19b21a1c45188211b6a01ec40784d50a32))))) (q (q (q (ReplayFast.packedGroup 6 0x39a438b886f057636b43438eef1f1a3d84763880f04123b4c44c885519b2070200ec36b0a120d6a005cb3f166e0e0c59884f1165601040488521001600d429e803c8017010459b8b3f07062cc42788017003a0c7c19d80910a42071c381800b17b62bcc57b8dd71dde351c34e8b2b0bbe3e347b08b2919861f7c2f285b7127e0f8c24885951b5a00f43b785b105e21a0c0e4856902163cbc2818d5b19b2070473b82488083002c5ed8b3f0a2a375c59b83831dde2cc46a3869d0a462cac2ef8f8d1ec23b1c026860510ea20ac59d8f2d130e397c42f895d06aa2adc51c883d1ab6063c40b85a10f3239dc34f897d008202d44ba87e70b321aa41188eb10c960d2c36b882103660a9418e40419bae2cdc59f800b0a2a013443a8e5f1a8e1a742918bdb167620ac42f818f0d3e13e41558ab712ba18144c3881712fa356c1aa8f2d15e62bdc59585df00fa2cc459b8b3b107a28e455b895d0b422cfc3028987149e2cac01a827f0a7a20ac43a83830fbe16dc49f80410c2a029c354806102aa1f4c11e865b01be020a030c83d156e2cfc59b8383166213c45958087025a2dd40678060810f0adc18b831d085a25fc325407d846220841fc88470d9e0b8a026cb290fbe17942db893f0abe165433e400b967e2cdc1c18b3109e22cac00580910a42013401a853d007901360058b37167e0e0c59884f1003a005c18f833b038e2ca42db893f0b622cea005cdd71a8e1a745958b3b1e5a25741aa8ab7147210cc40b8d5b0e4e063c40988470ff6002c0ad8431069224ac4be886b052e0b8a005cb3b12ba10cc3938dd71a8e1a740c78813108e1fec55b881713b61ff43528d5b06aa3cb45958b3705b200d45988b3f00160e0c12a813111c20ec4288400b9e7e0b8c2f28b3b12ba10cc3938dd71a8e1a740c78813108e1fec3fe86631ab639dc51c89d7156e205c1aa8f2d1b5a3bbc59585df1f1a3d8476387df0b6e24fc05386d71b2a367c6da87331122002c39e8781145a25f404384c7103e3364451400b85b22cec41e8a39156e25742d085b7127e275c3ef87ab009a205c4ea88ad08662cdc1c18b2b0a66151403e8057034e002a171cd470d3a204c4238e77165636b47778b310bbe3e347b08ec7046200fc44880871b2a336405d42d996521f7c2f285b7127e157c2ca867c849322441c18ec7010e3cfc12a8511050a0a020f3ccd9038101f659f8b3707062cc42788b2b10b61d440a0831f049201f419a82930b62236c4c340d3870600d43bf4075966a08fc595804b12ba050429b8075120a079c243888901a626e414d42cf8d3a204c4238e771cc21e246ad84f10bbe3b1c09681c919b2228c01f880f1cd20aec10484e31da614bc39286d10a4e24847ac8f491e7e121412a83b3056a23bc20b41eb9d8e17743f88ee70e661c9440781ea83ef07644ed8460807b024401e81f6858f259c1a442c38a5e082476942bb9d8e146c28b8ed305ea3ac407a420984121c6215cc8630c9108de1dd8927046d018641e8060856b0ecc088422b9e7e08aa11bc7110919071e0488329056904a647784870872288c2188128830b0e0c2428255038d033e1c1827f05721dfa046cb351bae36b40ab81550bbe3d8404687951b2a207c26382371e7e09bc0c2821c811b033c04980910119079e4778439109101d611f80750281067e01a83831166079c05889350ebe0924127814100ae067a0f3c3830a7a072412781e70ebd0a3e12489608503095424282c10e262452132c0b50cdd091e59d86270c5218b43158549137508861c1866e83ff15d43e641fd9cd622c20f3cb31012220a435181cb03ed018e0b886a500c6208c1c740f396720c5448f85fc811b268c0a040219b8603cc6e0401f8042007c04640a3814602941c940ad815602b41c941df802e006404641dd867a17f20d4c8d707c5001e59b800716522cc40e581c910d9060659c87350ec614dc0448345060905764ae848502e618341288757128a07640a8c9db0ef5052e7c6871b05d608a411d410b8d3e1a444e440ed88ce0572068c12f10d9033e13382b4800f2ca40038b35166e09c430240cd949e28c40a840c582e615fc26040bd947603b205dccc504622ca440f85ca805f0b741ee803e805311e41d58180800f02f459e81a9166e2ca4302882b005e2cdc4c38a4f14aa1bec2438a39107a09c406a8ab712ba2ca4447867d102e01245988b2b13aa033406280bb144a117c57989b707a6182c4da80b10fb21e943fb80290216001a066ca39107a03540ef8581058e0f640ee846b08be24f41e9860b0fb21e943fb8006805f02f40d4802f014602941c98b3d1bae33141f080d1147203340768d4707c61a7c0678ceb19b2086c15183f9108e39dc6b785791ab622ac448852309f208843fd88bd1e7e3cb475980a3014a0e4c73b8cd9115622444508eef1ec20d547c6851f0cda365432a402f817a2cf44ae814b16561adc59884c30a6a00ba0cdc2a31b69052e05e8b3d16722cdc59487e701622cc44ae8a3900b618141c1886d09e2122c261898702aa04b448e84870df610840cd814b0ec614dc15b82d9058506a65948607166d03fe291818d09f20aac6d68e77166e3cb459c82f51d663cfc3488d9f0402211c6da81a8809f1f7452481fc805f2cac3a1802f0cd6013c05d877881db1f7435b81fc81ab035422c402f9656) (q (ReplayFast.packedGroup 6 0x19c0cb82cd01021502026cd5b00161adc3ee8b37167e2cc4278804d0706122c02f8b3f166e0e0c777800b1bae1adc3ee8f8d1ec23b1c52080870a2a21d41f98e5f04fe0a1459d8f2d111e14f429f835516723acc0628e7705ea3cfc66c8d950f96358c47c808c80bf2cd443a836d04e222cc28a8509016a1074106803d03de2cec3358a3b12ba118c199828f00c20de40a0824f024e20b4489854300be081414880910a6a0a7c0ec81648123201411f408d81fe028c10040879172260c49540638e7a1e02026cb311bae356c00587dd166e2cfc59483830bca013428a8063167e14545948b370d0e330c1f08d630352204c423876f1dde13c40058f611d8e1bc40088b391d660bd40e3873110c6397c36782ef0a2e2cec1448e770bbe1e244508ed31dce1c94119814b057239a401f8cd907b9018e59a82710e620d6c59c82430ab62cec51d895d156e0aca026cb29167e2cdc5988d5b0d0e17946eb8cc307c2358c0d48813108e1dbc6d6848b07063bbc278800b0d6e3e347b08ec700c62cd4730841904e20074367841d041a00f40f78b3b147625741998e77051e01841bc8789037a093c10381411b2a22f4093882d1b3e095c66c8db50fa61ccc6a28e69101e0aec269804d0ca6032a031c6b7148224ac434886b052d002e0058b3916622cac59b8b3f00c6021c3618383006a2cec048828704e209fc59a885f167a04bc046409186d209941ad8515131d021e59b8b3100c62cfc2788b2b010e2cf4220812f04aa0ec4069408d84aa1442043cf2d1676351c34e818f0d3e356c59b8b3100c6375c59f800b16720bd475984f11656177c7638355010e2cd4730804b008a0dd47778875116609c428a8cd9016a02c4451882107f2211c36782ef0a2e138c048815b026e1f4c01f81ef04de08b407a8f3f008e3b4c292808c81233cb4777800b16720bd47638eb300c6021c59a80451cc2375c6a3869d031e1a7c59585df1ab62cdc59f8cd9114620841fc88470d9e0bbc28b84e3006a2cec1aa8b311f1a3d840488f3f0a4a24847ac8f490da21c947738ed307ce03d2048c38304aa0614137853d056a1442043cb3b1cee28e44ae89d71e5a063c6ad8dd7167e002c59c82f51d662cc46a3869d1656177c59b8f8d1ec23b1c6d688130ede211c3fd82ef0a2e3bbc1c184e30efa021c0bd8ed31dce1c94368823b05d605f433684c719b2228c48d40879b5a063c3998db51b2a367a03ec63d00f9020e6758ce9124a18ec07c832680fb2cec6758ce9124a03ec31d899c80c72cfc0058b3916622cac59b8b2900c62cf4220812f0762020c0058b3916522cc459b8b3f00c62cf45958255090a04cc20884410762159c59d812f09e2071c0088a390d6a1ba4419807d0d8609e43bc88a681072cd40418a090a2a1cc2041cb3f00fb095427883830efe01640ab826280c72ca459f800b16722cdc03186c31412295c45385150e761cf439883ef166a0f2c59d406380162ce417a8ec71d66375c6a3869d19860f8c5948813108e1dbc59585df1ab608c401f850305de145c6d68687166e3e347b08eef1e5a138c73b88910ce23b4c77387250da208ec175817d03ce19b2008cb290bca02a40dc400b967e2cc459b838300c62cfc59b8383166213c459580110122148400580350a7a00f2005cb2b167e2cdc1c1800b166a2cc400884f1038e3ac43a987f10e06177420c8e611bae3bbc6a3869d0bbe3e347b08ec71652330c3ef85e507c636b401e876f0d06042c0df8d950a0639a407a87ff1b3e0bbc66c8ed31ab636d415d81870f263b9c41b86530e4a07ac17582330a2a14aa031cb3d088204bc12a83b10e26173c140404193ae1e2a008cb3f166e002c59a82711cc2375c7778b311a8e1a7459585df1f1a3d8400886051166011428a8cd9016a263c05f8d5b0d3e228c41083f9108e1b3c020803f1cd21c5c43782bb114602fc01f869d0d3e20841fc88471cc239a438b8dad1d8e203c1048ed31b2a226405d885480c309c41c1828f05261d7c16a813a80832cfc59b8b2b1662002c59a801116762adc1aa895d1e5a01147308dd71a8e1a7466c80bf0d3e177c45980b504e2181428a898f1ab6228c41083f9108e1b3c058836d009600d41c1801d091613c43ef80c9007e39a438b886f00822cfc59b838316623bbc6a38b2b1f1a3d840aa82ce808308f4351824f063a0cb4020815b026e1f540f7806308ba22241c0819f051e0de4498404196762adc4ae8b35165615b437181ff08d21a940ec883b078e0a8441f89d9047e0034129842d10b5004659b800b166a09c47308dd7167e0e0c7778b3109e2351c34e8b2b0bbe3e347b08ec71652330c59d87df0bca0f8c4ae8ab71e5a204c3b788470d9e01043618a090ad2106c57b8515136a1cc41ad878f1d621cb401f80f505de10fc76982bb048e138c1dd8ee70e4a16a400882550c6e0ecc288892f028a1e343c140419bae351c66183e30d3a2ca43b7800b1cc2204c42386cf1b5a3cb459d895d0d0e179459b8b3504e2106459f83831dde2cac2ef8f8d1ec23b1c6ad8231007e39a438b886f0576138c0208af70a2a1cc41ad8eb10e5a03d421f8ed3048e0eec1de8ee70e4a1b4411d82eb19b236540c381e1106e194a020c00b1bae330c5948d5b0081013676382c28083351c34e83e31026211c59585df046200fc730876f0d9e) (ReplayFast.packedGroup 6 0x3cc0ec82bf0dd2195c20840c5967a1214323824b057e060418a40af9ab6029c51c8b3d167e010401a8b390bbe3d843648349144a21ac3bc8297015e331406287dd1cbe351c4518f8d00c90256735809480cb39dc3c48d5b1a8e375c59c8eb3167a36541f3817b1cd2025473f86550e062494431883700c9031602586c902aa043407240c183021d8c0ee4069967e2ce41b486590b4a02c40684041814e01a459586b70e8628ec3ee866b167e010455b80c50a2a24ac06088830ef21e8a062c04100d22cdc0628b3504e21812062cb2b111d010677780a700d225741aa8b3716561adc3a18a3b0fba351434e8b3f1ec22ce475980410a2a24644958dd714ae39dc06086e50dce356c66c88a31106021c05f87791f1a1a7c348876f0212211c282878905de228405e8f3f1e5a033c4a64041814e01a44ae8b371656031459b8b3f16720da42d28dd71a8a1a7466c80bf0d3e1a44423876f00d236b47778af301962cc42bf84ed128a22bc02040cb9e7e032c0058b2b014e28ec3ee866b0d6e16f440e806900123cb47c68d45017e3acc4ae8355166e3d8414489d7198a39dc3fd86d705de034c4eb86350e3e01f2069c661043636d4399817b0a3e19b42638d9510e5032e43a8b34818b159430240bd934e1ba2034cb3f017a145459b8b3d090a2cac51d86b7103a1f7459884ed026603142b3896712d20eb4125841d100e1cdc0348562818b029c59f80bd0a2a031455b8b2b0d6e1d0c51d866b0fba237c06088830ef220d41c440bd967e2cf459884ed018a2adc59b8b2b0cd602f42d2836d166a17fc45781bb01d503165988b3f167a2cdc062857f0881031659c80a7167e031428a8369166e2cac35b866b0fba220c39e80cb07060d62034c1ef06de1a4c034814100ae0fb2067c3111d75032e59582710aca2cd42ac83a2818b2cc459f8b370fce02f659e80b30afe1acc30d40a7966e269459f40a3921e16d44db85b0800f06bc00340959d6639dc3368ebb1daa252428e87b30bce1fd40ef80a30b062634796408f967a05cc359813c80572cc44f0802b00b214f2046cb31166a0dd413786c50a7a00aa039c26d08f501b66d685df0fc2365403f4031966213b4099853d11a201cc0158173006201b2040cb3506ca267a03fcd5b0f2607046e08dc300421fd43d7839280f3121402b88ef043a07bc09b406780b20872032cf2d1d7625ac030c6ff1135017e594867f05fa18c2026c9470a59010e36582450ba101064ae80ea80371e543f8878500361d9a01bc9db0dd1007644088870dd1002e59b801d0016181c59f8513001500a61f08d6303520f741518064803b2ca43ef800b167e144c2f2801d075614ec020802916560c2c35b844703de2cc459d863f1672090445f8023006d01060058b3f0a2600740fa8535075614ec17484eb08f22ca42f287df166a0044598857700822ca42db893f0962230419b88170b262cec4fa826a80832ce42668b3b02c606fc14481ef0ffe19d40f480430f621d8a00ecb3d1676002c6eb804d04f62cfc594800d0a26257400e8a3b00be2ce43bb8b36803b002c6eb804d167e01845958b3716521f7c2f28b3d008216dc0058dd7009a115c0ac8b3b12ba09ec5988b3f0a260e0c1ad8377048610fc3e885490eca27fc50184451412219c0f7892d0039018659c8777166d017e59d866b165217943ef8ab70ab60f1c15983b500be24e440187f70255017e47380e680b72cec55b87c90a921532020cb3b156e257451c8040809b330c66c872f03523cfc59e8b290d0e17947c68eef166a004402685891b2a2cec1aa8f2d16720bd476383e10ede204c4238e5f0d9e3acc177851709c6149459a8a490ac219ac6d68b3112ba02f414481cd0c06177c6ad83dd007e21cc73480f51da63b9c39286d11e923d6432182391eaa3d1479982eb02fa227c26380210f2a1e141c988cb0469013659e8b3116760d54594800b1e5a330c66c872f03520f843b78813108e397c3678dad1e7e2cfc2898eef1656351c2ef878f007e39a438b886f0576138c292804d051a0a2c2258754809b397c7348b3b06aa3cb459a8b290d0e17947c687df19863b1c4ae8a3913ae013459d8ab70f15013659c8eb305ea03d46ca8ed307f63b9c39286d11e923d6432182391eaa3d1479982eb02fa227c26386d70c62184c3c8403d90760f1200ecb351662216c2788751007a0c7c59c8141047e16dc03c829c80172cdc59f838300b62cfc59b800b003a01341c186b70fba295c02f87ff0a2a158c0f98807016a25c4459899680bf0fcc4c38b3a80b72cf4097848504aa2cc438982690b9e0ec4140404d966e2cfc0268b29003a002c35b8b37167e295c1c18b3109e228242b487ff0bca0a9c1d48af715e60f3c3dc816516760a1c4fe81090cd60d6c113847b06ee030408f404d967a04bc242825509d62cc422083b107061dfc02c82850581007600586b7166e2cfc0268b3d025e095400e8b3108822cec2b383b114760e0c389851101a2016428a8370803b2cfc0268b3d09d62cdc12a8485025e2cc422081330ace0ec4208801d00162cec51d866b16522cfc2758b3704aa0a243fe8b39038e179400886b50dd220e41c1805b0e261f4a02dc4f103460954099818504c619440ce814d00b602540f78722803b2cd41c187530c6e09c4288808f00fe00740c580590846))) (q (ReplayFast.packedGroup 6 0x2894106848708d228e451b819900aa1fdc73b87fb166a39840ec83e91b5a00fc3c48271083239a440788bd00ee0a6c1048f2d0e420b5c28c84e3018214241a680d103de1e8411680d30a7a23641078901025a1384057823e81a33ac475d8ed509ae21540e08ceb19d2249431d861e818314647778f2d09c62cd47c683cd104a3cfc4be8069137e129c75882dd0d3a0f8c40988471cc239dc3c48b37083222847778dad1ab608c466c803f0382203c42a83cd105d028e053801300fa2cdc02e80a311662cd2051c95d001628e44e58a250d9a076a03ecb370cb201f459a82710c0901f606080130016029c59f8659000e2bdc5798bdb166e017401080a3016a01f2051c013014e2bdc5798bdb0cb2002c01080a301a2196407040d1936e20f451c8213156e25742cd84930a921fe44cd81430736198c45283c50e6e1d843b68769088e1fdc08981528183004c00580a7167e19640038af715e62f6c0208b37006a01747c68415156e00845988dd7198a25741aa85df1ec20da43f38cd9016202d403e8b35008a012c138841901da01a43628f3f1cee14140608e77166a10647308f2d1dde0f8452b89f91ab61f246b182dd10860f74139803f1122203c73488bd04121f12060c827110a14c402a829b045a0be429e87d3074e083c270407d8852084c55b895d147220f43bd8049020e27542a9829904b6170430584970c3a1e9447440659a8e365405d405d80822cdc01a8013014e002c0048b3f16723acc0108b311bae33141f0852312ba0d542ef8f611dde336403e8041166e00d40538b3f16720da475980131662375c1f0895d0bbe011402582710832019405880c1132a1e846ad8d47031e08c434f882107f2211c0688e610d9e3cb41778e770f12228406f85090a1e0d3401f880f1d76034c062846900aa0a6c107822d09c20b4433c853d11b2010c266817700ba0a4206fcb3708323acc0688e61014e2cfc0208b311bae0f84009895d018226543d0818f0d3e177c6ad8d47046220841fc88471cee1e2445080450d9e0bbc0328b391dde00d47b0803f101e3aec065407d966a397c51c85fb1cee295c6ad8d6310861a7c27c82ab01ce397c00580a7167e01045988dd7198a0f8429185df0026295c6ad8d6310861a7c27c82ab166a28e459c8cd91dde00d4004895d06aa3d8432c8af30fce275c03e83dd10420fe46d68db50c0a3cb47c6827f0a7a037c79f82da81cf1e845128d4702b608c44108f8d07f2211c36782ef1e5a039c07288ab1e7e05ec734894d1cfe3aec2eb8d950ca9039651c895d134e1ba40ec88330c1a068429e814701ca04f2073ca3912ba33ac674892500fa18ec559859281cb05cc4d388710a6a1d1a06ac0b10afe035430d40df8afe097a06ac4ed02b90316777895d06aa2cfc7b08a2d1f1a03144c840d38d921f4c512822d00a903460538b3f00822cc46eb83e10026257406089950f42063c34f85df1ab6351c118882107f2211c0328b37008a2ce466c8eef006a3acc1aa8f61147217ec5128e770ff6056c1778f8d1b2a0f9c0bd8dad017607f475d80cb069a0314796899081973e3403487bc818b09c41b4826f0afe13b44d3853d11b21e5c14840c1966e2ce432c8730810b210c05f8d631a8e356c51d877480d309bc2bf861a80cb2cdc2f98b388087030459c402192ba28c452788268027002c0108ab7167a01040538b3f166e00d42428065166a28e45988133019e14f421480cb018a1454009817903261b2c3668245167a13b436681a112f6281c02180690d5a02140b940c5801600840328b350852032c0628041167e2cf45988b37006a033c29e857f1359032e43587810746198c3fe40c58016019459a8021167e010459b8b310fce028c01a80cf0a7a20f451c8b3d156e03141b9859b012a159c12f40c58b4a2cda04ac5a10c65019659b806516620254009c00b004210a40208035167e033c29e8b3d026613b455b80b1016a15fc11e89530fa6263c03c8647029204c408881b50d4a0504057820d0d9a06841d18245106a004c5008388815f07bc1b7409591662cda034c1a1106a1b341d185d10fe6256a032cb3704e21964302403185de1462010c0210ace2cdc2208b3080432cfc59b8b31019e0084097823c80432cdc01088b3166900860538b3700d2008436183af08620d2443586f50e9e201a010c0a714722ce459f8b370fce2cc406780411bae36b473b8cd90f9601a459e8485006a3bbc1b48eb30bbe3d846ad80651ac61794421807901961a7c348876f02b61adc36586cd108e03140188d470ff6397c45182ef0f123e3401f80950bca1f7c51c800b03de151439e87790f0220cc37481b7023202bc010820b01aa0e72057c4c71b2a207a04ac17b012901960538b3f00822cdc5988a391dde01a466c8dd70f96177c6ad8d6310861a7c34888471d661dbc3fd82ef015e031472f8f6101a21adc2ef8b311bae1f2c6ad8d631086351c451869f0d22211c7598cc50ede1fec1778f8d00c9034666280a7167e010459b8b3114723bbc0348cd91bae1f2c2ef8d5b1ac6210c34f8691108e3acc3b787fb05de02bc0628e5f1ec20d24512886b0ef222e43ee8d471f1a228c03240cf967a0ec435940cb94720d24512886b0f39031659c87e7167a1214477850f0a1204cc01a836904de27ec29e837f018a128c0b9808512ca) (q (ReplayFast.packedGroup 6 0x1a7c6ad8021166e00d459f8b391d660d542ef8f611dde375c3938cd916621a444518847007e3cb430a80e50d9e39a407a8f3f001a0bbc73f894d0b3e3aec0f787f7106e216c1cf88b7155a012201dc5f50bee0c3c34a401b814e004c000802f00763acc59b8dd712ba1e846a3869d132a063c34f8691108e011402085df1ab63364451803f0a060bbc59c8369167e3cb459880b101a60324138804b006a3d8477780431d662cdc01d8dd7005e029c009895d0f42351c34e8995031e1a7c00087df0d22211c02280410bbe356c66c88a3007e140c1778b3906d22cfc0618f2d1b5a2cc405880d3006a0d547b08a390bf6021c4eb8e7702f63e340728f3f129a3aec336801b0321010e73080f5101e3aec06585090a1e0d340628469053605d4168804280772cdc59c83690bc500be59b8659005e0a1c302402f8016029c59f8b390cb20da459b85a50162010401a80010fbe2cc47968cd9016a375c7778f8d0026001c57b8af317b60d542ef8f61004200bc01d865910e900ee59a8e5f0bf6217c06a86151cee121c79f859f03de18143e5869f0d22211c3c48eb30ede1b3c1778d5b1662177c13f85cf0fa604b40ce895703560aa44058e8b1a8e2284451851f007e20c2017c7cb0109000600580a70026017459b803b00da01d459a80451cc22cfc0208b311bae33141f080011476351c1f1869f0d22211c367836d00aa0764143804b08d20a6c5008419082a2adc2ef8f61005e02d44c7820d1ab607bc118803f1cd21c5c45e8e770bbe375c1f18d5b046200fc1f0869f0d22211c7308e690e2e3cb459a8cd91dde21646d684191f1a0d5473f88370412146427180771cc2177c6eb83e31ab608c401f8e6907c21a7c34888470e2e2cd420c8e7f106e08246d6804b1f1a2574242857f00d2087475882af1d76233c76a84d713b61fd423081c1017233a203bcf3f0a4a24847ac8f490da21c9477386411b2a207a017c00b014e2cdc009805d007601b403a88b31669000659b800b014e004c02e803b00da01d459a8419008a39840208dd7198a0f842ef895d01be356c6b188430d3e1a4442386cf1cee1e2445e8f8d082a2adc1aa8f611dde336403b8f2d0f92000401d8ab7014e004c4ae800b167e0104598805d166e01b403a82871cee01dc3e48f2d166a33647778419008a39846eb8cc507c2177c06f8d5b1ac6210c34f8691108e1b3c3c488bd1b5a012c1b68f8d06aa3d84362878505ba0f7401f8e69101e08240348f3f129a3af43fa84c71b2a207a000ceb111421464271802f0016029c59f80411662004c02e8b37007601b403a80b50162257406f8429166a012c1b68ab7006a15fc03e815b034200043d1853d111a08f2017cf3f0a4a24847ac8f490da21c947738ed51d760a3c017880e80fb1214515820d134e07bc37481d90c1a09d43e9802a80d302c459a836d006a12142bf84ed04de01a4041853d0a12143c10a84b9099a0be4406407780262cdc01d806d0016029c02e807511662cd203acab712ba28e413e883d10d61de40b0809d0cc61b2c3db85c310c901b659b805d050e1964302406583e2210a01dc041166e00d402e8287167e2cc40098b3906d2028c0328469147228ec0cc8a0100aa01dc14d8b35045a14f403680b1016a08f43e9898f041a04b410781ef10b600ec03a808906de038c10884e080db019451c8b35166e17cc59c40659cee3e340368e61166e2cd420c80a700822cc46eb801312ba028c06f8d5b19b236b403e80650fea0f842ef8d6310861a7c34888471d66351c118803f01ea011436782ef1cd239fc41b8ebb1daa147479683551ec208ac7598b3700da2cd420c8e610082177c00580a7167e2cc46eb83e10026257405180df1ab6358c421807d1a8e08c401f8e691cfe20dc75d869f0d22211c38b80450d9e0bbc6d68b390182336405a80b1006a3d8413780791b2a08f429e87d301760ad40f28eef0dbd01962ef806480fb3acc0368b35008a398400580a7167e01045988dd7198a0f842ef801312ba028c06f8d5b1ac6210c34f8691108e1b3c1778dad166e2ce41b4805d050e012c3628f2d0832030466c80b50162002401a83551ec219ac35b820d06663e347778e7703de1e2445080831e7e253475d880f005201f416e8ab31295020e59a804b04de1f4c046406d99b233141f080410bbe029c009895d0146037c6ad8d6310861a7c7598b371662375c7b080af1cee351c393823110420fe442387fb05de039c6d680b71f1a3cb47778b391bae0f842ef8d5b1ac6210c34f823110420fe44238eb3007e05ec72f8e69113e3aec76a89490e4a1b4428e821f06d219ec175808300d9039e75980a7167e0104598801312ba028c06f80af0e4e375c1f085df1ab6358c421869f1a8e08c441083f9108e1fec17780c100ba3bbc73b8cd916722cdc1aa8f6110f636541f3817b1b5a02ec0fe8ebb0dd2276c7c680e19e5a253479f857f11c1037e52b86c3145503463ee86b71171030602e8b39166e0a1c1b4838306b102de6ca80ba815f1f7435b808681472cdc02e82870cb2181203ecceb19d2249405b81d100e501760208b37006a004c00580a700ba3e341098415156e008459f8b311bae33141f0895d06aa177c7b08eef00fa26543d08d5b031e351c39382310d3e20841fc8847014602c45b580b519b210a400481a11082) (ReplayFast.packedGroup 6 0xb1c51c87df00ea025c2f5822f10d605e437b844480eb1b0c3ef87790fd2115411185e912d21c3c377816a80072cec59a8b29165e000c0708d950d6e351c7598e5f19860f8405e818d166a28e406a8d5b010e1a442808b2f0462177c03786cf05de3bbc59486871cee0d5459c8f611e5a33646d681e301ea032c2718dd700e9022672f8cc31ab62ca434381e31cd23d847598b391bae19546d6889f00fe3aec069808880eb397c6618d5b03c639a473f8eb316722cd403f80b71d7a034c068807481c32ca459a8b2f00062ce45948b3516622cf47968f410bbe330c1f08d95017a06347b08eb3165e397c35b86c31a8e063c6ad8cd90f1e1a4434380110a02078c777806f1cd203d4367871710de032c2718dad01c23aec3a58dd70381038606887250f3614a402e81ed00a20f7c7ac86ff1135000e2f287df1172111439d873d00061e04117825c810703443928b3d1e821494796808281bf28e4344802f04f21cf438540b799862ca441b8979016e0702044c0d1011103564ae80de81a713bc4bb40d185ea2272065c2f50a3102ee59a8b290ac21f942c680bb0941032659a893f12ce25a409f87811311031e14381c5166d0316594868719b2330c6cf8065081d030e59e8f3f06aa180200cccc319b202e44394017802e006416240c1966e121402c828503a502fe3c0892a817b063403440bb83b2022c46e8302815f330c5948cd9015d02e66618903165102de6758ce90e06191443140ad965a0d2c11b81d480f32cf479f8078803f007c056871480eb1c9403a40af8d0e080a055ca3b0d5e28aa053c3e1086d01f60d6869080eb01cc799805d00ea01f2041c4130105021e04383e281070ba404180a39ec20f7a048c2050121027659d896709e5026e11c808281333cb42ec408380aa020a03cc79b06aa01e2046cb3d026613b41d6840b024902263928857046614a426f40798a4a01e2043c5cd13b9021602881ec8107014410c4065817e1734032407980ba3d6403c821880fb3d640f6807987be014203bcf3300e101d61148f4a80e71b4429340718da23d2a036ced30a3501a629184f880bb3e3426c40559f1a1372028cf8d09b501361b9865906ad012e4d880bc805712140154047878e01ca022c0791659009e013834e80870344599404183622cb201dc11d165d00d610e8b2c805f1ffc346401b81322ca2009c7db1665001e1f1866080032cec000801b0b6e004c0058ab70fbe25740038b3506da2cdc00485e5005e00ec01a8041146e28c45008055093208340ec87f707d20f1449c868f098a0b2408980428083002c0538b3f0082004c00d8b31000e2cdc0008b35007628247968eef083201147308dd719b21f2c2ef8d5b1ac6210c34f8691108e1b3c73b8789117a00d475888a108521794025836d1f1a25741aa8f6109e2178c0588047156e25743e487df0e02179400485b70cd61adc19286670dba0f1c106873b04a605843fb86e10135011e6a388a3007e203c1958f3f090a09542bf807d0eae06844ed88350dd1010e3ac8572806b001c59a8b3708320114730800b014e2cfc0208b311bae33643e585df000200ec5048d5b1ac6210c34f8691108e1b3c009801b1cee1e2445e802f0bca0024138804b06da3bbc55b895d1ec21b1402180c3019201a479f803508d228ec51b8a311402015414d8171041a076417c82d70d4a0c643fb8917098a0d8c4a7814e806b375c66c87cb0bbe28246ad8d6310861a7c34888471cc239dc3c48f2d1b5a002c7c68ab712ba0d543e48785008e17944ae866b064a00d436e873b0aaa0582023cd47114600fc734880f0412253475e8855098e365440f4043966e001c4598b348077001c59a8b3704e219643024035956e1f242db87df0cd6199c38287aa805f002c00d8007166a029c59b842900021794009800904e20104025836d156e25740108213034200bc0038b35166e09c432c8604805f289414b820d08d228dc02a87f700a20a6c0ec818305ae15442fc87210c3e02ac2e084bb12d9001e00580a7167e004c00d80010fbe28e413e84290342021c32c8007045e041a00dc01b050e00bc59b80a716720da4759800100260d5402085df1ec23bbc6eb8cd90bca28243e58d5b1f1a2cc46d68d6310861a7c348876f108e00ec06380431cc21b143678f2d05de00d435b8d47114600fc07a880f1d763b544a4894d0a3a1c9410f8f3f0da201e433d820705d6365426585e6806b3acc59c80a7167e006c1438b3719b21f2c01780011bae01042ef8a091ab6358c421876f0d3e1a4442380431cc21b3c1778f2d166a10641b4803b018e1b140588dad1662004c7c685e51dde00d44ae83551ec208340f78e770f12228402e8b391e5a2cd475987d3045a09bc6ca80471e7e367c103804d12990176094820700ba1f2c6b188431b5a1ccc6da8d951b3d01764078ebb129a038479f8139011901366da87491d75010e000803b018600bc00d800b014e2ce42f2801300120da43ef895d147221ac43480870ef2068450787db0936171c2d58051089205a44eb804d0bca1f7c02189d700e2162c03940438c4623cc4a788f50592274437480f710f221dc3d5403b80360a1c59c8b3706d20e0c1ac401b814e000400d801312ba00bc59a8a39139600ec0058a251f1a01040ad85fb14aa39dc0268e5f0f42351c34e8995031e)))) (q (q (ReplayFast.packedGroup 6 0x17940e2804e80272cec59a8003165e2ca45998b2d167e2cc43ef87390bca163c0f7801f1d66330c1f08d5b010e1a7c0348e5f1bae0aac66c8687017209cc36782ef0bbe00fc07a88031cd2004c73b8e7f16522cd4599800f165e2cb40058b3d07de17947778f611e5a008400e8ab3155a238a00fc1c903962cb4242803500b2023c29e817307de18341288b3b03b2233c4a28150801f2ccc0078b3b16522cd41448b2e801f2ca45978b330fbe000c39c8b39167e2cd400f85130bca163c0f783370506375c7598e5f19860f8466c86870022004c3ff8803166236b45968d5b125a2e040e581c908fe177c0ac8065017201f46ca803f00de216c59d8f2d0ede21cc73480f50d9e017c17780cb1dde138c0178b3b165a05641d5815f0266193c33a8945019e003c128847702de05b40fb402f967a3cfc29280210a6a2f344a2839500b2139c1dc81cf090637043b584c7113e3aec06887250f363d6404d80c31e66034c0578d47038a099c05d4021965e2cd459d8a39167a275c0018b290fbe1ce402484b100e2022c2d58377128e24ec023401f96661ce40058b2d0d86229a00ecb391d660072001c003167d001e1f083e30d3e001c1fc884701ea228400f88aa800b36b466183e3165233643c780070009006659e8255090a1032006c5df1655000e59a8b2f005e006459980030a2a00340318060801b2cd45978019000614540308b351676159c59780190cd200341d58b3d13b2000c39f83a90041018e59d8b290ace19942b38b3b0cd21f7c28a864d0e7e28e4081863907a2027c39d87790f0215ea030c0a9014a113429a8593167a26b4598402189e22cc2006cb291666179459b8b35167628e4599800315ee2bcc59480190ace2cb45978669015202943ef851500c2276427f859309022ab43268833001a08bc09f85ab0ee600844304061965e006459d86690ace2cd44008eb314722ccc0018af715e62cb4594802f0f0e02a43ef8515167a193439f86390c1e27ac4f88dd70ef20d1c5988dad0aae018449d862d073100be0018079165e2ccc0058019165a2cd405480a5000614542b3802f07562cf4340806280f314544e6402f967619a44008b39005e2cc200cc019166d01c6008895e80332ccc59a8b29165e000c00c85e51662004428a8b3b1652098459e84f1049a27041d485670c6203542a48beb0ef5013e59487df166a230459580a1012e03a200ccb310006145459d80190ace25742ce4019966e2ca4597800316662cc404a85e5166a00bc57b8af317b6020c5948b2f00062ccc59880950bca2cd40178b3b14720a247968eef15ee2bcc5ed8f610fbe145472f8cc307c219346ca818d017a336406286870022006459a8b3b14722f6c59480110ffe01e4453401987f20e4c05b8b2d1ab6140449f8bb31276177c06380b91d66375c4eb83550532069442382531cee39a407a86cf0f1236b4248886f1cfe032c00c85ab106e138c75d80d10e4a01cc02e821900a20f7c7ac80711e66034c03f87f51a8e131c02784ab02461e9a063cb2f0006145404a8b3b0c9a2cc45998b290bca2cd40178a3915ee2bcc5ed87df0d0e004405b893f176624ec7598dd71b5a018445387ff00f1020e59d8a39167a275c59487df0022094c0a184910c62022c2d583771276011c596889510bd011e59d8a39167a275c006822f073a1fdc16486e9008e20cc2df40798e761cf41eb878100f101865948b2f166a2ccc59d82890bbe330c1f080030a2a365405e818d0c9a3cb47778af715e62f6c72f8d5b010e336405c80c50d22140403786cf05de069473480f50196006427180611d761d2c0e084c71a8e37046e183bd009e252c170868a80c32cec0308082816f2cd459d8a391652230431981430a9e282c08a89e913de198c0fc8860805f2cec51c8bdb16521f7c28a800b136a13c42618b2d0ace0ea459b80c7016a1e7c01780b6818f032459e89d710be295c158886b10d2031c1e587790b561f4407740c9870613c412a83b305da1c4c2e7835a816f217c59e409596522cd459c8b2f16622ccc001851516762adc4da85670bca2cec59487df167216dc49f8817087e16c43e880f080f32cec59a854f028620e44d740758b2e0252031ca0d016d0076065801c805f0e0c2d2825505d9000e59b802f167a2cd40018b3b107a2cbc55b8b3316521f7c49f85b71472127c4ae8011084100be5948b35165e2cc45998b3b00c6000c2f28429005d018e03a851304c1005659d883d156e2ca449f85b71472257413e89d7089e172433182f70aba155c00a8592805f2cd441e8ab7165224fc2db8a39005e03241c485a10cc6096c3c088eb08be155c12240059b6a0012017cb351652157406b8398803b138c75d807901a21c92001c01d1662000c2898b2f166a2ca41308b3d1676257451c8b330d1200bc031881081ab2ca44e084f10c622474210401d96522cbc59a800316762ccc598851304c200442f28a39167a257414180d516662ca4596800d045e2cec3ef8163167a002c0048289147225744a3893b0f220af42c282c9003a1ba4419829703421de450885ab0a8a037424881350c2a109c0ce40d58c621084278891c816f2cec59e895d0b2604142d9400380062cca04bc7810b56046a03ac00b01be2cb2001cb29166a2cbc03a8b29166a2cbc0018289167501d65968b3b0d86) (q (ReplayFast.packedGroup 6 0x164c59d8f2d1a8e001473085030d8e001c79f88c900d500d659485e5001e26540ca87b880472ccc59b800b165a1b0c59487df001e000c3f785e5118e27f439880131672090c1b985b70fa2008a012cb31047e049c04881fa8023003c0088024805f295c4ae80aa804b2cec55b818880472cec4ae805a803f012408b805e80372ca408787ba802f05cc198401384e2262a007cb3f001e144c0078b3d00362ccc5988013165e1a6c00b8b3680372cf40078b2f16661d040334013967e003c2898b3316722cf459f800f0756000c59b834300f22cb2007c00f00261b0c5994013965e2cfc594800f002614543f7401380262ca459f8b31001e15a459e84bd165e13b4001833111522cec1d985351666229c2f287df166e09c41c18637003e1cc432e835b028a008c59c83730ef20a542db87d1106a0b542e283c4800f242c00384e3091e1c943cd852900ba0864028806300ca10ac2ec81c10d3226041568ece80332cdc23982d30595004e59d8b2f001e330c1f08b290d0e3364010869f0d2201a47a08003166e39dc20c801316723ac43c384151cc214042828eef00322ccc3ff85e50d861f7c2b183d71bae229c42387891142013c012800308323ac459487871cc2330c1f0868719b2008434f86911bae211c3c488a10bca1ffc59c8ab70b6e1054138889d10320e0c2f6835b000a0dcc6a3802f003622d411340258e4a0094119852500ba0864028805700c500960018b3704e22cf45948f511ea617842c189f5073a0e0c16a88ba8033004c59c8b2f001e2ca4595801d14761abc3f5866b08ca1c243868b330ffe179421483a3004a170431384bb076a16444d589430031009659587eb16722adc080401992a22d2a009c003166e2cbc0078b2916661ffc2f286c30fbe158c398401196521fac2ad400f96762cb40078b2f00162cca007cb2916622cfc5998b2f0fbe004439c81c90396004c0078011165e2ccc00b8b36801f2ce42db83d51656003c59b401780062cc459f827716522cb43ef8013039607242f28b3d026601fc047851500b200940eb4011806a07bc6618b290d0e336401083e11bae1dbc34f8691108e2cb46d68d5b017201f402085df00f6140c5998b2f0fbe17947778b3f1e82000c59b8e770832224400b85150ac61adc6a381c110360b7c0378003166e10645988cc319b22ca43438b2d1b5a356c05c807d1bae01042ef807b07c2008434f8691108e39dc4488b33167e179401a81ef165e1f7c00b85630d6e351c0e0881b05be163c39e86cd07462cf428a80450a12085c10a876f0a063bbc09984ed1e823cb40088365079221141bf82d1067e014c1cb401180aa3acc20a8ab70092138c292805d03da0144031879b0e4a034402188550dfe006400886b5102d01be59c8eb10f0e105440c88550092227427787250d3201ba02ac2df103201c40688054802f330c66c8b290d0e2cb46d68d5b017201f46eb80410bbe01ec1f080210d3e1a444238e771122000c59b8419006a07bc3b7850316662cbc3ef85e51dde3d0459e801700061cc459b401796723ac43c384150b6e22840188e610bda206444e87250466015c294805d043201440318f511ea6178400b89f500720e7202bc79b1e59005e0018b3704e2160c1c18016806b2cf459f8b3109da2cb4099836f03f6010459b8485006a016402b808d04ae05ca020cb3316522cbc3ef85e5003a01040f7858f0ef22cac3358a3b166e021459c8ab70139010659f8b3d165a2cc4276813306de07ec5978b2916562ccc51d86b70fbe19ac2de801d166e010428a8083167216dc55b87cf0786091417f868a8083000c59b8271165628ec59986b716522cbc3ef866b0b7a119400e85e5165a2cf414b820d12ce200c3fb8a2b024205fc53183d900820e0c16240859652179459586b70fbe158c00183830d2d020e3988002804b00941c5407f8fbe07240e586b90026003c595406f846601ba03ec021033501e659e8b3f07560cc4597873900cd01c617a803080db0344036405589c61c9402a406f90ae14a402e81ed00a20264032406d8da6018a02ac79b00e60154031808480cf2ca459986c3114d01967ad80a280ab3d6402a40639eb2028a030ce6b0e2d01767b0805c80bf142c036404f917a1462024c50b0a31011e2678ebc808720dc75e402b80562cb201bcb39156e1f1a017cb29167216dc1c6801b0f19007659587eb003900b659b827104aa0e0c37f802d0ced008603280a6803f09541c18510803b1aec38e400380062cda009c1ef0bca06fa007cb2d167a019c0474003966a003c59d883d165e2adc0098b33080a2ca43ef85b7127e000c39c849f01fa059c23e4013965e2ccc0058b2d1652000c39c86c3114d003e5948b2f0026000c00788c70e722502007c013165e000c39c88c7001e010c595400f965a177c59480030e722ccc59787df0026231c598801d19860f846ad80870d3e01a472f8dd705562cd40078eb31672336405c8687007e09cc77780f50d9e0bbc0658021167e007c79f8b3b00062cbc59687391b2a010c6a385df06aa39dc0444021965a2cf401a8059167e033c29e401f839607242e784b5165a121401a80590a7a09441128b3b119e076451c895d006d00762f2854480272ccc00986c316522cbc3ef80030e72106a009cb33165e000c5948b3f00262cc40e581c90b9e) (ReplayFast.packedGroup 5 0x2ca42f2800f16662ca401488c7167625741aa8f2d0012375c77783e1000600145958d450512007435b866b1476246401788df07c639843ce8d5b166e39dc409876f02121b7411884190a0a211c0258eb30f123cfc02a803b0bd900160018b370832003c5998b29000a00a44638b3b06aa3cb4284801b166200246eb8eef19860f8466c8687131e00846ad88130ede02e400688470a06004435b86c90046018473b881b05be0bd402784e3002a0114242826f04e20e0c2f980c104aa00b429e8019056a0c8c09e80331251005679f80550a4a3acc02e801503da398442a8051008e01b2008cdd719860f8466c8b290d0e008440988470ede2ccc01488c7131e356c05c801b001a140c0018b370832003c3ef8b3b12ba0d5479680091dde22e4433820d0e761cf40f78e77112200d473085ed05be0044001827100521424287801b16620024137813309da23441b78025010200c401540119e7e0154759801f09c6149402e81ed00a2018c3cd872501a2010c42a80230cd628ec0088705076900d651c80be8063024c3e94029966e0024398800280372cb45998b290006002459b85e5131e231c398400996522ccc00d85eb0012231c6618dd7166e3bbc66c86870d822cb46ad80b9001a2ca459987df167217ac01a8687080a39840018419000a003c20a8eb119862cec796835512ba2adc00e8029129600da014c3e100520aac0108813108e1b3c07a803109c6356c5968dad1662351c011898110322274392807300ba07b402880630f3601dc79f8699008a13bc1058d950f2500d659485510fd9001e59c803517e6001a004cb331672006c59485eb00062cdc002800917e6001c39680128013006c5948b33000a2ce42f58003166e00d43968012800f2ce459d8ab7001e25740048b290b6e1f7c21f87d10b0e0b9400382530c5a016c2a481c311261a3a01bc00f1652155448887e2806b003c59d895d00122ca459c85b70fbe10fc3e8858705ca0e44316805b121a1a3a014cd950179008e6d68b2b1a8e177c0e0400d804236b45988029001a00fa00dcb291666001459c8b3b0f9e2ce459d8ab7001e10a41898b290bca00242db87df048a04fc17f801b106a250c390849504a6096c12c803901b2036c1ce80cd11f5006e59485e5167216dc3ef800f156e00dc4f6801a800f2ce455b803c800b2cfc599800b165a1b0c5948005118e1fba002cb3300162cb40118b31006a2bcc57b8b290006179459b8731167216dc3ef801306e61f446eb8cc3014e0f84409884709e23ac43b78dad04e219741c18eef0d86003c52b8d591d8e336434387ff083615a412180ad0a761ee41e783a90202))) (q (ReplayFast.packedGroup 4 0x159c0058712801f003c008c513000e181c59b4005800a231c302400f8002003c596400380062cb40008b2e80072cdc52b800300262cea001cb2f16661b0c59b8003000a0044302897312e2231c4034013930e2cca008c0050c0a231c2198b32801f2ccc361898f0be217bc001800916760b1c55b83a310ba201a004c009165a00045974009966e2cfc0078011000a02c4004886d03922cc2008c009167200141b485a5166d003e0048b39000a0da40088b3f0012001405880b30026001459980090d86003c59d885f10562cda009c017167900462d28b3680132cbc4638b330d86002405a83f080132cec599800f118e1b0c163800912d2201a004cb3b1672003c46383af000a0a1c004400f80062cba006c0270afe001a001c00d000500261108b368003000c0008b32800f2cbc001cb371666001459f8513000600245948007000a2cfc3bb8002800f2ce42f280070e5a004a006cb35166e00344638874801b2ccc0008b2d166a1b0c1f880b51165002e03a8b390b6a243c1e24009967e000c0028b370eee2ce428980130e5a09ec1c183510012003c5948b2f0b6e2ccc3ef87d10016159c12189ff00b5002e5978b3300162cb4002851316521f7c29d86c308350026599800900162cba004cb3316522cbc59685e5131d00165978b3f1666) (q (ReplayFast.packedGroup 1 0x4596898f016a22ca001cb3b166e0e0c0088b3500062cf412a8009107a28e40038b2f156e2cc400788c7000a20ac13f8285001a186c0b9804d0fce) (ReplayFast.packedGroup 0 0xb3f165e004459b800304e2001459b80070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4080004004000004000008000000000000010088400000410000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4080004004000004000008000000000000010088400000410000040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4080004004000004000008000000000000010088400000410000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 58, 82, 87, 91, 100, 159, 182, 206, 218, 235, 242] 0x4080004004000004000008000000000000010088400000410000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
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
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe37c6789f)) (.fork (leaf 0x104a07) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1de39c5786f)) (.fork (leaf 0x1be27c4d897) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xd9dac248)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x125643484))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xbbd702de)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023fc7e881)) (.fork (leaf 0x1622a452889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x12c828)) (leaf 0x1ea354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d2394628a5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1de39c678c7)) (.fork (leaf 0x17a2ec5589b) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x15629451883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x128820)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22844c889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xcad8e240)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x12222408809)) (.fork (leaf 0x1de2fc5788f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1005f93f0)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 3 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d6394718c3)) (.fork (leaf 0x19226444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4e821) (leaf 0x145683286))) (.fork (.fork (leaf 0xd219422825) (leaf 0xdf5b736c)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc357f2fc)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x6604c)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0xfb5ef25c)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19e27c4780f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb2d5e2ba)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1101f7)) (.fork (leaf 0x1171a5) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xeb5cf252)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ba2744a81d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd259d338)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x15a29416825)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x106605262)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 13 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023846c8a1)) (.fork (leaf 0x18622c41803) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14267d284))) (.fork (.fork (leaf 0xda19431845) (leaf 0xdcdb224a)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xbfd782ee)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x12d8aa)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e2444788b) (leaf 0x1378be))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1d239c728e3)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xe7dc8250)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1762744d88b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xced96242)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x420740c815)) (.fork (leaf 0x1622bc56831) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x1035ff260)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 12 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 15 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 8 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e639c718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722d454839) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f821) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12789e)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d638c658ab)) (.fork (leaf 0x13225c4a889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xc758723e)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2402803004003004)) (.fork (leaf 0x15a2944682d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x12f8ae)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16224446889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb6d66234)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xeedd63aa)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14227c4d897) (leaf 0x13be704de))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xd5da4346)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x20230440841)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1021e434859) (leaf 0x10960b414)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 10 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023846f8a1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023c440871)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023c4768d1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe619431843) (leaf 0xdbdb024a)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x13b846))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbdd742e6)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023f460881)) (.fork (leaf 0x1d22e454889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xf4de2258)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da39462865)) (.fork (leaf 0x10e18d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1de3ac678cb)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xe65c5388)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13e2744d88b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x121892)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x1025fd260)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 3 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 15 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19623445883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f891) (leaf 0x146685286))) (.fork (.fork (leaf 0xea19422825) (leaf 0xe05b9370)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11f80e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x73066)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xfc5f13e0)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239c638a7)) (.fork (leaf 0x12223c46889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb4d62234)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023e4748d9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1478de))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xed5d3254)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd45a1246)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2d452895) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x106a0b) (leaf 0x132834)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 13 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e639c728e3)) (.fork (leaf 0x13224444809) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa213425845) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4e899) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12681c)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e23a472869)) (.fork (leaf 0x13e2644b893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11e80c)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x5702e)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xf8dea25a)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15e27c4788b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb0d5a2b2)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10f1a5) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xe95cb252)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17626c4581b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd0d9a244)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e22c457891) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x1318b2)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da39471865)) (.fork (leaf 0x19a2744688b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ba354668c5)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822844e891) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe35bf24e)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422644a889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x120810)) (leaf 0x1111c5))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc4782f) (leaf 0x14c868))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xff5f725e)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a22c448889) (leaf 0x13a844))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb8d6a236)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x2023f4768bd)) (.fork (leaf 0x15229c52889) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xf0dda256)) (leaf 0x1b235469855)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1de3ac678af)) (.fork (leaf 0x17e2844f897) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd7da8248)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x10a60d418)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 7 0 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 18 4 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(prev h 25 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x116a2b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x20238440861)) (.fork (leaf 0x16e29c4b837) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023c4778e9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12589a)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2644a893) (leaf 0x126645274))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xbcd722e2)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023fc70881)) (.fork (leaf 0x1d22a452889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xf3de0258)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3b472865)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1a233c668cb)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1111f5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe5dc4250)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xcbd9031e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x15222414809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1308b0)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 3 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 19 3 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e6394718c3)) (.fork (leaf 0x11e23445883) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f22e45b899) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844f899) (leaf 0x145e84286))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xdfdb836e)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xc4581300)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x6d05a)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0xfbdf025c)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x11018f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x102151) (leaf 0x11a804)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x12a8a4)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1181ed)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x123816)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x620bc1682b)) (.fork (leaf 0x1722d452895) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x107607262)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 13 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 21 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18624c41803) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3345688d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e638c69873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xea19431825) (leaf 0xdd5b324a)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d239c54869)) (.fork (leaf 0x16a2744a815) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc0d7a2f2)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x4e01c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0xf7de825a)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e27c4888f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de3ac738e3)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d452825) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x129822)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17627c4d893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x122814)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x13a2540e815)) (.fork (leaf 0x1622bc54831) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x103e00260)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x114621440))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1722d44c839) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x148689510))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe2dbe24e)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1722644b889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xc7d8830e)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1da2b44682d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0xfedf625e)) (leaf 0x1ee37c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16228448889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb7d68236)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023f47a8ed)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x148860))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x12b8a6)) (leaf 0x3a43c86d0d61a630849052)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1be2844f89b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x124818)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xda19426845)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x109e0c416)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846e8d1)) (.fork (leaf 0x12622c41803) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xdc5b124a)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2744c895) (leaf 0x128649276))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11d88a)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xf5de4258)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x11218d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3cc6a8d3)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xe6dc638a)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13e2744d81b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcdd94242)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0xda1341680d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x102dfe260)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 15 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d639c718a3)) (.fork (leaf 0x19626c45883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1da394568a5)) (.fork (leaf 0x1822e45a839) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c48821) (leaf 0x144858))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xe0dba372)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc658523e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2b45288d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0xfcdf23e2)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1a224447889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb5d64234)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xee5d5254)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e23bc678af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd55a3246)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x150870))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x108e0a264)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 21 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce394718a3)) (.fork (leaf 0x19224444809) (leaf 0x110619430))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844f89d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xdedb624c)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23a472869)) (.fork (leaf 0x16e27c4c897) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc2d7e23c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x5b036)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12e8ac)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d239c718c7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x138840))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb1d5c2b6)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1131a5) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xea5cd252)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744681d) (leaf 0x140850))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd1d9c244)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x1422741081d)) (.fork (leaf 0x1e22c457831) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x105e04262)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 13 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 9 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x15a2744888d) (leaf 0x115623444))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1141b9) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227448821) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe3dc037e)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b22644a889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xc9d8c240)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xffdf825e)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a625c49883) (leaf 0x124e42274))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xb9d6c236)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1722a453889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xf1ddc256)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1de39c678af)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xd8daa248)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xba16c2684b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x10ae0e41a)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(bitC h 27 1 3 (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 14 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 18 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 25 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2dc53897) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x114a27)) (.fork (leaf 0x1be27c4d88f) (leaf 0x142854))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12581a)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2644a893) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xbc5712e0)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023fc78881)) (.fork (leaf 0x1722a452889) (leaf 0x149862))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12c8a8)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d239452865)) (.fork (leaf 0x19a2744680d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2ec5589b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1c629c51883) (leaf 0x1458da))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1288a0)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b22e44c889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xcb58f240)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1322240c809)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x130830)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 3 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d6394718a3)) (.fork (leaf 0x1922a444809) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722dc54839) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844f899) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xdfdb824c)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1de3b47586b)) (.fork (leaf 0x16e27c4b893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc3d802fe)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x6a054)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf61d439833) (leaf 0xfb5ef3dc)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xb355f2bc)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x112a23)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x12a824)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1161ed)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd2d9e33a)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14f86e))) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x106e06262)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 13 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(prev h 21 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x202384688a1)) (.fork (leaf 0x14624c41803) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xdcdb2362)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc05792f0)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x87)) (.fork (leaf 0x1762b45588b) (leaf 0x14a864))) (.fork (.fork (leaf 0x10a16f) (leaf 0xf75e725a)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e2444788b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1da3ac728e3)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xe7dc838e)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1762744d81b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xcf597242)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xba1540e815)) (.fork (leaf 0x1822c4578a9) (leaf 0x168eca592))) (.fork (.fork (leaf 0xf21d432855) (leaf 0x1035ff3fc)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 20 3 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e639c718a3)) (.fork (leaf 0x13a2444688b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1f22e45a899) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e899) (leaf 0x148689288))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe25bd24e)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d638c5586b)) (.fork (leaf 0x1422644b889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xc758730c)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2f45682d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0xfe5f525e)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a224446889) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11b806)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x110a1f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x12b826)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4d88f) (leaf 0x141852))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd65a5348)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xba15426845)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x109e0c264)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846e8d9)) (.fork (leaf 0x2022043f861) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023e440879)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe619431823) (leaf 0xdbdb035e)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11d80a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023c460881)) (.fork (leaf 0x1762bc568ab) (leaf 0x159eac556))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xf55e3258)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1da39452865)) (.fork (leaf 0x10f18d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1b235c6a8d3)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xe6dc6250)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xcd593242)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xba1340e80d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14d86a))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x1025fd3f8)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 8 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d639c718c3)) (.fork (leaf 0x15623c45883) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822e45a899) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f891) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xe0dba24c)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16e27c4b817) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11f88e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x79072)) (.fork (leaf 0x1da2b45582d) (leaf 0x160eba296))) (.fork (.fork (leaf 0xf61dc39863) (leaf 0xfcdf225c)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x14224447889) (leaf 0x139842))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb5563234)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xeddd4254)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd4da2246)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x1328b4)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(inc h 21 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x15224444809) (leaf 0x110619268))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc5a839) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4e891) (leaf 0x144681286))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12689c)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16e2644b893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11e88c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x5a034)) (.fork (leaf 0x1762bc5588b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1021c436869) (leaf 0xf95eb25a)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb155b2b4)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1111a5) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xe9dcc252)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422744d895) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xd159b244)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc48831) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x105603262)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca38c52865)) (.fork (leaf 0x19a2b44688b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1da394668c5)) (.fork (leaf 0x1101b9) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xe3dc024e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1722644a889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x120890)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x12620c09803)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xff5f73ec)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a625449883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb956b236)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622a453889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xf15db256)) (leaf 0x1ba354698c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17e2844f88f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd85a9248)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2e45b897) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x10ae0e264)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 14 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 18 5 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021fc3785f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613425843) (leaf 0xea1cc32863)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be2fc4f897) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdb5af24a)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744a893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbd5732e4)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023fc60881)) (.fork (leaf 0x1d22c454889) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xf45e1258)) (leaf 0x1ea35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da394628a5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1da3ac668cb)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe65c5250)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13e2744d893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x121812)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x101dfc260)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 3 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 19 4 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e6394718a3)) (.fork (leaf 0x13623445883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722dc4c839) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4c821) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe05b924c)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc4d82302)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x72064)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14b866))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0xfbdf03de)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x11318f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x109151) (leaf 0xb4561234)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xecdd2254)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x123896)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x101147) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x10760740c)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 13 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 21 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(prev h 24 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d639c728e3)) (.fork (leaf 0x18628c41803) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc5a899) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xdd5b3364)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc157b2f4)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x4f01e)) (.fork (leaf 0x1762bc558a3) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xf85e925a)) (leaf 0x1ea3746a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee3cc738e3)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14685c))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1298a2)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3ac6686d)) (.fork (leaf 0x17627c4d88b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x122894)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xee15c1b817)) (.fork (leaf 0x1822c457891) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x103e003fe)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1f22e45a839) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe2dbe37a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b22644b889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xc8589310)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0xfedf63ea)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a228448889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb8569236)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023f4768dd)) (.fork (leaf 0x1101a7) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xf05d9256)) (leaf 0x10d1d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14227c4b88f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x124898)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xea1942a845)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x151872))) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x10a60d264)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 6 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 18 3 (by decide))⟩,(bitC h 40 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846c8d1)) (.fork (leaf 0x14622c41803) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdc5b1360)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xbf57723a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x85)) (.fork (leaf 0x1762b4558a3) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12d82a)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x11518d) (leaf 0x13783e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3cc6b8d3)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xe75c738c)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1762744d893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xce595242)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xde13c1780f)) (.fork (leaf 0x1622bc56891) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x102dfe3fa)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 12 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d639c71863)) (.fork (leaf 0x1962ac45883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f821) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x12781e)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x114197) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc6d8623e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x12f82e)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ee39c638a7)) (.fork (leaf 0x14224446889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xb6565234)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xee5d53a8)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd5da4246)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x10960b264)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15226444809) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822e45b899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f89d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xdf5b724c)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1d239464869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc357f23c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x5d03a)) (.fork (leaf 0x1762bc5582b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0xfadee25c)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d239c718a7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb255d2b8)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x1161a5) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xeadce252)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1da3946686d)) (.fork (leaf 0x13a2544681d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd1d9c336)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xda19416825)) (.fork (leaf 0x1622b448831) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x105e04406)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 13 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3a472865)) (.fork (leaf 0x19a2744888d) (leaf 0x13683c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1be35c678c7)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3945a875)) (.fork (leaf 0x14e29451883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xe45c124e)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1722844c889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xca58d240)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x18620c21803)) (.fork (leaf 0x17e2bc5382f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xffdf83ee)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a626c49883) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xba56d236)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22a453889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xf25dd256)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xd95ab248)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1722dc53837) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x102a03) (leaf 0x133836)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 14 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 18 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(pinD h 26 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x43215dc30f061a042a15ac9a30f4e28f43d442b18f46268a157cdb9110e36ea155c5c51331068e60a81a3182d0a96121887a853b382c1f38e0c846b380c7028235125e268a14bc65f0c8d0a0e3ea87d102210a064d486bf047a222444689b684ff08cc48b427d905a20ac086426d97922f72135c51d0a3e090a134c875148221e2132cded025237ba12bcd2d052e34ba12acdb91b76224c44a811084a333fc68a424f9aea049c6bb42479c1e091a126c60f133909264d486c301b60902095c12b1c31091e0958e16846f08dc4d14245910221fc4db4243929a251c4db424190ee26a211fc94d0cf625fa11ec9a910e6295c43b423b898e120211cc54f022108de13a89f704ed08d670183d71c0904ae709812b1c2908ce3b98232845f08bc4ca42338ee204320acc159133108c606080cb022108be2728a2509c508ae36489a8833730540cd8c1684530efc4d5406f80de125c4d14227933215ac2e24225822e152c2c8854484470a54148810e82a7054c4cc42218e76290439f421b925a24c41384217906220cc08642158dde23c439b421389d22652108c4ed132901ae03585ec841f26741f1807d031d08161f183ba84071d9c3b5810c83ff01a406341fb934a08220fcce351c8906060c08c7683ef060463a41f5830231ca0f9c18118e107c60c08c6e826304c45c641ef82622e2a0f6c131171107ae0988b8683cf04c45c2414382862dfa0f2c14316f9078e0a18b7a83bf050c5bc41dd82862dda0a3c14716c1076e0a38b5e83b3051c5ae41cd828e2d6a0e5c14716b1071e0058b50838b05ec57f41c382f62bf20e0c17b15f506fe0bd8af8837b052c56e415582aa2b320ddc155159505be0b78abe82fb05bc55e4145955e05f40a28aa0837305f454e41b7931e155a0dac98f088d06ce4c881e480e32634038404b9322012a0cfc2db134906260ec86b5134d061e3638870830b32243648c8a830331ac0008c6c82e301a4032415195aa2b5c0a7c495133501fe255807f1339051e5aa811716ad050e5b98b75021304242b889a882132664084899d0ae626a2099cb6313c22d92098cb81024a2e0a097c4d3133d02be5a18b411632277458d400b80162cbc59f400b830202bc0bd8b0102f22bcc0b88ae302aa2b4c09981310286051c0a7812f0016390c7208a628017002c538412f825e29fa0a7c14f1511051e0a38a968287050c553413182622ada099c151158902be0bd8179029605540b78b15162e2c1457f8aef15e22b9c56f8acd157e06140a28133153e2a8454d8a8f015e2a320c2caaf09fe2aaa0c0c17b02f2052c5958b2d16322c6c0bf8b1115fe2bc456e8ad513aa2b5a0bfcb1b16322c0c4ed8b0482fb05f45458113151905f60998a8e82f72bd40918af682f3052c0b88ae0829705e40bd814b028a04cc5588ab315562a7c5508a9b151e02b4546417b82de2b020bcc155159d05c60b8816f02a22b0a0b8c15515a105be55c800315750556563811515910546098814b156904c60a181311549050e0a381431529051e0a78147150d053e0a781511c8238fc5304151801629ba0a7c12f14f9052e0988145154504c60a181311525050e0a381431509051e0a3814b1c7e38f452f414b801629b20a3c12f14f505160988133152104c60a181311505050e0a181451c7a38ec52e4145801629aa0a1c12f14f104ce0988a810266050c71c8e3714b1050e0058a66826704bc53a4131826204cc71d8e3914b504ce0058a68826329dc097c99114e5002e4c68a6480130024507800a825b0024506800a82570024505800a82530024504800a824f0024502800a800f00244f8800a800b00144e38006824b00144e28006824700144e18006800700144e08006800300044df8002822f00044de8002822b00044dd8002822700044dc80028223264c4c789b2821f26444c689b0821b263c4c989ae821726344c889ac8207002c4c58008820325dc00540ff92ea002a07cc967001503c6484800a81df241c00540ed901e002a075c80d001503a636d800681cf1b4c00340e58da2001a071c69700050376349800281b71a4400140d78d1e000a06ac683001503462c48006819f161400340cb8b06001a062c57d000d030e2a08002818312fc00340bd8976001a05dc4b5000d02e623f8002816f11bc00340b588da001a059c42b000502be2138002815b109400140ab800e108c00240a9800e108400240a7800e107c00240a5800e107400240a3800e106c00240a1800e1064002409f8006105c00040938006105400040918006104c000408f80061044000408d8006103c000408b800610340004089880e0022043c405001102161cc8008810707ec002408183f2001203cc1f7000901d60fa800480c707c4002406183de001202fc1ed000901760f5800480b306f400040578366002202ac1170009014e089800480a3043c002404f821a0012024c0f10001011e0748000808b039c00040418126001201dc091000900d6047800480670234002403181160012017c089000900b6043800480570214002402981060012013c0810009009602e800080470164002402180ae001200fc025000100760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080170005003e000801300050036000800f0005) (q (ReplayFast.packedGroup 6 0x8d219ecdfd06790f1e6fd833c84cb375c13243c39baa0992181cdd306050c466e8830285f3373417c41f79aca07da0facd6303e9093e6b0824f062235ba127c24f1af90c7e6658315830a32da0f6cc8703d907ae64281ea83c7320c0f1431398fe077a0c2c00706260c5463e818519190c5618a8c9a86270c4c6544181989a06020e6cc4b039906fe62481be83e331140dd4007877e07c40038c43063e314a003c00718c10efe61683bd98320eee60183b397da0ec65ed831b978e0c1e5d981e783962e7a0eecb4702f9072e186830703ce07745b38b4503950c1e1838b92861b2ccc166cb071639054654d815083f32a640a841c583f207141868e2a838b071471941f983f20b341868e28859b0714718426584ca37ac1668de084cb09946fa4303860637a41668dde860709946f942f985f2379c1668ddc85f309946f841f783ee0c446b941f7849e36020fac1f5062235c20fac24f1afd07ce0f983111ad907ce1278d7a83db07b40f98185192907ce18a8ca283db0c4c65841eb83d607b40c28c9283db0c5465041eb862632ba0f1c1e303d6061464841eb862a327a0f1c3131959077e0ef81e3030a323a0f1c3151939077e1898caa830306040ef831f18b5077e0038c68839b07dc0e6831f18b107360038c66837f07d40df831f18ad06fe0038c64837707cc0dd831f18a906ee0038c62837306e40f6816f16d6078a0dcc307172d05f60be81eb03be07345b4417d860e2e520a8c1bf060605440dd817d03720c6a10fc5551335067e6ac819f1aad032630986170c32185417b86bf0222115439d82f505f1031e4d08995007e0324063821f13a20b3a1d7c115090a120216bc11505ad0eb608a84c705ad019608a807d00c90eae09387d7102908fe08a806900c90026004823e875300cc0138286874f00a401d8286873f26542738a1b04210e764cd85f5143a17ca1cdc3bf13550256091809487330eec4d543978c1a26721cac5f113350e3e2f7899a871b17d44cd438b8c162672138c27113450e26000869a825304a4486438790a2269a1c1c87b13510e0643889a886f721e44d4412d825a100a161c2c313490de6272899486ef139c4ca43758c96267a1b9c647133d0dbe08489930ae90cce19989a681e7045c079427384e6268a13ac275134509e613c89a284ef09dc4d1436d822a01921b5c0c713290da60648994819b03344ca4367843e26820fec00503f90ce619c89a686630cc44d34337866e269a08cc1250231016e001805a86cb045c2a24193832626720cac195133906460c8899c832f065c4ce436390aa269a1b0c857134d0d7e096897a86bb24744d5435b801225fa1acc91713550d56326899e86a717b44cd4351909a269a1a7c91b13550d3648c89aa86970ef44d54349822a12020ecc64f133d0706322899e82df07640e08b4b169a02bc0b781c116962d045a1852082df26545978b35163e05bc149cb03160a026e04d89a483832cbc0e042839a5a0a0c697428f8512088c149828f02d205ac4da4343932a19642498212867f2664082815b02b109ee111827a86370c6c55641c183822ce211ac2351c110cf611a8e0682a3054456c430386062ba219dc99b09220cd64cd86170be10cae47488c101e21cf2193cde311ea3792129ccdd04a6337a192cc150c36305a191cd2d0f9634ba190c005021d0c7e6288147189d0c766118c25182a305c60489ef18010bbe303899c838f0e7c14241c38cf219120dec8cf05dd05fe4d1822302f7268c168827882af055c4cc4179858627f20a5c8f9057e22da0a3c99f0cf9050e2d285a70219044e0898430826716842cc810c8263266c2fa8a2f0be101662a685ec8093012402c810a813b0a4c14789b4801704cc18e8131028605545b88147038606f4005814b02f205ec5a88b5302fe071c5828b0316862d0456a8ad7013a136c4ca41c795ba2bc40e38b0516862b9c27841c795fe2bb457e8b13164e2cbc59d41bd837a2c340e380af1645070e0e380af03862c9c59e800b16a50c761838b9a82672eb45d5831d02662e7218ec15516da07940f781db860e2e620aac1db063a070459e815503862ca218ecb4f03822cbc59c41c182aa2c94591817f02df05145844155828a06f4587414583820c7418f815502de0c6c0a2431f82a22b6a18ec30315d50c6e55484611555001e62e800718bd0c5664b800519310c4e4d08ca7041a2692188cd67100635a2166c9a11bb20e146ed4235846a38141638e02846b269c11a8e05059a380a11ac23513550c36712812d1c4d071671680091c5d070e0de8b13038a0c0c0bc8aee837b070c186815103790c361818aec82a32b544cd8ad702a201bc4ca4307971e267c2d48b90830b06144d4418f831e2672182c5530bd90c0e572807f15cd0c0666b8ceb19da337466f8cd11406332217fc11105fb048c08742f98eb226da17bc7370e82115417a81110ea226da17ac74f05d10bbe45f8a4911710bae2f9899a85d31d5408842e1919e22f216dc9a701d2039c42842d78ede1224240425f84be268211dc48f022a1dbc24c823a85a717ac4cd42cf84c20964087422f80f6043a080c9950cd60404117419983322672166c3d1058e269a165c3c113550b264d5894f1052245a030c28500c20a22163c93f13350b1628d81108583196432e8995007e032215fc6eb0dda) (ReplayFast.packedGroup 6 0x2e7423b816f17722f3222ec1f9033e12c4232440783f211721e6c19f080d07ce258819f03e50be60fc82f8849f067c127431b864e0f320f8c46703e1078e23381e282a30c9c0a8831b186907ae23381ea87d3119c1f441b9864e06e2270c32702dd05561938154830b0c9c23381510309001e0a8832708ce001a1d9c32702a20eca183c32702a20c1a0ddc151064e119c0dd8cf68397054419381ca89bf0544193831b185d0776193815103b902be1938151015d079e193815103ce302a1edc00b07b50f0e0fc83c2846b07e411a43c983f20f22181c1f906050c460fc8310881712c42054409896210220fac19f03e907de0cf8d5503ed13762588d8c89b712c46c744d1899e134408644d99346075416882708387070c4cf44d3863a2fa45f944cd918a232c4db44c98c6a18c408844c79352044421c86bf048113163b6876f0219130e4d18223046d130666e82ff19bd0a8e22f88fd0e6d0a6e14d82a3136901be037899a897f081c105810a872f26744a8856f072d05e60bc89a4897b2d0c2908b4085272c0c5828293099a26520bec9a31a0a095c0be44bb903210e41b144b99b8637141578da91b5912b66dc84ad1b7512060fc8db3090210441e48311096f04ac1e38247095d12d60a188b68967221c4d443d9934a0822005c32707b2002c23b8bae801706e400544b19b06110c6c2432796c60c9c5b180fd16c90c9e4d3821f16c907e619389a882a326840fc804302a1119e23389a0833f067c4d042e785ce2652257ce23038912b6450889f0221011e0ad8046895711e4222810e894f2544414891e892f125c1bd4225821a09f42b68224829f053c24982768943147428f89b6893f053c2498236887b266c30a843c81970d4c065839485cf127c17389a0893f1fc44d1449d8d86043224bc0e5070112562928523136d123e67d84659a2634942324077933a2544225406780ee019a242cdb308221174240cdc51b4e36b223fc69f071111f6130836688f730543118c1682fb34346908d36828b266c1c78a2b072902be0a280af02f901b603683d688f3268c0368295046d11de5e1816317890a9e69682a71a5d00e608783d70072111a23acbeb17e511ce60a8627182d11c660a8631182d11be401822108a91196202841b080e353c20481f508c911b603f828486db184c1b6444b933a1854225446b8d860902234c06f09260daa069cb431682034c06c810e86db18644db406780ce0db2233cc79031231ea232c40d1b1e11746cf84639b62370a22ec3c3062204ac1e381db048e07ba22cc6170221115e245834888a7121c1a442c792820b1c4d140bd86a602f4175438b8eb61d5c4db41d78716267204cc0970132042a0c4c18903ae268a174c2e90c6218d422942e98c5a18d431b863105d226da229c7590221114647488c51181113e0c989e30329112e2b383968893056c17f44478276277c0a044459346074c148827884d309a44d44443905e26a2220c59d11f222da21fc07b032510f62a8838e8877195c2ca86508717127430b824d849a28c41c5416987c60f9c1ac416582ca05a4111443991062214088443789320eba19cc14f132906c60a3837480a7268c4d381d506660ce4029817e833326740cb89d7033106be0d781b1136910d64d1842b07ae01b411b443380fe1294143404781f604fa022c047008a0e62218c9ab07c60e64217c17702ea042a216c6710ca60dd2215c15b02be088a214c1210381109e0d4837481e7041c0794137826e279409c43d782b6057c08742c7858e0f5c4d34425933a04140ce8192884700f40af813c837b16540de442189aa0d2220fc825104e043220ec6c1071106260c489a0883734ec69e82571a42340c68641f39b1235740f944199a66351a20bcd091a4510566848d1c8827338c67b4007800e33321dfccb919990c4e65c8cd283e307c418943bd983630ba1ddcc1b18690ece0f38c0487632fbc602431f97de302a0eec1dd17b90c565d08bba8397072c5da41df97422ed20ddc185063e33920c2c007062a333a003c1850376077c0038c80830b061465d41bb876206ec1df8c4687630c6c1de8c3086370c1c1dd8c1c860f079c1d98c0683cf079c1d88bf083cf077418d8bde83bb07741838bca83bb072c0f38bb682e304540b841cb83ba072c5d142ff84c21d4c3ae825905fd10062cb881d022e15ac2a6854487ff1a042b043d1900a113a186c96312890bee4b1855a859b25cc31d426792e615da132c2fb04cd07a617d81e881c3100407041ad87fe06b20a2c14507a105f60a28b3502fa0c345a441dd828a07741668b36846b099411a43c984ca0f221e1c3c3079110466db8dc8881f36dc6e3440d9b6a371a205cd911b4910266c88da2880f354c0fb44059a563502201cd291a810fee6958d3e87ef34a469f43f399fe345a1f8ccd919dd0fbe66d8cee87db336467843eb99b633c21f4c1ed1989060661d818087cb30f40c043e19826309a1efcc11184d0f766098c2887b72f9c5fe400b80162f5a1ecc00b17a90f4659a81dc828b0f440a28b0a87a32c1c59041c59c3a07120f7ce1b0389079670e8e2083b7386c710415582aa2efa0dcc1551779002e0aa800b178105be0dc8ba482ab0f440ed81ef03ca05bc0aa8b6e87a306e45d443cd83722e9a0e2ce1f038904ae708812a846b380411a43c99bfe))) (q (q (ReplayFast.packedGroup 6 0x16a408745cd854e043c150cd2d054234ba1adc7ff06b509a605280a904d105ae6e18dad02d60f222a8c0a3014e09a2124c9a70146029c2a882488b3f269c356859e8b971a9c361838881cb03942e045c98d861cf2134c9a908720e0c13486bf0ace04420c3c959030d001e00384128b8f222c44889b68b8b03f409f45c18e7a285c3a0458b8ea60442257c2571a050f1e1e38246890b162c242429d853a12ba13ac29d04e9149614e852489730a7425c41f9853a07e2240c29d0901067e679829d033d117614e845c880f0a74203441399e6104a0a8c58b17b205421f9ccf307e509466798250800f162c5ec80068767162c5ec83b2860f162c5ec83068397162c0e544df8b162f6426f41dd8b162f640ee40af8b1602ba136cbd904d9079e5ec858b03cd002e5ec800b17ca2ff2095c29d0255091e14e82468b7f33cc67d45bd97b22f8a2ddcbd917c116e66798cfc896f1ff422d873688b3032435f8a170ff61cf43a8836c8377185422c40c5818a0344120418597b233cc2c58185082616ac0dd43c9853a0f2425b435181fa0e1c529835089e326841c288cf09e110ce219834887770eec0df45b7935624ac1a645b381ee16c61bf81388877020c02a810e807719d421d40218076008423d45ad93420dfc1b345ab8832332214ec29d1352382c4ae8e0c853b0a744ce43db97b22f8c1ed431d981e0c720b3c9ab10520d720b2c16502ce02722d4c61b03422672118c5e506860de405b82308b47168c090899881e703dc07944d3933a300460684d2869726ac1e7834a8b4326ac1f182cb93560b2c1cc459f934e220c1b0459b877a07c22c9c04f00aa0662145c28b13ae0a3221fc3e3087d164660a819d182d163e07d813c8b1b12142c5cb0301362c122c4cbf51812156a1e0c3e30781161e25d8cd48b0b042c2c1c07d05090b2e50382ca8b0316941b2446585421f6c232457f99ba0b3c66f457d99d60c0466e8cdf0aba32f43a9851d0af706fc60f8c328a73337429c8cde8af303dc25f446d88a605a42364577849e366a2bacd9b067a36b46df82f8866b0c4c12942ab866a0aaa2b9c0f70665119e138803304f106fe23381be83e3119c0f841cd88ce07321f2c46707c906062338180830b119c0c2400788ce001a0ddc467037509de4d1810f0446073c13b446588ca043a1c2c385134115c62b884c90c2a06622b8c1110992185c0cc4565905223c446042759b4e26a40f68db103f210446cd84071b2a0abc6e1406d84f209d40e7806c805b0a3401682848ac7208c18444af9a1a349c20283cd081a0f0c09584af048e0f1c1888dc31b62143c29983239a76106c1918d1888eb308c18e832508e91586238899a8abb33743ae8cde8ab730845f483b08a6b06a41a943ab8a6a0eaa233cc41035230fa0aac46702aa155c5dc415582aa2f422abcbc3178a2ec44f58bae8aab23c44d4454f933624ac1a9454b933624b424980fd0cb20d4a293c5270a5a04421d0c2c707420d720ffc995021602640ff454989aa135c086454782c205744da448989120d222a2c8c1146a22da2a1cb9d062a2f345e78477175e077a2a0c9a50401136e4ab835a8557032c0884133933204cc155440b8cea132c28843039a6e34e41918d19082905ae6df830282cf059c0b5822284a7339c129835887c319d40e043dd87c20f7460a8c17181a30044f78bfe8813266c49580bc85272cbc14980ae843f154c10f8551089204f20fbc1f70815078e0fb8408837f06fc0f141b983722f42233c15517a5102e26d840a83db136c6d041eb83d6119c0f68cc68a7f07ac66144bb83d633020facd5103e906a64cd866d035226521afc0a306bd0c9e04f8835057e0c9c1c442498976269a06dc0db0d8609245188382830f061c4d441d9933e19e40ec453d934a0802237c2f108dd10b6216899e8843122c210453b858e250a048c09f012114e63a982cf0eba119229bc49909061082038c06f00e10c5618d83148a67353c0fa435f934e10e42a88386861315341b2422592760d7a097c3090616042a048c091011a089204dc09b025e26521e6c3cd0811137669b824f89ba352c127444f889e2672295c01b0032034c4ca84bc8973269c6c98d9b1b6610441e1812b095e091c1e384b9062114a666f8cdd04b6268220cccdd1406337a0f9c41903e514966ce84808a47169441688b68a431b1c10a451f8282273409f42c7858e266a0c3c8f1030d083610689a088f701e408741a3933a2ffc1928c09183d066e0d1819b13690c76612831d17fe3022239c47b08e6044228ecc150992305a28bcd3b0a2b370c6a78db103ea143e26d8d9e8a1727cc13a41d39346074c2854351934e087c1a8418983122682285c9a304f2274c13944fd820e063a27ac67505dd0ce627a89a680df01bc19c44f9925a247a27ac387145a0d82279c951123d13c601f813889df24b41a944ed8d8a0e22275c92b123d13a627280bc89c7206427144e781fa04f2272c6570cba04ea07ec0fd043e269a271c94f0466247a1acccc919d232d41df417392a20d62017c36b005e0da20b6cbc3178a05b40b9810e858b146416244b19256086c0ea89a680a304e4028813a891f020c087423f80fa08fa242cb2f015d11960928110864f06244d041f983f212120ecc4cb03b1067e0fc819f096233b467e8ce7091d05be1938bb11332) (ReplayFast.packedGroup 6 0x124c1ca8353019603f405b837f041a11044608523116e212c2d381b70ab2157c1ff826707a223941b784cb014a1f943f788e1020603c40778281047a08ac361814308da08ec2378110816f266c41485d1132a19644ce81691342269c05b859d08fe266408a84cf05ae06c403f84bf02ea13f2052c995092619644d0823106f202942b5421d80fa12fa072c9a90d7e03941c1419d8d7e174a060c19d0b9d0206063899d134226a44cd855513560f8c4cf89a5010200fc16c80c106fe16b41168085041a082c1038049010e0adc1c88523072607a42fb807f00fa12fc0978421043a20ac0a185490386094c4cc40c19352269c15788171b2626844d2808105b200fc4cf8df91356031c600899d196a369c5ce84e102aa0f6c2de8be917ee0f744cd85551b96033c2ce8999176205bc23b85bb0a3630ac5f983e5186e30241f481cd0976083410088c119920e1466a836707d615f414980850b72092c1f980c084a7046c2f1421d916e11042d185e31331066e40b847f019d030665a83b10ab630cc0604081932a267c265899f0102266c4ca865906e503060df8cbd19a2066a05bc99b132a124c32c893d0c0a1bac1a9854d09a20dca040c995133e132c063899f134a26742ce845d134226ac4d489990b4e168c040844304fa178c08a84be81031554063899f134a267465a8b9d09c205541ed85bd17d22fdc1ee858d0a8616ec26983e507d230042ce824b07622fcc604855b1872073425d845d134212144d5899b132a19646158c33037e32f466b83eb060216e41f989990b4e168c6fc8dcb041a23044fe80810fde26844fe8d95132a11c46648cd11a86369c4d480b71b2a332466889a106fe265424983e31b4e26a4042821d033636e46dd8893111622541a388e1058a0bfc47182110b820f4411581b5000611bc24740b799ba16b467380430b7e14641cf40819b2a266c4ca849313420dfc2388cc919a2369c4d4821306f2010c05b85ad036a02141e8819b11c636e46dd82550102222c09180c111c20f5c07f84e705a501264d585a1086205dc024419b9a86268419a85eb010e0fd42df8ce704a614a40f8819b077912164cd8995092619644d48817127a0d4c42588c1041911c64d0820088bb266c4d480c7133e269465a8b9d09c205541ed85bd17d22fdc1ee858d0a8616ec26983e507d230042ce824b17e630242ad8c39039a12ec6a18995092619646fc8dcb134e205c49e847f099e0d2409880cb0176162c1f78c2b186606fc65e83010b720fcc2f985bf19ce334466489a10401112605580a50152131a19ac9a11a32350c22e85bf066a07c41de8c15182e11c40ce84c1033e33442a08cc88643305460b851d0342067419040db9b6212042088d9b1b2a0abc2f440c381860d4a063c99f018e08344d48555116e148c41580db0a910ebe299850f0901036e0e08674819f083430240c7996a2e74270815507b616f45f48bf707ba186c24285430b762fcc18e83e507d230ac61b81cd097618746648cd507d626844ca89a505b200fc4cf899b064a15542ce85a30b4a169c4cc824b063e307c2be8c330b7206fc1f98cbd19a20ebc1bf85ad041a031c32080ce818f26a42aa80c6819f266c4d484d50a9209f436182650b820e243ae80db03760e7427380cf0891031e4d0899506fe081c01f820d0b460b6433a84270b66014425f8099018e04542e086c302850ebe4cd89a9134e205c49e847f091610f46a184f30b7e339c66e8cdf0aba162c3a982ab0c820eba30ec9a1134a08020d2c15d0349186e4cf84cb133619641ba86748c2b0db43fd80c88c1f0afc302460d99ba1d5c66f460b825e0d2a2d8c1a906a50cde19b8a070661162e66e8cdf0aba162a19accb5066a268220cc22b0509092e5ce8999176211dc12543598b7e10641ac40e9807e16c2072c0e901c9182661b81cc896736e42598dba88f719641ba402d83da12e2011c02d004611ea303cbcd0b75181645d8a53116d180e67385be89370494293422d845a0d9a1d7c49b075d146e27081550b7a2fe418e8bf5090a092e0ef826c841b08344d241fd849607f228cc5190a3609542f545fd8bce36ea2fac5331a6e17d22fdc15b027917e61368bf48bef0184142822b036511fe2d2847f02850ac64248845056113ce4d48dcb134e17cc2798df88beb093c13a422f84da0ec20c9c223045d013e027819288cb34b469782a708c917ce6d389a9134e364c15785ea8be30cf41234413877a07c41df8539082515ae02181b488cb1f8423241338dd6266415f856b026517ae68c8d130bd508be146828903c208ba2f7cc33037d123e146802d091d17b658c8995165e12f41d945eb9a4a101420d83cd0a6610342878db10bd3370c18883c888c710342878463080d179e1a28347021d17966dc84b31b7512be6878d21060612bc69b41a5834a04ea184c56d0611044e2a4810d08b6044a279c81709e517161ca838f035217122f1c17501e5129e49684a689e724a427945df821206422eec6571335176e2a481c28bb30434252c4a50841175e414894f09f117561df84128ba71d4c2e045d1935624b41a644b7857e12da182c99b127a0c122cccc150b52305a23fc2bf0b95099635d847e84c70e4c13282628ad30f8c2274269946209a202cc493127a01620c3c1871351158e2cc85690ac51076353841c8b9f)) (q (ReplayFast.packedGroup 6 0x55c4cc437187e2267a1b4c3691329091e1b8824686d70dac4ca41bf837e267a252c7690bad0d364d5835d149e0d321b9c373133d09fe3b584a482db023c04f89ab129e09fa00cc01d003205b2289c99f0cb20dca038c03300e1143601f8136831f051c33a818e827302fc09c450b84460a2a27ec81f0b6d13d61c983e7123d083e467820e869f0d3c4d5416b934e364c0b540278062009c0c8411982b604620b5cd9b02d513ce495835c82d726a46d382af02d513be4d182d500d209c2142c8f105090dbe1b7899e89bf00fc4d043c7933a0db412643c39a4e10141e6840d078604ac1e3831109a3370c6d8850f0a660dde12b8d3a85bf0e7c108837700de0b7c13844cf84561b1c14342e393460b8c1ea81d504f103ce20680f2896f0c9c08844af89de266a036c42b00d9055e0ad810502ad126e2b989a6891f24ac20f891e806700cc013828884e7268c2858272890b0c6c4cc8bb1177211a20f3cbf309a6303c23a412f8b1a0c6c5dc860717ea079c097899a88ff370c1e4c311079110de21b8110810b0c1c04242fd98020b02173c2fd1b710b7e16f82e682e705cc4d5447d8512200c39b447b844610ac2c744738d8e1ff439b447186fe26821f3c81913510d8e082810e860b206c1f3423989260c12107c9a708720d8c2cf823882ef26ac496834e829b144c514850c829326740bb8149029a083a237c2030bb111b632b835488d311dc30344639a1e364c19a8d21049e34f4299825583c60952114c3e3045103ce68c83350836093c0fa80f287e3195c1b9434f869e295c1a6437386e628a41aa43ed99920fc41f68cdd19be157466a8753097611cc22ecc1f0399091e1c2837f048e230221fc38314620902069c99d12b2034a1e5c4bb079510ee4d4881704d10dbe265836e86d300fc16c8368849b09344ce44318ede1db40a18430886726ac4a8816684db364c68c8d25080a09b2218c915116d00e600a8013002e00e220ecceb07610ffe2cd832513350fa60ad851e838b111c2738534825704ac0e243bb87d2266a151c0470071054636387fd054502161dd808502a10fce29f8cd487d3124c32c80ca873b06ec1ce43e78d4e13b2180c9a1041107be0fb830083b7076c0f743e589ce0d4a134c9a904d21122136c3cd083609b21f0c3e30b05068e0d185ee87b72d0c2938b4080b3266c32c805886a320841a843d1815e077a1e5ccd5078333ac1d4436b807e0b641b543bd8c0608b42ae83bf0a3a166a0f5c09d051101b64d182e500d906060c081ea83cb0f941f4412b825607920edc12b03b50ec62dc83f2875716e468943a98b7234420dcc1b90b7905560aa85bc839b30e40e643a7979e16ea1c9c9a912ba0f9c4ce43918c1626aa099c8f102650296052899e871702944cf437d8bb6267a0a2c1450b890de610089a4830b06144cf436f88f6267a1afc81b0b950d463b3841c868f10fc4ce4345878226aa193c0a706bd024e0498326835706a40d542258cd608920d9c1b3133d094e1858252818f0fd40634309903a0c2219ec351134d0cde3f283aa8097118402541b781fa06da19ac4af02f90106020843a84ab143c25c41f184aa07c2180cd0d1a4e34ec20b85f485df0cdc4d341bf8b3a06fa069c56d05dd01ae5a18b4100d6034a17ec5c71b750bbe4ce84a909e90b760d4837282eb05d40bb84be85a700f423e411d823a046c08542c189be07c215cc99d07c60652149c5fd1b7108963f782248057063c0158196837f19cc0e0412f825e16220a8c151037d0a1636384b685030fdc69283cd1a7609b629982679b4e26a44d38d93055e118a131c26d063d07a612781e884ab2fa426f40f38a1e366c6d88dad1b8636fc18880f2848f205c4d3423d933a2564254867f0ade0bba09fc13f139204f20b7c16f0b7508ee2a185ba84630d545148372845b33a42df41e99b3607b424041b3899619d423d419b859e17020c2c4cb038505e62bc842282d3212c41d88c0825f021460f412d93322ec423b81848047008c146410396862d0424d80d281e708d417c812b067a079412381c481df04ec27385b0819b19c41ba40c786fa0f2c16e81a7025902962a483e0812f2d0c5a0852f0a62090a044c1d708960442042c325180102066dc8dbb04aa0d1c1a282fc80d7001429340219352266c2aa89a1018e2674040892d1052267c48f8169128e2534052803f134a0b64077822d041a0d9c2208523116e081c04289990b46169c010806b01120ae41c88393033a07a4081819b021a269c36185c104b206cc06680fb0bf501ae4cd89a91342031c4ce899f010220a40b4892d123e251c4a680a5134a1744077822d007e083416c83670aaa22dc22089990042168c103820b0a460674081819b134e025c4d383b5074a0edc15e80f3066612fc07e806a812f05e404b812e819b266c16782ff074e0ea40658493019904be04c812f0bc501ae0358064820702144cd80930916032c08140218b460b6401f85550352194c32d864109ca01441c5823110060ae43a082c108d208ac36180210866050a118c5c10456008c145422d810226a41c285650419040e2aa8549084214dc1ba807f0a0e141408880030eba1ce41158285050e0224176807904c60e42077c9a1040102de1278575048d029604089a91052267c4cd892d123e2534063899d134215544ca89a50cb2) (ReplayFast.packedGroup 6 0x8244788175040e02640338115041a0b6440b88c1119e212441f88b70882050c2d189990d8610a41c4839307060adc1a8807d0b820184167810f06ce0cbc21143838596244c1c143e7934607541e784ee87270e4c1c1429f88ee181a06dc1ed01b5064e0af815b03250a661eb8299053e151a016cd0d00590f7e00284c887b30554269402d9b2634144d183c10baa0fec1ac83cd1a4e0ddc127853300590f1e69b850f049e12e21b6c31b02aa0f741a3836c8763006c2b540c38186267a181c303133d0ea667683a8875733b41d5438799da0ec2146c53f05190dbe29f8cd686ab12ec14641cd98420732193cc210bdd06e60dc8bf8801706e4005415582aa2fe218dc15500150c562c68314825f163418d4085825e0212187c30f0b0508e611c899a842b1afc10a409b9056026a182c4f313550bfe27e89aa85fb0bfc4d541fd89d2267a0f0c1e103f90a16046828485d31d9c18241858b3a06120c0cc2b176206e44ce8bff05d216340c0848505f9092e5d881b902de0c9c61581810c12092c1aa423b933e13a45ce84e102aa30ac2c6823b064e2fe40c0860917d2079a1b6c60903010bf617e8608815f02bc18d435597f22fd418e41bd903e06f21a3c99d17fe0c942ba432780162fe41ee42ff905205ca17ecbf9181a11d2178c67506dd0ba65ff899d00160f7c1ee832517d62fda16dcd9310963652113c3e706b9085e0d4837281e3082c07841ff9332165c0ff40c39336144c24986590185008e02f80228267267c3b6876f028626844d2813283ff266433c82268033180c11684c1003207c20ebc99b092612ba099c20d0412149c4d4404f860e013a08cccc919a20042078c2d5040e00fc0ff40bd859e16b204dc6eb09d9013e1ff82fc800314341ec88f10002148c106400187b223c409989a509aa135c10b8a290996013c04d857305e20afc36186410b2a17042d180bd057e159447885730d86170424189a51342265416c8217041605d44cd80010eda13e205ec0bd0aca23c4241899513420b6416d8995134200fc07883851336075c22582f5078e232c4d3842903aa046216dc3551345046617f8366817b140427f87368003266c07886c3000223c410b89a3047e042c0838253134e24ac24788cb01ae02f441e8382817b266c19389a7017a0bac1a9838705b60bd4174836d00de10e44438347000609dc07a811887b30f644d0413389aa135c10b8a291332117c2ad8999026615322adc3d9134114364d2857c886303dc09f4365877e093a0e9c1d313450d5621884f91335074e14881d28607165c1b285e106a9027e20b8302809f027c4ca84ca8083269c00a80fb05de01040274409859e0d9a10fc8030169027e26a8a5711e2027c0a1821f07b2268210fc8b70419039e0d480fd0b5e143204fc9a107b226944d082d914ae156c37589130d860e2447885c101ce024c000809f09aa25444ce890f129a251c04d856508820bc42a28385133219042d1803f041605d41b3853704c215b43ae875713360e1410f84cd0812157c175456d934e094c214810b00ce043a2afc6290221156e29e89a08a37110c414855e89d316541b843bf9a3205f2160c59b058215842ad43599a0a268c20b851a8577266c27384e8816b02d439b4205933a19d40eb401186b2180a006c011001a003c4d582bb040908b6301822d0b560efa1b1c05b06c50ab640b82e0825321fc09442a9855a0aa42a344eb85a22692207c50f081d05ae6d3840d02d50fbe2b689a8854b26a412282a487d72064275428d87d60fbc2d58cd483bf16340ef407588ce09c41eb80bf0275017602e80750519160e4d089a5097d07f600e801703f9158e4cf81bf0ac623e42ce84d50c1d15f610089a0840b26ac1fe842f040915e64cf867506e915d66068c228ae7050c178440b80fe01ec205899c8adb10e421f41fd8446073c0fe435d87260f8c1ae456b800a007400b899513460b440e7827702fe266c03782c70cb2032c1a982c501fa084409b455f840a26aa1b0c03d02be04ea19cc33d06720d841c28136816b02d43a0455d821200aa042cbe901090c262d2830886b7255433d88ef06b50d361a689aa8a3f151c28f42f1857e149a0c9c2f103250e861c983a08ab71644035454386fe150a139c9a3044609ca2a6c59d11e622da2a1c0470856088c01e84468a6f09644d04297933e165414b453593460f3c255406d80da04ea297c18903aa269c21c8819070d14a666883bd8c060ef466f431f97d20c7c125c58d049511fe2cc8528881f36c4207847e82d736c40b54529864a14744ce80030b22043a236c99f0b2a19d42364035933e17741b94029805200d40c8443f887e26a21a6c81f069913464cd892d09260e5220fc9ab083e0d36495834c880f34346938405079a103426884068a4f20a447888b68a430804290408b811e022c25ac82911e212d21dec603077a1d4c66e451b84ae34da1a8c6eb06a1146632c81b0844f266422f88fd044d120e47d848289332684104448390020022145c22b0d8e0a2a108c2110087010c4d0442981f6056c09f43f1935613142e84233935608cc1644349890612641a440a78152029c1ed4071801e01c20dcc1b9178605542708b9d13d22f120dac9a1008606d20eec67508510216042899a825f07740974229845226aa1cec39d13350a16045828482af)))) (q (q (q (ReplayFast.packedGroup 6 0xa3465e8251031a33441fd83cd081a138c68c8d251a7614cc2878db11b860c4411a81db0be20be46df8dad1b36093c1df83bd17d208ba13acbe9045e07341aa82511352369c157867518020f444d2899d17d208bc6fc89a10a82332465a8d4304ea26944d0820884eb372c13a89a10b4205d213acd93185605da0dacdf7069a06d405d833e836b268c4d085411a322ec45978b9d07a219d46008cc9134a0b4465a82571a0a350c0da89a5060906d66e58c2b038e18241468cbd04a2063466883f71a4a34ec29981f704ea099c12783bf0c0606d41de42398a66093c287816a82ef3414073817683f7057c4d1842b04f209cc0e7802707ad07e62e18bb1165e02bc5dc829f0cea0f64600899d00b226842a0845b08aa33244d28d43028e11844d38d9503fa07e44d089a7134a268c16884cb079e030c1a2817483f326a46fb8b2f176202bc5dc829f13422e741e88477001606e41ee8cb503ca268c16882571a0a30ac28981c70c1204842d2828d197a0cfc1198251031a33441828d1907f6372c69283cd1a7614cc28781f91b36093c1df86030a5206d60cd84790bd905de65e818d0a520b2a061c0ad0177048428940ad84e201bc4d180ff08560cfc0ac8223021200f405d40598a0a02b40da80c30cb219d405689a9165e170c5d880af17720a7c6008be9047201645f98b9d181211dc1e8822f0b862ec40058b2f015e2ee414f81b907ba19d41ec8cb503ca07341aa8b9d07a211dc6fc89a5134226746a18379199230ac22d858701ce32f40c5852919a20eac0bb82dd04fe07ec6e5826c85bb37e46a182bf021a0ba40fd8dcb04d906d64d582ff075a1db40a1851282ef26842d08174818702b44d48505075a016428982bf035e050a056c505135205dc4d386751342267427d8a291352269432c845505ba0e7c05680c30b4205d20bbc9ab075a05dc3b681430a25030e496865903ae0eec0da892d018506d60fe81b5036e0bec22642dd933a26944d389a108b60c54414865903ae03f40fe82dc862b16840ba430d8266129a16ec37f134a00fc09b82dd0b4a0fc4129806686171c9c152418d86de063212ecdf71a0a268c6868d2706ee0f0c2998d9503ee036c20f8364812b00fc01c825d01290c164d0820885c326ac2628176843f103410f42cf97d208ba165c9a31a0a101a161c8f10a450a263978cdf19920f2a05fc30b093502764d58819060902564d180bf013a08da014c99d00f616a401480948223139c1c6409d834a069c04e4027933a0f8c01340ff934607541e7827881a306d4226820d061a230407f853a817726a44148555134619641bf80b109ce2444487858105120dec1c0849701a2044405d84530d86043209cc03f027109c64d181d5079e09c2144c38d05d601bc258425f9bf200046fb425b841a23c445b423f8912050a114c5550a8a008203cc133123d01866968d2f054e01e43f087db00c1087e28b83c8843330240734215879a14cc207409f9b2a027c20b824f1a7a366c1d741c79856266423b816f0bf20c7c0734019996a26846008b9d08ee07c400c8085197e0c4a0e1c9a5134208220d7c13306bd027e04f8358833715fc4d0418f934208220c5c41d03160e1a066c4cb0caa03320c6c3c10752062e2d58cd08313340c3cd8d0482930afc2a24113862a181c1d3855703bd03be4cf859d0385039e5f4899b0af60c9c1928c01045d031e27283e481630dfc0e2409985520f5a033c0251351018623f841280b70b2c1cc89a708860b82012c99f0412083401289990082269c40b8440804b082402089a7102e23c425f8175040e02640338115041a00941fc83f5056e22dc2a288c1133e050c1c284df0b46266c11f83e300fa01944d1806f127a0d44144829901dd01560c5818d02b100961038175013212fc032820d041212fc02089a711e2091c40b88c100aa05d4100899b05b208341048207097e026402089a711e2267c0308025022a01a44d180c701ce24f401f881700ce0f8c22784250586170426482cf1006001444186ad042a043c1eb833908c202c402d40e78d7e13242b440c791e2039c36180c70169039e0a18604818f200c1614061933623c440b88c1048e045403081430d86019402a86170bfe180443e82c3043e10e2030c8f10c0901564cd806f00d204c44d180e7127a0e3a020c99f007e0dfc10088f1097e05d4103809900ce045410682d900c2044c1b3805507c601f40638443105220ac416851b0736050c15b81c7051208ac2e082cf00820e2a063c05506fe00fc16c811306ce080410488f1097e05d4103809900ce045410680c706fe080410488f1041a200c15b85a1096a110445b85450d8626642d1874108520b3a063c3e1045622dc2a284410b462664214819a80ab0dfc01f82d902260d9c03080c7097e08044788175040e02640338115041a0154100828480ab09f4363837f0b820544167826104b6097c4cc80fb020a0bbc2f3805506820e4c21f81af032d044e1bf84bf07ce08244788175040e026408a820d03a208640c4882b028622ec08a882b028620a4416844303a200fc1bf806707c601f4032822906520df44cc83d702260e2c2a485b5038204dc09e818f016205241b1418980ce0454106818911e222dc2a284410286168c4cc86c307ae0e2409f813306520c5c1144061807e0dfc25f83e70402) (ReplayFast.packedGroup 6 0x26844d28189031a332423b812f08be2ec45dc86071b4e30ac6a18cb5004e37e44d480c511e206240c68dcb19922c6c097847708be2ec45dc860702aa369c6158d43102e0abc682823b196a061c21d856707b616845978be91b26072c0f38bf304c6182407383ed197a02541288cd1059605dc301830719be2e7439285950559009e60083d90c1234144ca823b06aa09446fc8dcb08ee04bc5dc860711e230ac40b82af041a082c4608161119e364c5ce81df17d217e4013418d934a26841044189934a268410040c5933a26a410286750872116c062416b934200fc17281d513f616b20b2c72f0e6a23020b0c9a306960f3c1c8831909dd05760ef85f882a70c2404941498996002c32c8374828f26ac41482c301160fc2062c99d135223c440b8309087e031424e413184c6039a088c1210381016660080588213269c4d488f11802372c46088cf173a0f44073822f197a062c6688529075609b207cc94f07d61dc425a40d5859e166a068c9a7102e083a062c9a904d206ec12684a2813317e404c40bb9a3226a44d382af17d2364c68280e7045e32f40c685291a4a0efc20d823880bb268c168805c8167267406a80c10c7102c630183aa815f126412d40ad8e4a0a2204dc6031a7634342998d21078d00ae1db83a500560f5c0e782a904f1016e2ca81bd041a05d402d40999802302416781cc80d3268c172806904e1025665e818c810323c40a4405d934607541e780ff08ce026202cc5f90431009e604822f02ed00660908372801702ec2e18675133a118402c8019145213ec4d0802713562694282805d134607f44d482af180211dc5978bb1015e2ee414f8b9d07a217e460482d104ae341440f892b06ba0d3468c8df7001606e41ee83d9196a07946a1865908aa23c4040819302be10ac664832108ba0d5412883f71856071c65e818d1a4a34ec29981f701360c1424f820d0129026e5978b9d07a211dc65a8c011b26143c0b5824f077e14a45f4822e812b05a41a9408191e2051c33a899d067e0abc4d182d104ae341440f892b145219640a981591b4e0d5c0848dcb0892147422e835504a20fdc0e38cbd031a349469d853303ee10341e48dc31b62143c6c9837f00ea01bc26184d9065a108a03ac08707c901764d582ff05ae1db40a18512804f170c5d8800b165e02bc5dc829f03720f7433a83d9196a07944ce850909f6006402c8d43134a051c32c8461046216546158b9d0c1204841e88355067e071c65e836f031626a402e8027134a016415b40278102268c215815f13420b4440b899d07c61154478828b004e01bc246827704e610e41d1855d0481009e0ae81611342268c16883f907ea196403a810903f6009c1d183d703320f7c0984075933a057c19089a113460b4421580ff04ae341423b8c2b07fa372c65a8c010cb2090403a888703360f5c0f081cf17d233240bf822f074a166c2948df9005902062e18675134a1964118899d003226a40a38461024213ec51481590212041c2aa88170b2a048422a80810aaa205c22484551342267432c8087041a05d425f824700fa044426482b8812724ac2714081891a121c21c846b028501d64ce83e30246102c14a84c7099e0314098405d88c2051c2e180190cea269402c83f507f2196411880b30b4a16540908093145213ec4d08493010e24f44ce89a9102e0cfc1f185090ce219ec22a88f1010201d414c83d7051608341598247005208042e0805d0811024e4d28059056d020649e84930cb211840ac83e5021223c440b8385048e0894392872b0482020421c4087807e0842040c337048901d64ce83e30246102c1dd8131098e06842ef402986a211ba013c99d07c60a6c0138029026100662e18bb1165e02bc5dc829f196a19d41ec899d0a0a13ec51489a1134e01646a189a5028e1964230845508b601d422d84550b862ec40058b2f015e2ee414f81b907ba32d433a83d903ca267428284bd145226846ca89a700b2350c4d2814708c226a41bf8019134e20a41bf83ad0a96144c2d28143098a0fc43618093076a0e9419940199346341412b82d103aa07f45ce83d10a2616940908c2b038e18241468cbd060a09440c68dcb07f60f346d380ad1bee08cc68c8d251a7614cc28780db1b62093c20883bf0792370c6dc8dbb010222540af803d0032054c2d68b19010e025203ac9ab1bf20ff411883f507f230ac14b837f0c122e74129812107a20cfc0e38cbd06de26a447880751762002c0578bb9053e06e41ee8cb50cea0f640f2860906aa062c32c8231024226744d3825308ee2e744d083fd1b960f8c1fc83f5180212f451486710cf636542498da700822c641a1821103e21f943f78313045a0b9c1d5829d1a0606243bf879901620adc25f823f013605840ae81b480eb268c16881d5079e09c407f817f088a01bc0b2803d00ea04440e284bf05be03e408a827d01a106d603e81ea8083094c4d080408187048408f852680b301642e18bb10016051c2308cb50cea115422d8b2f133a02bc5dc829f03720f641ee81e503f2030c2658296818711dc0da8675180211dc5d880af17720a7c5ce83d10bf2302400581b907ba32d41ec81e51a0a09d433a899d134626842a08cc9134a0b442658cb51a86051c4d48da70186364c0e182af125611dc33a8c011346095c6828dcb0a26169461581c70c12)) (q (ReplayFast.packedGroup 6 0xdc2017c8290076024426a8080805726844d48995005e30ac0978b9d022605545f481e70c1208ec23b82170b3a2ec40ef8bf3063e039c14680511a0a094468c89a304ae0fdc4d281a90032069c06284611b9608046a18cc9016e349469d853303ee00ac65e8cb4805733440158d4311e2083412382d91b96346423c842900b623c412384290aca0b64495884b01460d4c196806f0846130a02dc06d033636546fb80708057269c6c9892b00b6089c2878cb500e6268c00c82d9000200941fc85790362041c015815880e737dc04e84b91802093c11783bd02f901c6301850f01421202036c253004901464ca802f042e169c2d289a51352031441484c507e202a40a182bf035e01044d3402f935220a412d89a5024200bc02889a700b626a41578d931346095c6828da7025e2e74089815508ee16745d881df0bf20c7411d8d19196a01c402889a7196a23c41578d931346095c682812f173a044c0aa84771762077c2fc831d132a20a46e58d19074a30ac304835504a20fdc0368385048e059439280ad1a86332466f8d25079a34ec20685330a1e36c46e18311046a04ac2f882f91b7e36b46cd824f02fa180c66881c7197901c604e80991a860d5412883f7079a10340558d3b1a4a071c04a406d934600fc03640519346265401f85b301e100be2d285a713520b844d280cf134e016c1fa83f9132a0314000842d105224b403c8947129a0d742628121007e115406a80510276083415b802f06be0a3c0a1807f017900be4ca803f05b20af41b4836b005e23c401f820d004a0adc2b2824700e213341b081a500e6049c29880d081ab23c44968829070a091c124859f086e0afa068c0e101bd033e4d289a9018a26544d285a50b4e26a41708040818b20a44ca899d040a19d403b80c5042e109c2d284ff0a0600042a4853d049a05cc21980e301ba18643098927090623c417b40c59052096c4ce830d105225444ca803f05b2169c09085a5133a19d422a88f1011203e400289a7086a111a05ec4c5084102ae6e58df70792350c28a40a989aa10842828426814726841bf84291346075416a84ab09de05e2050c17d0aed006e00e801b0335025e05080a30b15005605480ab0b15004e00980150335016e02d811f00b6002409089ab1352149c106405b80b60de44d0405b934a063c00489ab1bee269423b8cc908aa117c5d8812f177211a405e89a9125610cc0b3834d1a3203144d182571a0a0f646008d431b9606f45ce8cb503be08ec04c83550b0e09441fb805b16362ec423b8b9d03be26544d0803f196a372c4d18b2f04ae0b5468289a911e22064664847103aa10a423c85ad041a2fa40cd819d08a215941e0851d1196349461581c7001e025c69d81f1197a14cc08c81ee80b7016c0e38094818b26a4478876d0ede050c0678300817b002417f40b7996a025204ec9ab12a20272033c0d5197d016e6c98d1904ae0a02014c9a305ca00fc1bf80ff007211ea004c9a1001200a44d488f1102e2674184845508b603e2022c03f0852075405e4029934a05d2007cbb11636077c096822f0a56029c209400d9636265430183bd19ba337c11785370ea6040c0e54009801e00244d48045133a115449e85a1001a195c2a980d109220d4a006ccb5025e26544d08009165e117c5d88bb9053e01141ec89a5133a30ac30483791992161c00785a11b2637e44d48da704760d54600845b08ee205c1578d43173a077c2fc8059181232f40c58cd100b6045c00680291b9634640cf8cdf0e4a2fa4084405b933a2694012400f801226a4022899d1b4e268411d8cb5025e2cbc22f8bb117720a7c1ec8c2b0c120d5460088f108ee205c1578d4302661294000848309f207f468c842d128e2e740ef837900b2332465e83f30316334402d800f04a6364c033822d0756349420283cd016e0c3c6e580f30baa337c3068725018902de4d08009135212944d28379199204cc022893d09ea07f46d38c2b102e2cbc6a18cb5078a0834104825b035e372c074814280b726944d48045133a26544d08024808b26a4478845b08aa205c4ca89a100122694186830901f20f8c094811b001a011402d830911e2116c22a8995007e205c49e810d142e23c433a84db08aa205c26a84a30af214440d4865b026e050412381630e4a1cac05b83ef087e220424a410d857e043446086c309e204441f7412991e2205c22a845b061203e44d28024822306a419d40f984d206ec33a8205049a0fbc251849c81d311dc58d812f08be2ec45dc829f173a077c02c8cbd19a2265411d83d90c120d542c3818b1a32300422a84d508420d2427b8505095a2d0c0888427076607c45f485290756349420283230a6607dc0748d9301e6175409685610b1503a619680e8818b133446040b791ce2314094406798562fa4013400980121152013cb1b03be265411782c0801326544d0847713520abc4d18d05047632d40978817134a350c0628c2b004e34642a0825707c63324478845f142e2ec45dc860702aa369c07c8dcb041a019c02d88c104a62e7446588c51b26077c5f485f903ce098c30480e706aa32f404a825119a234941fd8d3b079a14cc206850f04ce36c46fc825f1b860024188842d016e337c306830a816f08d430181db077e02da07cc9a513420822013c9a9031a009c4a783eb0ee603e437740279352) (ReplayFast.packedGroup 6 0x31c15d852f090e00a42e48572800b0014092815b00721cdc3fd848311e220a406682a4800b268c26589a1048e088c033807f00f6043c13b8005039e01bc06582c5010e01d40a683671006008a00ec4cb0aca232c414845112561964249807904d6084c3f280cd0485000610680211352269402384cb0906007c23880170cb220a400589a103aa13ac0188001058e249c491821b02f605fc037847b024a0844250803b0589000600589a90042269402384cb134213ac018801f002e20a40198b9d09c20c6c58c811302aa0f7423b854d1762077c2fc831d196a07940178519097a00046fb808b11e21594682825708e219646648dcb1a320d7421981670132350c1aa825107ee007403d8b2f0526021465e80b719a2349469d853303ee00dc092815b01f604f402180390656010424684870a72180c6d3825c808301d4080826a806f075468c82230336053c301835302fa0b6c0f4401d80ce11ec1118037020a0cfc00e8191009601bc02b804d09b206b41ea81aa8073132c32c86bf0d860b1425a848700e900c64d081d508e223c42118029040e082c07b873d02161b0c08a84b480530b4c4d040019352007c0108471002e011c32c8829005e002c00083e304a60f3c4d28029121e23c44d081d509d613640bd806f006226840ea803d06ce12fc130807d00a100c623d82230422049407282c4805326844d489a50906011c000851900420f3c2b2801f08e2005c32c88f11052075427584d902f600a4037842b018e01d41ca80cb06a6010c01e8135058a05a4080822300a60cc422c83b90b25007e10689a9105224b4010802f06ba011c2a589a509260c3423888f10a9a148c0458147098a00041e7851913420b440ea84230452055c13d801f0cb223c40b481d6803f007c199807b00620ee40ca4021841a26a441489a3125a01e44a3802f06ba011c2a589a509260c34238865911e21534291808b028e131400082530a32008404589a311e2148c26285651052114415888cb0fca03341214021934200e400f8423024613440eb83bb036e15641ba82cd0165007e12989a1084600e41eb810f027a0514082833f02ae007c060819700420724217403993420744177808300c608741434017841a016c4d488f1005e002c02089a71256089c038800b005e26a4023805b0082269c4d2892b002e132c24188291256159426f8227070a022c47885230a4e124c03c84c5018e251c0d7842b085a133411f87fb00fe133c39b40178996120c2b284df070a23c42918039069e059c4a38017024a056c15d842d099a1fec17a8220802f0b544d389a10cb2011400b8291039e09dc0a7854f01fa04e2022c9a712560f5c087813f0576031c00184870872017c2b94041935223c4414802f001601044d2804480b708344d48829134624b403c8947129a011c249865911e2002c29385650a46022c0a384c500020dd402089a7035e08fc2168507099a08843f280ed0569007600e8105032203041ca4041934a0102023c9a9008e030c1064047841a26a402389a71256016c017822711e2002c0388995008e269c02d89a500e626a44788047134e2684123808b0a4624ac02d8995007e00bc113800b028e131400081af096a122c22b80c700fe10ac03340739a0a2e74270811302aa11dc4d488290a9a2ec40ef85f9063a095c11d8cb51256364c664802f0016346401c8df70866300404c8d4318120d5412883f7079a30ac05d407180f60a54033405f81ae0cf201cc8f11342091c01c815b027e03d401240399342091c172803f00e2057c1eb81cf06ce096402f8039044101c600089a1048e0b944d3892b007e139427380c7057606c4175806f04ee000c297802502ea0d9c083819d0ae1019e267847c80b708344d48829008e269c49589a300f2251c4a688f100161594291808b028e114446584c5000206bc25a848b085a26dc3fd822101da03ac15a4047935208340618047001600bc4d48995134a23c4414804588e210a44d182d508f2268405180450742081c10582210e7a200c115850b0b0a03dc211404593420b94022405184421cf44018418808f26544d2820d008326a40178147008100e6401850a805f00bc4d289a1040100be4ce89a9007200ba01dc6bf065500e601c899d036500e65ce84e1022605541a38477133a26a418689a304ae34144788951105233246e58d1918560db4304803b000206fc6d38bb103be17e40d1828d016e094469283f71a76011c4ce89a9061a268c01d8001132a11c433a81dd134a109c21482d5007214d2023c9a71b260abc2a881e3081a32d46a18cbd0a6633442878db11b860c4411a812b0be20be46df8dad1b36093c0be8603040a162a01dcc2b08ee2e744ce89a9061a20a46e58df7013a0bf46ca8d43008e02e401d8bb10ce60e5c2b7854d06060afa023c99d1352265404e89a7061a268c4d282d508f210cc16381d308e219d40ee8427054500ee270811302aa0d1c304836d1346095c6828cc9133a0c945ff8d1903be17e40d1828d016e094469283f71a760f34299850f0902366c127817d0cea081403b858b0c06019c66840298cb200640148032805732fc6688010801700ac005865909960dd2019c9a303aa0dfc26586590762150c1b08047093e0b8c11b817b021e0b1c1e983a106a600cc07e82f305da147a015c02b0b2a))) (q (q (ReplayFast.packedGroup 6 0x33445f486c7048e118400f8b2f1a0a08ec6158477003a18241aa82510b0e0a1416180931bf20fd41fc801311961ff405a835b0032372c4ac86150cea12a43088567050600340ad833f00aa04fc0c180f502e212fa006cd0500d6130400a40079802003c0068d0f000d000e4d48001133a0c24001827f057e267400089a90cea09fc18482e90a92050c0e04003841a34140978477000226a411e8bb11772181c0aa83470016268c6158609030226742368b9d03be17e40d1828d04a2000c0a98df9095219d41268017064a2ffc1578dcb1a8632d40b58cbd012a364c5f4822f0b360c4c0088d0d1b4e0f0a00cc817118a239c460401786b6205c47887fd1182232c0644015809e180c016401393420dfc034805d040e12fc08e8430801726944d0820880130524004400786b2349c1bb824f03ea101412a4005817e269a000c9a1134a082400089a10a79000e046808f0b4e0e2a000c0010b2a00d2000c0051346095c68c8d05000606141258007196a30ac5ce84e1002605bc1ec860906aa09441fb8cc90b0e2ec46008d9308ee00046fc8dcb1a860f3459783d100b2002c65e85330a1e12e4127817d0a522fa4117401380060bc2002c007134e26a465a8cc918562e742708003030a05bc17883d90c12161c12583551a862ec41578d9308ee00046fc8dcb1a32369c59783d100b232f40c580051a06095c00583f70429002e23b8be91802332468c8059045e32f42948cd10756349420d4003965e000c4d182571a3234144ca8007134e26a411d8cb518562e7423b8b1b00020074304835504a20fdc6c980191762077c0e380b71a4a34ec0f18df91b96350c5ce8bb103be268c12b8d051b2630ac6648d1917d2071c65e80b719a2349469d85330a1e12e4127817d0c0600ac00a801b002d000e5978007134e26a44ca80191762004c681801f1b4e095c5ce81df0002350c65a8cc9185611dc00e86090b0e268411d83551b2637e46e58d19038e32f4668818b07ee0f34001852b014e002c29c80b11a49007e40b812104b5000e6648cd117d22ec44d3893d196a268440b8b1b08ee2e7400180011bf2372c68c8307009e14a41d58d2508c6003c2ea8c01002a025c0dd801f087a0e3c15584c101fa06a41f4401f812e00544d3893d09221e7c25b4019803203bc20084d5057d004e59789951b9600046fc8c2b173a11dc0038b1b134e268465a801d0c12350c5f4811303be17e411d835504a2364c6648d19026232f405b8cd11a4a100c1e6801316862d0429580a701b214b429c84650135004e6c983cd19923464183804f0a52343420d84631a4214cc2ea850f19ba12e403084dc800b364c6648d19197a02dc6688d25053a100c30183cd0009002e6c989a716862d0406c800a800b364c4d38013012e1794002400f9762332401385d5003633242ea800f002a11fa00ec4e102260554269831d0ac62ec40ae4007800e268200bc103009d001e10689a5041630ac5ce84e1003a005c4d489a5000e06140b783d90c12092c23b8bb1003e2c640ef8059051a332425e800104ae30046fc8dcb1a32369c0108001000626ac12988f113560f8c0ba8207097e012415e807d00ca052413780668043341412880b707ee349469d8b2f03e200ac0be81f503ee036c6a1824e803f000c4d489a5000226ac1298024800f083400b89a30926340c00e8c010cb200044d48b9d09c211dc6158cc91bf2372c68c84bd030a2ec40b7824b07b2182459783d100b20a3405b82511a4a100c00f8b1903e200ac686841b1a42350c29981f717d200846ca809f0a1e12046cd824f1a6e34b469782a70542001a010c8f1127a05a41a9401f9352269400089ab0006094c012401d85e2005e00089ab134a26a40018253132a0092003c7e10fb614e423f80068007000c32b859506e5000e4d0899d05e233246158b9d09c2044c0aa83470c122fa45f981a307e608ec146800304ae11dc4d4899d064a2ffc0008df91a32083459780191762350c0ef822f0b3632fc0158cd103160eac1fb8d25083614cc0fb8477173a33246e58d19196a003c19a824f1b4e036a001c003133a0bc2001c9a1041a340c00b8d431b2a34645ce84e1022605541a38c2b0c120db44ca89a717d22fcc0d1828d04a202dc6928403079a0dfc01f89a308ee26a4478899d064a2ffc66480011bf2372c16180191762077c117859b0056343420d8d210a66143c2408d9b049e34dc15382a107ae000c09088b71056029200cc2c30b3a1104415837c802f083461580171352205c6818b9d09c2044c1b68155068e182465a835504a2350c23b899d17fe00046fc8dcb1a3211045d881df0bf2068c05b8cbd1a4a100c5d881df064a332468c8be9045e14a42318b2f001d005e68c8d03173a1384089836d02aa0d1c30489a9196a0d54128899517d22fcc0d180b71a4a100c65e88f1048e205c6a1803f134611dc4ce832517fe33240008df91b96181422081211762077c1178529083614cc0fb8b2f001e0cd420a824f03da14940f982a705420f5c001cd2d1a5e1f6c21484e709ca1734001839c801714b4259800588ca087a000c001134a08044d04001800216541b84001808e196400c820d135200044d389a1125600bc1138017008e19644788829001615942288247119600744d184eb000a23c44d082470a46000c0af803d09ce) (ReplayFast.packedGroup 3 0x19d413f82850ffa23c436382bf04fa080c23780b504ca0222002c003134e26944d189a107ce269c4d081d5079e0dfc00284be8007268429e820d135200044788003029211ca001c20d13520004005800305d209fc0a188f10c09000e4d089a5040200044d4834d11e211cc00489a51a860af44d28003134626a40008151001623c44d08473069a00245978d05047632d46158477102e23044678b9d003a18241aa8251050a0b0c0498df907ea0fe40098d931762077c6648dcb17d2071c65e80b719a2001c664800b135232d4000815117622c6c40b88f11182233c5ce81df069a11cc00489a5000626844d181c7197a)) (q (ReplayFast.packedGroup 2 0x26944d082088003266c00389a50002267c3fe89a9134226540a48520800f26644cf8995099603ba002c82b029500064cf8001133226542ce865903b1000e4d28001000626ac4d48829059205b43b98143105202ba001c9a5000a26a44d08003134e01b2002c005000226a400383791341001e4ce895901a6) (ReplayFast.packedGroup 0 0x266c0008007133e000c4cc89a903fe267c33c859d03820df426a8004800f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080004009000000400008000000000000040008408000410200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080004009000000400008000000000000040008408000410200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080004009000000400008000000000000040008408000410200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 58, 75, 82, 87, 102, 159, 178, 204, 207, 218, 235, 250] 0x400080004009000000400008000000000000040008408000410200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)

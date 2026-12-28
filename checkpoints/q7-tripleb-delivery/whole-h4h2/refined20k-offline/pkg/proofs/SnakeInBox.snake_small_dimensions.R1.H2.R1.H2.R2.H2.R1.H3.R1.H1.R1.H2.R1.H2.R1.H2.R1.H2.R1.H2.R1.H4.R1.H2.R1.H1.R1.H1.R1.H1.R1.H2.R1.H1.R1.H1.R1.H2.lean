import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x153ea028e)) (leaf 0x1762bc558a3)) (.fork (leaf 0xe615c29813) (leaf 0x6704e))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x10c16f) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe619c31843) (leaf 0x11b806))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f63ac5586b)) (.fork (leaf 0x15e27c4788b) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17aeee2a4)) (leaf 0x16e2d459893)) (.fork (leaf 0x109159) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x10d1c7)) (.fork (leaf 0x1d21e434867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x14c8e8)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xee1642b817) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23646a859)) (.fork (leaf 0x1ea1d439865) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x118a2f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc758730c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x10d1ef)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xc217c2b84f) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d239c728a9)) (.fork (leaf 0x2022043c861) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43284d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 46 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 57 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15d6b3294)) (leaf 0x1da2b45282d)) (.fork (leaf 0x1aa1642a815) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be35c69857)) (.fork (leaf 0x1e61ec39833) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xca18c22825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac6686d)) (.fork (leaf 0x13625449883) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1887092ac)) (leaf 0x17a2e45a8b3)) (.fork (leaf 0xc21742d81d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x104a07) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d63346584b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14f86e)) (leaf 0x1822c4578a9)) (.fork (leaf 0xf21642b855) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcf597242))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63cc71873)) (.fork (leaf 0x17627c4d893) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1021842e821) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13623c45883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ae35469853)) (.fork (leaf 0xde1ac3384f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722a452889) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 49 4 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 61 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x149862)) (leaf 0x17a2c4568ab)) (.fork (leaf 0xaa14c22815) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xea1a432863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16224447889) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x181efc2a8)) (leaf 0x1e62d459893)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf61cc3583b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b232462889)) (.fork (leaf 0x1d21a432849) (leaf 0x12581a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x168eca29a)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x2023846f8a1)) (.fork (leaf 0xf21dc39837) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c632c61883)) (.fork (leaf 0xde19c31827) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63d479873)) (.fork (leaf 0x1722644b889) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d239464869)) (.fork (leaf 0x15224444809) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1c234466891)) (.fork (leaf 0x10216d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x10ea1b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(inc h 59 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 52 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14b8e6)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca1a432845) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23bc758af)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2b5)) (leaf 0x1722d452895)) (.fork (leaf 0x1ba1742d81d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1b435865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x151872)) (leaf 0x1622b454831)) (.fork (leaf 0xf21642b819) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x10f1c5)) (.fork (leaf 0xd219c32849) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e26c4781f) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1722dc54839)) (.fork (leaf 0xe61ac32863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x19a2b44688b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1181d3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x87)) (.fork (leaf 0x15e2b45588b) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(start h 2 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1566a5290)) (leaf 0x1d62bc5588b)) (.fork (leaf 0x1a61cc2d853) (leaf 0x73066))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c437831) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1762cc5583b)) (.fork (leaf 0xe61ac31823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e6f52a6)) (leaf 0x1762d459893)) (.fork (leaf 0xf617c2d853) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec3983b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1a232463889)) (.fork (leaf 0x1d21c434865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4c821) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1656c3584)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1ae15c29817) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3546685d)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x19631461883)) (.fork (leaf 0xde1a433827) (leaf 0x120890))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023c4778b1)) (.fork (leaf 0x110197) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee2e45b837)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c54869)) (.fork (leaf 0x14624c41803) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1b42682d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 47 4 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 58 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 51 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x15e6b5568)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1822fc5789f)) (.fork (leaf 0xea1a432845) (leaf 0x11e88c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da3946686d)) (.fork (leaf 0x1a625c49883) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x18bf102ae)) (leaf 0x16a2cc52895)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021f43a85d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12689c))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x150870)) (leaf 0x1822c457831)) (.fork (leaf 0xc21642b819) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa33462845)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4d88f) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619c32863) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63b47586b)) (.fork (leaf 0x1962ac45883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e635c698c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023c460881)) (.fork (leaf 0x1d22e454889) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 49 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 62 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15aeae292)) (leaf 0x15a2ac4682d)) (.fork (leaf 0x1aa1742c855) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c63857)) (.fork (leaf 0xee1cc31833) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1822f45a8ad)) (.fork (leaf 0xda19431845) (leaf 0x11d80a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1a224446889) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1857032aa)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1f61ec3585b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d236464889)) (.fork (leaf 0x1d61b43584b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15629c51883) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x14e86c)) (leaf 0x1822c4578ad)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1dc39857) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722844c889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x1922a444809) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1a233448851)) (.fork (leaf 0xe21bc3384f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622a453889) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 48 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 60 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x161ebc576)) (leaf 0x1622bc4782f)) (.fork (leaf 0xb215c29817) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c23646a859)) (.fork (leaf 0xf21d439855) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11f88e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2bd)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x10215d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x2022043f879) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3746684d)) (.fork (leaf 0x1da1b43584d) (leaf 0x12781e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1776e75cc)) (leaf 0x10e1b1)) (.fork (leaf 0xf21642a849) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021e43a869) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21a433829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1722d454839)) (.fork (leaf 0xe619431823) (leaf 0xb5563234))) (.fork (.fork (leaf 0x10613f) (leaf 0x1d638c6586b)) (.fork (leaf 0x10e18d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ba35469855)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x5702e)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 50 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(start h 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 56 7 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x148860)) (leaf 0x1762bc5588b)) (.fork (leaf 0xe616c29843) (leaf 0x6d05a))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021c437869) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1c61cc33863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1538f6)) (leaf 0x16e2d459833)) (.fork (leaf 0xf61742d853) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1151c7)) (.fork (leaf 0x1d21a433829) (leaf 0x124898))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f899) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x164ec2582)) (leaf 0x1de2bc5382f)) (.fork (leaf 0xae14c23817) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1d432855) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023045c8b1)) (.fork (leaf 0xee1bc34867) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1121ef)) (.fork (leaf 0x16e27c4b817) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14622c41803) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1942682d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(filled h 44 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 51 5 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x15deb4566)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1aa15422815) (leaf 0x15222414809))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1e61cc31833) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1822fc5b8af)) (.fork (leaf 0xea1b434865) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a625449883) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x15787e)) (leaf 0x17a2d459895)) (.fork (leaf 0xfa1742d855) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021f43d85d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a23346588d)) (.fork (leaf 0x1d61ec35863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x16fed829e)) (leaf 0x1622bc54831)) (.fork (leaf 0x1b21642b855) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1dc33857) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ca354648c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0x122894))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63cc69873)) (.fork (leaf 0x17627c4d81b) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1722dc5a899)) (.fork (leaf 0x10218428821) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x19623c45883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023fc60881)) (.fork (leaf 0x1722c454889) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 49 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 54 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x159eac292)) (leaf 0x17a2b45588d)) (.fork (leaf 0x1aa15429815) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61d439833) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd219431825) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14224446889) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1558fa)) (leaf 0x1762dc59893)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b234464889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ea3945a875)) (.fork (leaf 0x14e29451883) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1696cb29a)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x103133) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21dc33837) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee19c31827) (leaf 0x121812))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1722644a889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x15226444809) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e234466891)) (.fork (leaf 0xe21bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1161a7) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 48 4 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 52 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1616bb296)) (leaf 0x1de2c4578ab)) (.fork (leaf 0xbe1642b853) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca1d432825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2b9)) (leaf 0x17a2d452895)) (.fork (leaf 0x1ba1742a81d) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3346284d)) (.fork (leaf 0xda1ac3282d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2d452825) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x176ee62a2)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0x1b21642b819) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e43b869) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a433865) (leaf 0x123896))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13e25c4781f) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1822e45a899)) (.fork (leaf 0xd619431823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63ac7186b)) (.fork (leaf 0x19a2b44680d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1b235469895)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe615429813) (leaf 0x4f01e)) (.fork (leaf 0x15e2b45582b) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 50 5 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(start h 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 56 6 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1576a7290)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xea1742a853) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1762ac4d83b)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xba56d236))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x12223c46889) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1548f8)) (leaf 0x1762d459833)) (.fork (leaf 0xf616c2984b) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d232463889)) (.fork (leaf 0xf21a432829) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f891) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x165ec4586)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10a175) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19631c61883)) (.fork (leaf 0xee1bc33863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4748b1)) (.fork (leaf 0x13225c4a889) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x18628c41803) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e2344668c9)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 47 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 51 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x15eeb656a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca1d434865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x18ff1862e)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3346584d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1736df2a0)) (leaf 0x1622bc48831)) (.fork (leaf 0xf21642b849) (leaf 0x20230440841))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ca35462845)) (.fork (leaf 0xe21a433865) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1822e45b899)) (.fork (leaf 0xce19431843) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15a2444688b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xfe1bc3382f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x85)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 49 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(prev h 63 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 55 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14a864)) (leaf 0x17a2c45682d)) (.fork (leaf 0xea1642a815) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61ec39863) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x17a2d45683d)) (.fork (leaf 0xea19431825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1a228448889) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x15687c)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3a473867)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x16c6d129c)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xc21642b855) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ce394718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xce595242))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b22e44c889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1021842e859) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1101e9)) (.fork (leaf 0x13623445883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21bc2782f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d22a453889) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 53 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1626bd578)) (leaf 0x15e2ac5382f)) (.fork (leaf 0xee17c2c857) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x104131) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d439855) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de39c5786f)) (.fork (leaf 0x16e27c4b893) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x63e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xc217c2d84f) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2022043f841) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3344684d)) (.fork (leaf 0xe21b43282d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023e4748b9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1528f4)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021e434839) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xf21a433849) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1722d44c839)) (.fork (leaf 0xd619c31843) (leaf 0xb6565234))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x15e2444788b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1aa34c62855)) (.fork (leaf 0x10716f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x5b036)) (.fork (leaf 0x1d62ec568ab) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 50 7 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(finish h)⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1546a128e)) (leaf 0x1d62bc558a3)) (.fork (leaf 0x1a61cc2b853) (leaf 0x6a054))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1b235462895)) (.fork (leaf 0x1021c43786d) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xe619c31823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15e27c4780f) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x153876)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xba16c2984b) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1111c7)) (.fork (leaf 0x1d21a433849) (leaf 0x124818))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x164ec2298)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b23544c859)) (.fork (leaf 0xf21d432855) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023045e8b9)) (.fork (leaf 0xde1a433863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1101ef)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc217c2781f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d239c72869)) (.fork (leaf 0x12622c41803) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b43282d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 46 7 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 51 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15deb4294)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1aa1d42e855) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61cc31853) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ca19431845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16625449883) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x188f0a2ac)) (leaf 0x1722d4598a5)) (.fork (leaf 0xba16c2a84d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1021f43d86d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a2334658c5)) (.fork (leaf 0x1d61bc3582b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x14f8ee)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xb215c2a819) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1cc2b837) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x122814))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63cc698b3)) (.fork (leaf 0x17627c4d88b) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1021842c851) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63bc768eb)) (.fork (leaf 0x15623c45883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023fc7c881)) (.fork (leaf 0x1d22a452889) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 49 5 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 61 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1498e2)) (leaf 0x15a2ac5282d)) (.fork (leaf 0xea15429815) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1cc29833) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd219431845) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a224447889) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x15587a)) (leaf 0x1762dc598a3)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d232462889)) (.fork (leaf 0x1d21a432829) (leaf 0x12589a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844f821) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x168eca592)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x101133) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21dc33857) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1b22644b889) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xbe15c2781f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239454869)) (.fork (leaf 0x19224444809) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c234466851)) (.fork (leaf 0x10716d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc214427811) (leaf 0x110a1f)) (.fork (leaf 0x1111a7) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 52 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x160eba296)) (leaf 0x1622bc558a7)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca1d436865) (leaf 0xc4581300))) (.fork (.fork (leaf 0x109145) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2b7)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xba1542681d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021fc3783f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da3346288d)) (.fork (leaf 0xda1ac3284d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16a2b452825) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1518f2)) (leaf 0x1622b448831)) (.fork (leaf 0x1b21e42c857) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d639c71863)) (.fork (leaf 0x106a0b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219c32829) (leaf 0x123816))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1722dc4c839)) (.fork (leaf 0xd619431843) (leaf 0x11a804))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x19a2b44888d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b2354698c5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12a824))) (.fork (.fork (leaf 0xe615429843) (leaf 0x4e01c)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 50 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(start h 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x156ea6290)) (leaf 0x1d62bc5582b)) (.fork (leaf 0xb215429815) (leaf 0x79072))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c428831) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1c61cc35863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x10d18f) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x154878)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf617c2d84b) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b232463889)) (.fork (leaf 0xf21a432849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f891) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x165ec4298)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x102175) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023c4748d1)) (.fork (leaf 0x117197) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x18624c41803) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c2344668c9)) (.fork (leaf 0x1da1b42682d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x16e2bc53827) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 47 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(inc h 51 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x15eeb6294)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xea1a432825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1da3945686d)) (.fork (leaf 0x1a62cc49883) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x18c7112ae)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xba16c2681d) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee39c53867)) (.fork (leaf 0x1021f42e83d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba3346588d)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1508f0)) (leaf 0x1e22c457891)) (.fork (leaf 0x1b21842c857) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1e6394718a3)) (.fork (leaf 0xee19c2b837) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ca33462845)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1e634c59873)) (.fork (leaf 0x14227c4b88f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe619c32863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 49 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(inc h 62 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x15b6af292)) (leaf 0x1622b45282d)) (.fork (leaf 0x1aa1642a845) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1cc29833) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xea19431845) (leaf 0x11d88a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16228448889) (leaf 0x125e44486))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x185703604)) (leaf 0x1e62dc59893)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61b43582b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16629c51883) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x14e8ec)) (leaf 0x1622bc56891)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1b22844c889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x10aa13) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x10e1e9)) (.fork (leaf 0x11e23445883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1722a453889) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 48 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 60 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(pinD h 53 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1626bd296)) (leaf 0x1de2c45782f)) (.fork (leaf 0xbe1642b847) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1d439865) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc658523e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2bf)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xc217c2d857) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043f861) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21b43284d) (leaf 0x12789e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x152874)) (leaf 0x1121b1)) (.fork (leaf 0xf21642a819) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021e434859) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1d21c434867) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f22e45a899)) (.fork (leaf 0xe61ac33863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x10813f) (leaf 0x1d638c5586b)) (.fork (leaf 0x13e2444788b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1aa34c62895)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x5a034)) (.fork (leaf 0x1762b45588b) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 50 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(start h 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(pinD h 57 0 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1488e0)) (leaf 0x1d62ec578ab)) (.fork (leaf 0xe616c29813) (leaf 0x72064))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021c437851) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe61ac31843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17def42a6)) (leaf 0x1762d4598a3)) (.fork (leaf 0xf61742d84b) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1ec3985b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x19231c62889)) (.fork (leaf 0xe21a432829) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f899) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1656c3298)) (leaf 0x1de2fc5782f)) (.fork (leaf 0xee15c29817) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ea1d432855) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde1a433847) (leaf 0x120810))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c4778e9)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xfe17c2d857) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239c64869)) (.fork (leaf 0x18622c41803) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1da1b43284d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 47 1 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 58 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 51 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x15e6b5294)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1aa1d42a815) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e61cc29833) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1822fc5b89f)) (.fork (leaf 0xda1a432845) (leaf 0x11e80c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da394668ad)) (.fork (leaf 0x13625c49883) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1578fe)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0xba16c2a81d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de39c53867)) (.fork (leaf 0x1021f43d83d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12681c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1706d929e)) (leaf 0x1822c457891)) (.fork (leaf 0xc21642b849) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d639471863)) (.fork (leaf 0xfe1dc33837) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ca354668c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c4d897) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63b4758ab)) (.fork (leaf 0x19626c45883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1e635469853)) (.fork (leaf 0xde1ac2782f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023f460881)) (.fork (leaf 0x1d22c454889) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 49 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 54 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15a6ad292)) (leaf 0x17a2b45582d)) (.fork (leaf 0xea1742c855) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ca1a432863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16224446889) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x184f022aa)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1de3a473867)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d234464889)) (.fork (leaf 0x1d61b435863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ea3545a875)) (.fork (leaf 0x16629451883) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1696cb594)) (leaf 0x1622bc568a9)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x108133) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21dc2b837) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x19a324628c3)) (.fork (leaf 0xee1bc33827) (leaf 0x121892))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1b22644a889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19226444809) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e234466851)) (.fork (leaf 0xe21bc3584f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15229c52889) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 48 5 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 60 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(prev h 52 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x161ebc296)) (leaf 0x1de2c4578a7)) (.fork (leaf 0xb215c29847) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d439865) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11f80e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16e27c4c897) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2bb)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2022043f87d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3746688d)) (.fork (leaf 0xda1ac2682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x112a23)) (.fork (leaf 0x15e2a4538a3) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1776e72a2)) (leaf 0x3603c0588ae1582a048030)) (.fork (leaf 0xc21642a849) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e43b859) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21a433849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe619431843) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x10413f) (leaf 0x1d638c658ab)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba35469895)) (.fork (leaf 0x1de1bc2782f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x5602c)) (.fork (leaf 0x1762b4558a3) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 50 6 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(start h 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 56 7 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x157ea8290)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1aa1742a853) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x107163) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14224447889) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1816fb2a8)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xf616c2581b) (leaf 0x20238440861))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1d239c718a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1a232462889)) (.fork (leaf 0x1d21e434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c48821) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x14d86a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x116a2b)) (.fork (leaf 0xf21dc39857) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a631c61883)) (.fork (leaf 0xde19c31847) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1422644b889) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13224444809) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1a233464851)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x128820))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 47 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(inc h 59 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14b866)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd219422825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16a2644a893) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x2b3)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xfa1742d81d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21b435865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x173ee02a0)) (leaf 0x1e22c457831)) (.fork (leaf 0x1b21642b849) (leaf 0xda19426845))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xf21a433865) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1be27c4d897) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xce19431823) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63bc758cb)) (.fork (leaf 0x19a2444688b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x10f1d3)) (.fork (leaf 0xde19c2782f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7)) (.fork (leaf 0x1762bc568ab) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(start h 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 55 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14a8e4)) (leaf 0x1da2c45682d)) (.fork (leaf 0x1aa1d42c855) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61ec39853) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1d432863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1a22c448889) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1568fc)) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21742d84d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x102a03) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x16ced229c)) (leaf 0x1622bc56831)) (.fork (leaf 0xb215c2a849) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ce394718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xced96242))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1021842e851) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1111e9)) (.fork (leaf 0x19623445883) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc35867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023fc778bf)) (.fork (leaf 0x1622a452889) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 53 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x14c868)) (leaf 0x1de2bc5582f)) (.fork (leaf 0x1ae17c2c857) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23646a899)) (.fork (leaf 0xea1cc32855) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc758723e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xc217c2d81f) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c728c9)) (.fork (leaf 0x2022043e841) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21b42682d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17a6ed2a4)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x102159) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da39471865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xf21a433829) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd619c31823) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63ac6586b)) (.fork (leaf 0x15e27c4888f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ba3646a895)) (.fork (leaf 0x108a0f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x6604c)) (.fork (leaf 0x1d62b45588b) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 57 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3aa41458eaa85f741ec83e8b8b18050be647788eb182d0bde841866d21090bd64298ca710a10bce5388a6f02290bc61dc8c0085df396c738402d805a2fca095c12b17e90a0e5098c02841f2e74141420997f2083c62a820885b741a40a8906a85b3318c15a42cf825a2fd2166c11b058f25845094127926a24e40cc40a997ea30dc09340a7814e02a45fa42bb9f363ec2158d005029e401a150d08705410ab65fa82e5024d0aa646e8bfc82a7054c84842a182a6423a14dc4d518010a6647188dc851b0a345fe429589263012149cce5160d0a4681f857520810a3e07380e5000e21644a34153a116054c846428d97521f244694287978a2f82141cba5182d0a0644d8899022909fe6438492841f083c5fc427d97fa237466488d484f7212c65d884c84ef12446024275892a301212ecea905023aaa127c24f1805096e2b28c770acd0966600825718ea0ee212bc3bd1801095617282bc84a70da41b1811284a31cd4601420984122fe2126ca2f0499093e07d8a0f049b28cc08d424b8e6a2fcc0858249826204cc08b424793b6277c08a40fb9806282c07d8a0e84870f0c1e48116845342b485e4195832a3c32112c1951e15088e0ca8f08843f0654783421d832a3c120abc1571c3908460ab8e1a841b055c70c420b82ae385a102c1571c2905be0b78e0e840705bc70641ff82de382a0fec16f1c1107ee0b78e0682e705cc6f841f782e637ba0f9c1731bd907be0b98dea83db05cc6f44191832236320f5c1911b1507a60c88d8883cf06446c3416d82da35aa0bcc1791ab507460bc8d58830306046a6415f8302352a0adcd3d02b6057c69741cf82b634aa0e6cbf10fa1072e5f88708830f2fbc0c340ab97de02aa0e4c4ad18090706195896d180d06e65fa80a509a6048a0dac9e7180a132424841b387f6044a0d6c7bf10a506a660085e1034f0d1c1da419d90ae1eac416419b8f161e3460b4199824e2fd20cbcf211e460d2460041959e02000478141939be61ecc6fa418d91c2238c47288e7023627444ea8c16830b08145fc418394f229ec08a403997fe0e1c01c838e81531d140548bfc82e737940928de682df380c702816582ca1f2c5fe818482cb2fe40c1415d9be631446fa41599c3e38840d981bf17ee1fd45fc41579c220534709400b9b22002c0c781911b96055c6be8d8d1b3e002c6e68da91b65055e6dd8db91ae630ec6ba400b832606540c88d8f031e36040c68d7102f235840b9815902ba05940b78157001642ec85c8cf08017002c67f415782ae34320b7c16f1a2d05960b28d2482bb057469a415982b235120b9c1731aa506566d18d90832736a46db415b82b6346408f8d1a82b7056c68e41919b0604ec6c2418f82da06346b7416d831e06440b6815f02b634fc6a08d391a5a34bc6948d1d01a2346a0c8c1811a9d063e0bc8d5c831b06340c081731aa106360bc8d5e8303351c0018d4882f335540908d5682e705640b68d4282b305740ac8d3282bb05940ae8d2282cb05bc0b28d1482df05bc0b990b9216e33ba0b9c00b19f905be0ab8d0a82db05640af8d3082b305740ac8d2082bb05940ae8d1282cb05940b690b7216a33b20b6c00b19f505960ab8d0882bf05640ad8d1e82b305740ac8d1082bb05740af90b5216633aa0afc00b19f105760ab8d0682b70564687815b02ba42c48578ce682bb002c67a415b82ae340a0acc15902b642cc8588ce882b7002c67b41599a0a055e5f78d0080172fac67940098012328c00541558012328400541538012327c005415180123274005414f8012323c0054007801231b40054005800a309c003414d800a3094003413b800a308c0034003800a308400340018002307c00141258002307400141218002306c001411f80023064001411b97e22fb4609411797de2fac608411597da2fc4607411397d62fbc606411180162fa4004410f80162f9c004410180162f9400440fd932a001a07dc991000d03e63f4800681ef1f9c00340f58fca001a079c7df000d03be3ee800681db1f6c00340eb8fb2001a074c7d7000d039e3ae800681cb1d6c00340e38eae001a070c753000d037e3a8800681bb1d3400340db8e3e001a06cc719000d035e389800681ab1c4400340d38e1e001a068c6db0005033e00386d90009033600386d70009032e00386d50009032600386d30009031e00386d10009031600386cf0009030e00186c90001030600186c7000102fe00186c5000102f600186c3000102ee359800881731abc00440b78d4a002205ac67b001102ce1af800481630d6c00240af86ae001204ac355000902461a68004811f0c14004408d86060022045c19d000902260cc8004810f0654002408583260012041c191000902060c7800480f7057c000407982b6000203bc157000101d60aa800080e70544000406f81860012036c0c1000901ae05e800480d302e40024067816e0012032c0b30009018e058800480c301e4000405f80ee000202ec0750001016e039800080b301bc002404b80da0012020c06b000900e603480048053019c002402780ca0012012c0630009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x417a16dc2db20dd0d9e1b3906506f241721b3c2db20d90d8e1b1837b20050d8e158900e844b08941bd9000844b0ac4806422384460dec7fe42238562402210fc21f0446065c796422386fe3cea10fc37d1e910836106821f032e3caa10fc37f1e7108361be8f468417082c10681971e5108361bf8f3684170df47a241ff83fe082c0cb8f2684170dfc79a41ff86fa3d0a0cac19503fe0f1c77841ff87063bfa0fec22503fa0f1c77741fd87063bf20f7c22303de0f1c77641ef87063bea0f3c21f03ce0f1c77541e787063be20e8c1d1041a06046fd81fe83a3056471341cf839e082c0fe81ef1bf1073e0ac8e2482bf079c1b1836703a2057c0e7838a88f71ed45fd44799fde07247f6435d91c22ffc47288e711c6046c1ad835c8623290418843bd9f923f2c1a683bc86bf2fe442b835e88ef05545e08bd882c30494277816702c10c0e59a8b3b060615a203ec121014601f2143c04f180100260048286833b06745fb446590ca08bc6e88dcf0f120f3c0a08bf288ab115463b845688a7116461c845288c70ad462e82b8815302a40954461909e2fe222fc85517f1117646d8bfc889b235c5fe444b917a2fea224c8bb17f5111646c8bfc888723545fe443f800e251a21ec85117f110ee4298bf8886f20bc5fb4107820e2fca21ac499180910ce24b8c04886304ec3af4315941a300a0c3c165030d02ae05380aa8003000418a442f941e300a216c9c917fd10ae4e38bfe885304940b0414f829e139a213c14d0fd51096090807c8217042c5f9410382062fca082c10517e504260848bf2870f0e1c5ff4423823e00aa1c2c38517fd0d86002836088431504603441f8a7a301a20ec53b180d106e29f8c0682a305443064207840e2fe20f1c1e317ed07760ee8bf680e3000c03841d983b22fda0efc1df17ed07860f08bf684f309e45fe430d800e0c321dbc3b718010e361c68bfe87130e245ff441990562fda20bc82d17ed10564df8bfe882727045ff4411938a2ffa1dfc3bf18010ed61da8c00881f22e45fd440d96e6302a091c12317e9102e3bf8bf48813048439644078f062fd2202c77917e9100e3be8bf48533002435a41f397fa238c13e41e9856a0adc6318bfd110a1ef414c403f97ee1fcc58f882a807b00fc01e8bff0dea2fda0c0c1f303d237646ed8dd11b9e36a45f981391b7236fc6d681811b2107a60f48da91b5a06046c8440185be0afa0edc1db17ed0ffe335817f02e50fe6258827487eb395442f8e5687e7002434586b4825304a45fa41ad97f2215c0d643f18096045a1c5c38b1a750bee17d908087df0bec83f41e983d237121b3c3671acd0d8e1b18d7687db086c4378bf887d7300c4b38a4914150fa64268bf887cf270c5ff43e5a0c2418c2f843e38bd6176460a43e1980612ac2588bff12ce284a1efcf7707963de21eecea911d23aaa1ebcfc9146a3f2a04acbff070e02541c443cf90da08dc08d83cd800a045a1e3cee705c63b921e2ceb71d723aa47558e9d18d23a521deca39182d0eee05380a30773234c5fe43b3980a12421d8c3470ad10ebe0be817b17fa24ac5fc43ad98020d942668348874f28c45168c16874b301c19185710a790e865f9810b1856041a1cecbfd014a0e6e3358272872b267c37889c085d71fe43ff811485c70b8c1758bfd127a2fd21c9c2c505690e3e5fc87c906150cd61dd8c00831f2034407811482e717bc19a416f823e1baa0b6c809100604520aecbfd0f82238c46b412d97ea066461c812c82af3ddc1ed8f78801705741c7815702de05e47008173001636440b68d9b1b5236c2005cda9031e36cc6e4800b1bc50e3e0ac8e2a82bb38fc71e838f1c5a0574717438f82f237f4101821103ef0564714417983ee0e3c0f48dc902f2063c6da438f9bbe07a46e18db91b7637746e88c4d1b9d07a60bc8da91b6106060ad8d9682f3056c0b68d9c82b707a41c7839302f206041c5815a87270d9c6b4438f86c635e21c5cc01071e0e2c5fa8d390e0634da1c7cbf91a72015c69b438b9a6e015469c43839de6001c77a437f9e5e0014798437d98023cf460283771e7d0dee7fc829b1ff50de61bd8379180e416c594905886f72ffc1bd8379180e4164595905a86f72fdc82c85cb20b50de682c830f20b50bee17d8c0a83d742740aa909e8323429400490a6831f05b46d0819106c6063c6be416d83d60de41b3816c86f30d8c6bd43679ac62fec6b2825084e709cc5fe43639ae6029c6ba435f8f7e21421aec96113910d6e5238a45182d0d66000836b063a0c521abc8bf17f50d565fd8b89117503b681f857b208103a65fd80ed01d222ea1a9cbf9109e03ac06d811a86a32824601434f916e2fea11cc239182903ae5fc830b01d6213a1a6cfc91f96290460141cd97f20c2c427816501d607321a5c23703b106ce1fb81b2869330041218117008e096219ccc0b14d90cd61a3855e865b20a45fb432b980a133424a4329849200dc082432782fa09ca192c5710ae6045a190c9cf13b2046a18fca0b18050c6e81f8ac320810c5e1268451062728f4521811a862328f451c8a430236219c60b430f8b8e2c845ff430b90962fe2184cc070ae605a429e4307980e15cc0b4853e860b207c0ef8c5b03b10c0e1a38c0086030cfc2b882ff8ad231542b1419f829a15cc0b4822f033d015602a8c0085fb0cfc23784508517)) (q (ReplayFast.packedGroup 6 0x301c80f8bf71c5e0d4c0c081d11c96002c73284ad1cee12d474581951d42130475b8ecb03fa08347ac8f6f09860aec05685b909ba139427381cf1f0a3e647d68fc11faa3f941129019204e164483841f38cda15f20c5c18b02360ccc51e847c83d339fc74341cf9eee055c1cb83250ad102b60f98bfc81572fec2ca850c80f330045fe8c05180612bc2508c0b0b3e131413b857d17f62ea41a3866d089e1164053806100ce168c03b80790ac6157c05a80b30bde17ac2ec83e317f2160c15b81e905ae02ac05681cf062611f22e1c66d03c517065fc8bfd0f7a117407a843a8b7f14345fd45bb8b6e0aa22dccfc906263f2a2dbc0e101ba10ba2d9c28301c60c7a2d5cc0714c1169e1a2855e83e71ef40f9456f8ca615bc2b145a585960b145fb8b1f0339168e1ba83710225167e5fe8bab0af9167611f82410225166e16b82b68b330b140d182b68b2f2fec2cac8e306ad164e72a88651cad1646818829109e240dc823853e8b1f3fb42808fee8b1b3c3c0e08f108b172d4c583453d8ade14f22c4c501049d161e75488f91d5516166038a608b070b241618c148aff0924082457d881a33922bdc0d50875150e27184ff09ca3f9427382250a8515e6053844e8aa323842a8450d98062ffc16582c50a1a2fdc08d8b1f0aef258421680fd050515ae08d82c7947a0b1a289cbfd11c6144a2aec25102050d5e5fd82cb058a0d5c3d58bf6828337446e78141028e045a2aacbf505ca048a2a8c8e7182d10967e08fd480ff01fc21243539bea05ac6f940d78192031406b83528a170144285403f807e0cb6658832c81b72ffc16582c517ee1bcc58f841101b2036c4ad82eb0659153e5fb86f3163e216c196454389e2406429f8541a04e40dc823453f89460dec0a983ef03ee0a84108453d8ada305229dc8e5023514e60b2855e8a6f0b9c60a4295980a10cc63e82948a6b3a1c74e441197fe1bcc58f83e787ce3334208453391ca1112298c0db065914b6377816e8a572ff43de88e308b903e607c80ef08b9104e5ff8b17059b259c06cc41301b210b2127cc03049e093439982cc8a4b300c4b38b93063d148e2eb85ac8a431fcc405839317ed147e16182d3057114765fb8003046e21d228dcbf505be048a28ccb9718050fae6018b9307d5145e0e08c028a2b0454073816e8a271f0422e443f94f2060c0c7816e83c7157c2278165014e09f20e2c9150fde24420e1cbf703ba313c0f1414b838607140d941498296052460a40e7900a200408a40e581ca039c21f451189de13b4089438d94fa302a1c4c38918de0e32287c9150ffa2442286cc030e66112c073842e8a1700bc0d284228a130d1400042178426085c08b450789921272282cc0b14c1140e3b084088a03292460141c1838225a45ff44ff9fae3ef47cf8fa88797273c1e58bfe89fb15bc329856889f719ac0be855e89f340848194223a02a3fc411144db9f9a3f7a24fcfa51f71126e7be8f92832f065c7b344999ea23d9a1c1cf511ed90df61c1837c892f3abc76144959d5e3b22249c2531d3112467418e98891f3a0c74f4205840a39c20acc1591c9912267198e4c878f0564723437f9c66391a10ec1ff093e3f3a0ffc1ff09363eea0ffc1ff09323e9a0ffc1e7092e3e520f3c1e7078e3dfa0f3c19706fe3da20cbc19703ce07fc10e8f16832f065c7a941e78902079c24a8eda89030e2c2498ec487170ca42488eb08653094c2478e9a84a7094c2448e8484a708141c58e72840b07ec1028e5c83f705640fd8e4882b307b40ac8e348057007400d8bf30651003e007800d023e013c129802a879f219411783ce82ab246c0aa8a47165a2e445ec447f976e1f4a1bccbd115b50cce26d848085f7136c199423d8d4208f2114c69f0c95073e34f847e82b7056c6df81cf06f2375a0f6c15b03da08a46e042db85b60bea251c4a305f513de81e904c89eb40ec82644f3a07a412a278d03b209513ae80d902c89cf406c81544e59fd20d8a271cfc71fb513867e28fda89bf3f1c7ec44dd9f8a3f6226ccf9b1f6513567ce8fb0899f3dcc7c444c79eea3e22261cf751f15130610f8f5c832b3b3c0ca44b99da2065225bcea71d7512d67528eba89673a9c75e44ad9cf23a3a254ce7b1d21002e0058e68894f002c733415b894e056c6cc44a79b2a36ba0c8d0950321084684981908407425484c41f7a12642620bcc1791ca107460bc8e4e801705e40058e528303074471b4179894e07dc1088203030205e46ff44a783a238ea252c1d11c71064684b819082a742240a942fba0ee0bea1f7d07507dd0b6e82b82da8947415416d4367a0a60d9a1bdd05106cd0d8e7fb8362844b3fd411242b19fe60ac41bd8ffe85630ac4805449f9f6e126e7d184999f22125e7bd83c79eca0dfe0cb8f4e843f3c7c10f420d9e3a0832105cf1904150df678a81fe832f08741be837f1e26065c792437f86fe3cca1bec37d1e810656771819483fb3b840fe41ef9dba07ba1c1ced903cd087624a821d07063b5c1e38ee887070e0c77b44959d82124e75684919d2e123e74084899cde0e2e72c82059c8a07ee0ac8e3083db37540e7415986f2056410281fb1bee374c0f6415982b2388a1bccdbd045336546d5415f9a52057a0f5cd2702bd0646114819103d6428a0c8c191215508a6114837903d642821bcc19121510b6e16d906706f2) (q (ReplayFast.packedGroup 6 0x4c404d81288b5f040c03481048a4716bc291453f9caa395c1178237022d13de2698479814a113a043c1db010e07721f2c1650f92158a1e3c135026e3052059c0b3022d071649781c480af015c6004357a06213c425181530b2240dc823837b07de0a845e685cc83db056c0f681391b710c6e0a6811a840b08141f28356840b301c1f2903909ee0c6c29f415f832639045f9815f1b520f1c5fc82ef0b860812224c3e508f2173c7c38f991f0211222c8c3e50b2118661f2853e89cb11e427242238b9e11e411142b188f20ac2252c19309490df62c6837c84171634105438b8326163c1c58ec8841b163410644c18b1a13020e8c19303a106060c9818082b3163c0c9815882f3064c0bc41978b1e064c2c681968927064c2c784928653064c2c7832883ff163c2c6819303fd079e2c781930b1a079c7c946178b1e064c1e344818326163c24046158b1e064c1c58ec28c27064c2c7820483f7064c2c781fa83db064c2c781ec82b7064c2c7815a84a7064c2c782531d3d12b600584ac8953002c25444a387ca128a16dc3e505b50d9e1f2836686f70f941bd44eb8b9e13aa273c5cf09cd089623c822486c711e47f583628c23173c80b460f8b9e4062306c11303660d14227460b83b600a40f04609836e06ec0894607878a39f4743460591fa23e408d4603898a09da300cbf509a604a40cc80a1009e044a2ffc92f100e2442084c1091852041a2fec315199a10ba2fdc9e313ca04522fccbff00620e22238c46908e23052128c25117f517de1b5836f022517d60d583928be72fe4497845e8637411c824831b206240d22f6c2df057117a62c7819303f60bbc10283f51c851796121833d077d178e7b18c011f0a3e1c2eec3df1ed63d2c7aa45db9f023e0c1ef8f4b0931175e0a983ef05421732221c44319860ee22e9c92d112a07aa2e4c88517f5129e255827f84fe09d2005c193094e174c72085d10b92002a2e9c1d1001517460798e2c8b9f40441c641939be6173c6f98df50ba2064c5fd45d182d62fda2e7cc0708f637d21f2c3e51801163e0af8bf28b1b1634601447988f2163c5ff45cda13606422e4c18102f1171e0328063020d02ee2af8563017614f2205c1af081506c60d885e10b59170e1fa8e2e8b7f0d1c2f0855e8b572fe43de859f90ca10ea2cac1af0809010e021802d0845162e2f985e3160d04e66e881391b9d16261a384c508b115de601857717fd15ee5fb885b007f1fcc01f440b809e1016017842281a7102c06984048acf302c5d5857c8a9f2eac33684588a672ff439b85328a871314600453196520c3c603452197ee1fcc0ce451f8686000213dc27b17f1025e192825a80ff025c03f45138f0e1e1460b450d980a0dcc23bc4c50765112e5fc88570f7a117a045c08b022d11267cb8faf1f82150a21bcbfd1752144a20bc3d1022d06765fb88570f5606746528436882716bc60a407580ea0a54600441190ae046a1abd03909ee14fc823829086a740d482142279caa089c72b432f82ea15cc12d431382ca117217bcea911e23aaa16ec3f51c860dfa165cbfb11ca1ccc15acbfb089232c422541eb8e7a0ee20adcda902b5057e0f5803d02bd086e7aa8f6a841f39544388e5681eb2fdc0d1807881e7395410d8e5681573f2423a8fca80f32fdc08b8217006a070a03acc0b180a300c03a8c0100f2131413b80ab17122fea055ca6d09562ffc28080ab17f2148407980f5041e16aa0c5c66b068e113c646845a81eb2ffc0c585be81e7300c0798b8917f503ce60184ab17fe14040558bf905ba0ad4079820f0b5503ce5fc8b350f7e06b421d8bf701ea03cc0d585a300fa0b2c5fd42dd8b4a2fea107c3470cd612ac5ff850101562fe4262851f095e128415c82e10a7a0c0c05a8269089e083c5fd40ab980602ac5c48bfa859709441aa42b382ca02d2107c2b905c212ac5ff850101562fe4290851f180612bc250820f0566083c15c82df17ea0b842558bff0a0202ac5fc85210a3e300c25784a10dfe1c042c485ab0a7a02d40b2843b01ea03cc1aa873103050ace075830b0b12059420980b50a7a301a107c66f0af902d62b18c750acd02ae6018bff08c60b742cc82cb05662fdc5fd81bf163e02ac28686f30a621042055cbfb17ee0b2c1ab87ab01ea105a03ccc05047e090410740759806302c03a8b8917f501d66008bfd180a12ac5ff85011806302c03a80030826301c03c80ab17f2148405a857c8383300c0e08beb065d083e26285a304ed073e196841883170b2c162854e81b739544368e56816b2fe40018bab175213141a3866d089e116403383250ac60c0c0b2857b061502ae5ff846305960b1406d8bfb17ee1cc458f8411089611dc4ea89d111c2083c2be40799816301426282770afa2eac5d483470cda113c22c806100ce168c19280770ac501d66008bfd180a12ac5ff8501181601e40558463056a2fe40e78b350be22fec5fc84ab17fe128403a8bfd0a56238c5d584c5068e170a03ac589098a0d1c0f98bfd1806113c22c855f0ad2078c0338075010a061c05a80b311ca062a0e7cf6300f230142558bff0a022ff4055846317f214847208ed31802163c7cf8c031e96302c7368f8f1d7e15f45fe8bfb07ba39f41f28e930b1a40447ee8c0517562ea47da84c5068e0bdc3368277089e11641b980a700ce413c2c58b17163e) (ReplayFast.packedGroup 6 0x11220afcd910da6057a2f4c6d31b2217a2386c6d70b21126e340849a87173644369838a89b31a0426c42bb8d020aea0accd9102b1065e6c886d3032d124e6c886d309250ca66c886d3065107fe34086d31b220b440ff46179b22185a240cd910da6120230acd910da61852309cd910da6184a0fdcd9103f5056e6c8815a85df1b4c17742538da6364412944ad8da612b2005c6d3001639e474841538dae054a150c6d705411c263408f968e0f1b4c73b47058da639d2381c6811f311be65fc892f0def1c0433746f5899a09da29dc8e30a7500ce019800e8853059c214404d806601320f3c6d30d0236447b181e68baf1b5c16d85d68ddb05942df46eb9d6a39fc24846e98da6364430b82ef0ba2184a373c6fb0a591b9624a81ee8dc7059c01446e197ee00ec5fb81670dbf17140ed450f925a21f428746dd80da012c31946db84860e2236cc6f30235058e0b8816308511b5e841866d210912a63698e7709510f1675183c48dab05943368aab01690a26474828917f91b4e73582451cd9181e5fe8e951d42181a1e5cf7707963de2280c50117fd1b4602081168d9f18ac81b46c79cfa1b1a366c49706f91b2e22b8c3d08b11b2675482851d551b1e74385408d8b301426682748d87301426684348d8336440f646999d123a7434c46bf8c223dba35ec99d133e045235dc1130146113a069c24d142e286c06944bd980a12f435cc4a104e91ade5c4888303e50c6e2378a3d06350a0633581f305022ff223cc66b08f11ad61a3866b09ed1ace0f78eb31d8d1ac60be816083df0b440f7437d85a20df20fec2d103f912e616884b8832b0b440ca419785a2065a0f3c2d103cd15fe5f980870afd186630c8c028d5f300c128861997120c7a193c327047e2ff218dc31b022d172e29885cb17fd0cde403892f08c108de19b8000809b01342114235806a08dc11a44d5814a18da033c45900ce113a145cf551ee21ab42618f9909aa3eb426e8fc109ca3f54278865905161862356cf710bc51aae5fa80530aa91aa67ea84ff0d4f0f5c7da41e99d6e0f141ee81e88d4b2fd4029812c8c3f0adc16c861e8d4702ac2dc800306491a866058897178e2e9420640e381c6280c4ff80fc8c0b18145fd469f9caa21cc72b45878b0e2fea34cceb51cfa124234ad01d20451a4e7bb8f7902ae105a0b5c16b17f517b644581c484f317b45fa427397fa0b7c13c808304e502160428568871f1c041c7469190ae106204cc099059d1a3e60083bf18620cd2345c88f11220452344cf7706423de2213c7ab11c6215c2134687980217bc02983b48b970c3c2e58c0716322fda307c0a50992113a168ced505a23b4a0bcc60f02f21a0c725417982f2398a341ce551cae390c6308e408d033e3c3348f8c8cff1e243c7811a8cfb2984603467b895e128460a46798ec21d8c08a467797f62e2444182b48ceb05cc2f783470ac332442b046739c5e12245fb8e5f1cc203cc720837e8ce30b1416cc2d9056d10be21785fd039307245ff466f97f205b418540579fa23f4c1eb8fb5093d015602b805517e919a61fe8c04871f2fe449a838e896f0e542fd44b3896e12cc7548eab1d423a546348e928cc7004400b81b30682131422746618ec21d8c0c144eb980a0fdc30144e79eee3de41ef89d717fd00a6603841f03c2076c014832486c70d8c275420b86c6139a0f7c1ef041507460e88e628c1f05e473244eb8c1e13aa158c60f2051087e1588fcd1fc50836106858d043e3d7a32fc20d1eb518461068f5885630ac430842259fce089232ecc030b7221ac43383bc8be317c460042d18cba0b445f9465d97ee24745fd400996720022324cb3518020d1c2f8855e8b03301426283650869140e44487310a050e561ca8bfe8a33146432440eda07e410407685808bfb17f460145d384820fec03e43e78ba62ff21acc3e717fd0d1627683f7068a0d621c4c38917fd122625284888afb15f4605444388862ff232dcb89081919667f282248caf302c53d46558376194602884228c9f302c4ee8b891106159a325ca6d1815191e2be8c0a869f2fec1a7840e85e7133424e40c3818602fc179464597ea04a4617812a89cb139427343d587aa0f6460a464383f6184c17780f31c81015e02b870317f10b3e5fa812918620b3a320cfd10c7f18447f082b0855b2fd402982ac8823216c208463d925a244231dc021003e05045f943d99eee0f647bc43d59ef23ddc1ea8c0087b30f6460044db89b6088a222c445196a113228cc51917f518e62b98177016918de5fa82df025118d60d581af022504260848bf2869f330c1a7437786ee300209fc53d027e051419246338162045a318cbfd1d260f742a0ce9d1d6507b65f98da903d90a2e3078540801324fc004425d8516097460a462f97f2215c3de843a8b632fec47182b4882716c420943c59d720f147498e9c8b03160460a432797fa19ac193462d9d521814755423597ee0b140ee4231846208d460a416b82d61ecc5fb462b8c1e409a314c0470151189e001846f022d1896124812c8c4728f408d46219712103a044c171085202242b1461f85c6117230ec1350619186e17681848b9f2fcc48a891717ee00d408245c997ee05ac0ef447b83320194091416b82d611ec603442d97ea04a40548099008e0c9207ec42d01b203f408d42458b9209145fe45cd97ea)))) (q (q (ReplayFast.packedGroup 6 0x36c60380390cd62fdc1a384c503da06ac0d7876109da038a0f6c1ed1c5e301418d80db203e301c0c0817909521c1c73e8e8b09663afc0ca86730e0a3a1c1e28ecb03fa08345f9803920e2302c5fb838d1fba0a44162866b1f6a413c31c83570cd618e41488fb5209e318c3588f9f01c60dd4021802f040a16521abc2bd048208fc2d180e3008600bc2ca8f9f04090c6e6058a6c840b190c1d18f771ec6133c15d84dd09ca0d5c31586591faa3f047d687031f0a3dbc3088f4b0b8a055e255839081c719ac1a384c50a3e0dc435d40db9816298202bc63308b100e68388e2f030205e43838e7d1d163afc5fd904f17fa3a4c1ee87831d4240c475b8ecb03fa00e406d8bf303da19cc3828e870c623b1c0f7865f00ae301c80f82911fba19cc3828e2f030205e425484b3032a3a4c7508eb71d9607f41068bfd17ee30047b185ef094e2fe47208f4b06fe1c747cf83ca80af3afc6058b891106191c5d28b9d0f0641c435b83dd171229947ee8c0512ce2c5c717818102f21c1c7458ea11d6e3b2c0fe865f095212cc0ca820d1f6a2fdc8278c011ec617bc7b78e410986178c1bf8f9f05761c0c7d68fc109c6129c7a5805706fa125c24882ef1caa395c2c983ed10d20f841ad827f0a4a0a0c1bb80e280af3d8c6008fb50bb612643848fa909fe3ef432c8363040a18fc02b8fd109363f247e580ab1eee3de40ab89d906351ade5fc85ef1801129e2538c048a0b2fdc16281a3060201e2245ce551cae14fc119846708da0f8a06dcebf17f62ff41ee8e2f030205e43838e7d1d163a4c7508eb71d9607f40f686730e0a3a1c3188ec703de197c6058c050a0a301c148901f0d3a12a42598195041a1e0c81890711f6a413c6008f630bde3dbc5fc8e410986178c1bf870309b23f747cf871b1f5a1c247e085db09c60df4272849706ae124431582ef0cb2164c06d85b91fa90cfe60385c5095600ec1b2830904860e4201cc039180a2fcc5ff84ab04fe0d94600404b8d46166c0b880b480733afc5fd8bfd07ba38bc0c081790e0e39f47458e931d423adc76581fd1e9a18445ff838d095212cc0ca820d18161e0c8388fb517ee413c0258c050a0a12342428c07203e3f747cf82910b8a0c2401c86430d8219cc3828e870c623b1c0f78f550d5a3dc438184c309b23eb43b3404b97fe0e346058bfb17fa1adc5fb8c050a0a301c2e2830917e60b14255803b0eb604142d7838509161b74025833f08b11d9e26e8fc10ecd0cfe19f811688cb0bbc2328e568e9b37446e7874d02811086603901f05221c6a20ecc070842313c20e47898462045a3c3c733148617f23c2c73d0a050576655815c8f07302c5c483ee8f0314ec22e477f87ba3a52232ce2f08ca2fda340c0050cfd0fae1f58bf4850b3aa475582850d010bb617681228efb0294176812280bb0174081477b856240da160c2c1057d1de67178bf717f2390c07987488ee719ac600863901532fd405284c90cd630041a386630d76013c1ba872101510f2e0ab83ca8ee30ddc23b8c008d2b1a545fa476d805e044a3a2c4c90e891dae7e48fcb0e4b11ac2398c148dd721940e146df97ee00ec36f43cb9f6a3ddc7bc83cb0e4a276438f82ef0dd63b1c0f7873504451da60a1813e88170dd4205446585de08742328e548ecf3f5427286590c560d5a2a3c5470a8a15cc05947659d9607f23b1c47108a11d860d781ab0d751d7e23a831a8ebb1424089475b97fe00ec35c475983da0dfa319c06700b218ca3a5ce5f0e090c163a58386845f08bc182475783561ac235dc1b30d751d566058a608ea7026c23a84508a3f0d1c0d9851f0d751d461e78e568e9f3e0438444a786ca129a3a6c14d0cfd1d2e1cb83848e930dfc177447788ee30121bbc37718091d1e7e48fcb0c8611cc235823086c30f0c1b047458142113a3a0cec703de3d5224ac49109291cfe1778e888e770bbc24847399eee3de427389d3182d1cd67e48fcb01560c6a396ca6d18151cae7ab8f6a8637290c18d472989221b32393cf810e123ea2392cf7707a23de2391c5db0e111c8612b86dd08a11c7e72a8e570a7e04ec2c7471d9f6a3a840f48ecb03fa184474e8eb3098e3dbc7638f8503de1c0c7aa84d91ed61122375ce891d2618c474e86ea8e373ed47d783408e333b1c0f7471785de3a2474e40b388b2019c0594273814a09ca1a0cfc109c613fc272865909e218ac81b904706f6175a000c34100011206240837c8e2b0284091427f84fe301202bcfab1f7a015c7cf464581361912007c031001d0fae052812287c312ac58b8b9307d60f8439886bd01c51c4e08a81e78e7e140a0cbc19703ce126c388c3df1e9516ee47285ba8e1f126424d46d7946617f235ccbff09560e1a25dc4bb0d7117b62bb811a85133aa41448eaa89b732d423041ff979617b20c9c19303fe3ed41eb84da8da72df43234695878e04b2301ce4117f2185c30146818512045a321c0ab022e189e7e4846f1f95180e17785c30439176e7b18c011eae3dac2ed459b9f923f2c05586270b7116460b286f88b1f2194436811a84ef06cc13b458d8cd2180a1f7c8831752191a168c2d5056d0a86160859a85170fbc15041ed9b2207b2111c6810dae0a2a102c6d7056208142c88694843b1b4c6c8864283271a046c886d305a2088c2c6858f032608747ef43578dae0d5a224c6810dae) (ReplayFast.packedGroup 6 0x3afc7498e2f030205e40058bfd17f60f7425a8203099e39f47458ea11d6e1d943088f6f1f0a10ac80f8fdd1c82392c81884491ed63d5438c86311d0e0fbc360837e8a87150c14643a797fa15643278bfa849b093443583a68af30a4c40481828ab71d3c1a045598072178460044bb9d2612ec5fe428d8ab60a342ac857885ef38bc0c08e4b0d820dfc1f78bfd1d2605e47468ea103d2002c25986130d3207f410684cf057640c45fb86111ede3e1422484151ed63f047aa84e109ca1c3431586591faa02ac313859b0a7e0bdc24986e488cb1cdc154419197ea36e4232415382a606422d9c09b0255136632c8f4b09b114965fe892b10fa14920f7c6e50efe07ba2cfc1fd0419055e01d81568b231ccc36b40fd8b6603f4141446b88de11aa112cfd1044902265fc892f0111152632f8f6e89b33f5430884d91f8114965fe87bd11c614921f4c6ff10d60fa225cccad0551001e0038c1689173d8c6008f5709163dac7a583df0e9d123e24780da84232fd425c41f783ee0842296c4c71f8114961548cad0a55147e31887188a3b374433f8dce8a1321844318c1685e70d9417944ed82b60dfa26ccf6f098f3e1420a44c1807612ac08141499ba205246e744bb97f639f41ee872888d711d4235878889730284095434188460d02254cfc31fa9126e0228324829f12840a74497806a01c224ace550466395a245c38307223d8c24c447f8ea2395221fc6ff08c1030606080bd0df1083625c820c832b0654106443989721302101c1950981054e0a9820283ef054c0fb442b8e061362211c7031f5d10563818fac83a30744383417982f21c1a0fececd03f90fbe7308704875316ec5fe439f8f0e300a1cec71517e90e2e25d8c0486fb0fbc605436f97e600d40a3810a866f0cdc5fc41cb80aa072a019c1af006502de05b837c86af063c35e8b0682532fd41e38128862f2fd40998628860b1bf429642fd872e0e7c1d941a59ba2373c3408140809b0dbc02641a1834a0684089427d8c2a0df2026c1a5009908d6495887d1221088e75986e481b7036c34c41ef871607ba0e6c42b19aa10520b0c9bd135e0a4a074c3a90756048a05bce7d0c290226380830a807300e42f78c00807300e41a38c008073301405b83f717ee0fec31a8bf3058a17c401c830518162fec5308c07190e07345fa8bf9100e29b41c6888b171207cc04483170be22fdc5fd8039180a0c145f98c0b071a29b45308c07016e321c1fd83f7039a02246dd8bf5206241c47da83dd01d202947cf8bfb1cfa026c21c8fc9180238bc0c0817909521c1c74584b302b619cc3828e87078a12e43188ecd03fa08347498bf70272301c148901f209e0cfc7a586111fba08d411140e980722fe44958c05016e0fdc5fb83fb17e617c41828c0b14c2301c64381cd17ea0d5c60280b707ee2fdc1fd863517e60b142f88039060a302c5fd8a61180e321c0e68bf517f2201c53d8a6d071a222c5c481f31796059c07487310d7a2c1c2e5816081d317f43a982fd01d20c9413e811686af06cc2058c00862f2ff405286370802114428d8131026616743c38055064a00bc2b181c302ca0f3c21e41618052107c2e68549053a058213ec1710ac508d60f7815f092902261fb83fb0c6a0b145fa8c8711162e240f9848d090a0a8c15583170c6a2fd45fc8807125609f408986b117ea02240b08165061610ec02a80d5025a048c12480a7000a08d218bcbfd073a029431b86b102ee114412481b308de00bc143c55d0bf909f60178287084508d629d827c839b2fe44038a6d071a2fec4458b8903e62fdc49782c50c6a058c39887850a0617f45fe80a7039a0d1c60041cd85fa114423a80e9064a045c0bb856281d32fe45fb8003006a0c5c0e180e90b3d058e330880714f62f2c5fb86bd03062c1c08f87010b96044c21f8167007a076a05bc0b70bde300205bc0b7068e300205bcc0117f600e4605888b171207cc602830517e6298460380b70be22fe44038bcb0ee22c1c0b18bf50992019c3a285cb071a2fdc60382c508ee168c0d586e282c71dc46008bfb18162f2c5fc888b0cc217fc4898a7914f624bc5898b1b100e2e24536838d03e617c4262858900ce113c053850303061c041ab816f066e03ac19289b71366147443d847f039a1a841888282816f02dc1a38c00816f30041828039181629845fd838d17ee17c45fc8807179630145f98a7b046a222c5c481f317ea114c26480670c1e2ff4495844f014e02b405b8b070b961d1405ccc0717ee0b14157840b0052059c2d1875c816f2fd426480b917120ddc35e8509086a300439885fd0f0e02dc2ec846f08e628f41e3811b0006045c15782a30556058c300423580720c146058a61180e2fec1c68bf3180a2fdc15782ab0916302c5e58bf9111629e453d880717122984603838d03e62fdc2f887850d7a060c58386f90e02172c1f28337180208d4262854689172ff43588c0111162e240f984c501c6113c08f80a70a06060a0efc1e11852077a210c4c503150fb6339870487970d1c262858900ce0cfc24586931e960bbc2638f5509221ab424b870306fa136421083830e9d0e467c1870886af17c42f7859101690c166028c0b17fe2fdc5308c070b8a2fcc255803b060a300218dcbf300760b1408242059816060a0f6c325016900e601c8c0081b71dfc7594039980a)) (q (ReplayFast.packedGroup 6 0x1592200c02f0b5d022e305808a827f1674200413d827e1da409e83248b83301434b85c0836313a434b8373036117061b985ac8b7730142668434840f316410342ad980217bc02982ad0d0d05160a283ec8b670e3453680848b5b1bd4602455b8e960fd41f645599c822fe45fb8e2d07ea1d22042c0850abd0f6e1ed81168aa72fcc01b81330209103e128840e8a9b18845fd4473822e090c19e868e88d711cc235444397ea04c42d9423d97fa24b4221423b847a08ea156cc79076d063615689cb0319152e3048650828b12945fc8e431c9605122a2ce870c0e3a8c0f441a980aa06a20e4ca490391150e335845a8a8306cc23c430f861e2c7c0f0453f898a0d1c0334069898201a41194537864a19f2298c47108a9036e36084a51c961d2c744825301b62fea17bd04706f60bda0cecbf70fde0672204c88908110ca65fa84cd0d55038612885fc81bb037407085fc81fb292407e400794721c94520800683df0ca40f744bf97ea04c432242ed97ea027c17644bb8a2e0a0a0efc1df17ed12c65fa8dbb0272185a17bc5d705ed089e2588bf28443395472b853f17ee0fd45fc82270441122e0538777024511ee0e180870da11126342868d182906c62da81b0882f006400d801d07590306060837318090ab62a889cd031903061c68bfb09160ab414b80c0855b2fec25d848b0bce2fcc20b8bfb055a122c28783ff17f9105e5fa805305ca134c06083a70cda0e3c5fa847b033204cc12483db864a0cf42b442ad97e630145fd84bb09160ab46058660855b2fd422484cd074e19b41c7830104920ab2028c4c5009201440d980b287372ff40bf839a859f0f6c20b409397ea092408b8093059d12ee6038c0b14c10306060833680030fdc000449d85761372247c2d50a6d122e5e58c0a8833216c20c424f9712093a166c2cd17fd0a5e605888b17120a5a224cc0501821632219c1bd0d2e16b2110c221022d0bc602482f0874f302c445865a86a740c41488352848f091c389414585ba17443a54071828a01c21cbc5410e310b76244874b05ba0fba04ccbf5026202621c7c1750ae602d21abc4c509390cde3348476861339f4743848f17f50bde5e58c0a852f1034671428d9d6607f2119c03b0956041205cc0b90bde30020eec01b0032007403c41919f0a10aa0b1cbfb09260f74366413b871e2fe2060c697180900061b88000817f301425084bf086502e61d38669180a02e4600858109562fca05ccc0b17fe300405c8bf717fe06446058c010bc229845fc85f1074e27944f18bcb071a060c05f83570b960c246038291203e27745fe8897125619a460284c5051a413c2f585d918ea3d8c7a58fb51fba41c4720858d052a0e5c7bb80c118020e9c6058c0517fe17844f285f113c62fe40c88bcb030616341cb8f7717ee29841c680bf06ae172c1848c070522407c4ee8bfd112e24ac33484c5051a413c7b18f4b1c8204ec3808bf31b76302c4ee8fb51fba41c409c8f9f1b520bda09dcc0b180a17844f285f113c62fe42c683971eee0eac1b88669052a0e345308c070522407c4ee8bfd112e24ac262828d209e17ac2ec8c751f6a3f748388e4117ee19bc0b28bf31b5215bc16284af094204e41e38f9f07c60bdc16b8dbb025e028431a816281832fd46dc80c102ca2fcc6d4856f095e3e7c0a482f681cf1a4c09d868881732fe45fe81911256225c1d389e513c6039c2f08bcb0be2060c05f83570b962d6c1c6899f14c2301c4ee8669180a13141468c7517ee0abc14b868517e6122c3428297055e267c05f8a61180e17ac2ec8c750be22fe45fb80b90e020cdc33c80c102de059401e856f03ba0f1c119854b020902e634282a3098a173405c80a108921d12245cbf50e020cdc33c80c102de059401e856f03ba2fec119853307c60f3c25085ae8893194c0944211894214f20c8c19117fa302c4418bfa83232fcc1d38669180a15145f983a7180a19a460081910a5a3d2a0c8c3a7181627945fc89e3180217840b68c050cd227748388e411c5e1b041bf8ebf0be20644342869d0c96060c818811f133e29845ad82930a62301c148901f180217842f8838d1c5e06047208e4b07de2ff474981791d1a3a840f487650c22002c259820d1ec63dbc261904f0bd63ed47ee8bf917f639f41088e87126a18c42e085330e321a247aa85e30975064675f8e2f030239047258da90d820dfc1f78bfd1d2605e47468ea103d21d94308800b096608347b18f6f09860e9c60589e517f2278c60085e102da413c63a8c0513ba3ed47ee866920e217c423b82fd0ee20dd47bb8f9f05260aec58b8c07203e0a442a185530a9a144481887450892064424545439802178460585f1074e27945fc89e302da19a43b88293162e301c29882fd1eee11dc1d58c0506e20dd482784c51ec6150a2a2cbff09561604600452d8956160225dcf6b0856156a245cf6b0d321d021e5c52d1fa90d06743863084233d8c2ec8bfd1d2638bc0c081791d1a3a840f4800b09661d941068bf7061230145fa84c9203e0a447da8fdd17f639f41ee8e870c621c6432f8f6f0986178c2158341091612ec5f983cb0ca615142ac83c7083e1b0c0b3837107560844089455997ee0bbc5f984950a9712841f1454397ee0a441d38c0b13ba3ed4602866920e22fe45fe85590a96150c20f82e3126a059c1ce81128ab3) (q (ReplayFast.packedGroup 6 0x36e40ad84a502f20fb47468e7d0a89055e536838d006636e40ad84a502f22fd45fb8e2d05ba156c0438ebf032a1d9436483ff0ab1021e33081fe80670e341c08a6d14c20eb46028033055e0aac36084a502f209540ab8255010e300401986c1094a05e41c082af001e245460284cd075a29846038ce50fe60fd409c82350cc236ec6d4862d0e9615fc0af821d06860bb43828e2c8aff156c364820d061207f20abce950b0e055c600800f09561b0c60386b10365055e716857f05ba055a2bfc3ff1801095604380330d8212940bc891519ca1fcc1fa8bfd1d2608b411a86611b5218b43a581e9041a0d040fe40339d7e15fc0438c05075a1b0475f84a502f2167c0bc8ebf18020b1401982550ab63a340ca87651cfa15122cfce2d05ba156c74681950eca39f42a2457f8d8212940bc822d032a1d943338e7d1d15095607b86e30b3a09521d6cc0106ca30121c0c6c518010bce3838ebf0ab63a340ca87651cfa15120abc5591d1a181c34c859e82331d940ca4087810e1b041f64087810e3afc717818102f2156c74681950eca39f42a24087810e046208ece8d0c0d0466717818102f208b47498bfd0d820fb40f483410b3d021e1788f4d0232300404c8c0117ee0b1460286c5055e178c600836517ee00ec2e28087075a090c191815682333014600836517ee102c162823302320474255803b04b20e041e1857f055e06ac0d982f28e1b056c25246c99d1a3a241e242f185e206040bc86c105ba156c74684391cfa1512362c6c518091a7e0bf86748ccf2ff474983dd0d591686144841b0d3e0f32178cc0105e20d9460242f19c5e1b04252817900160bc407b8e8d096610e473e85448b0f002c2598e7d1d15156e0058e8d096507962e281e485e31b04252817900161c4c60285a118162f2c71787fd0d8212940bc800b0ab605143868bfb1cfa245474584b308721c5460085870d92199c26682f08ccf2fd46dc86668e2b3adc7508e95046a19846d4862c8e273a3425984391cfa1512386c6c1094a05e45fe8e93045a10e438683dd17f51c3675b8ea11cfa3a2a333c1a51b5205620f4ce8d1d4207a2316cbf51b7604e40ac45a18d8212940bc800b1d7e080c2598e7d1d1508b67498bfd001612d425983dd1cfe3a2a115c747045608b43b5439593ee27ec1ca45018be2168414943a18742140408342ed97ea014c17641cd839a2ffa296c52d18091266309824886770cec05784508533199c14c409997ea0b7c04c427d8d9a09f42c3862c87cf21f448983e687230e447b1849888b32fe402985ef08b11c262f781a68e0f05e436084a482ef05dc2b985628e0b167435881128d3707dc34d81528e0717c402a81a68c0b033c30246ff9f9228e47e546f9981627741d34207840e061237acf631802130c26787110c210bde31582f68dcb04cc023812e834f300426281a68b1f163c22f46c589560d94362425583460952369cb9d0da50d0e60084cd06851b8e1fa874b1802392c26683431c811b6605780391805114e22b8453014e19b41dc40f797f239041fa86ba81df03dc077843c85e30a2436482f0893730141138294825b2fd42b885730492132409685cd09350b0616b82c08bb7176c24843af82ca0ebc18546d7816615a20afcdbb17ea2fcc09c815e867b0cf42b885d68987130c7b18f6e8da31b041bf41df8a4e14bc0ef461b8262026c097445997f205fc30d4091812202bc22c46bb9c961d2a139c27317f9040e60182830392040a1f8c105012a0fc2169c2d305c230520dac6970369084625782108d6f11b42a144d597ea132426a45cf820a16bc23d42fb8a320bec326440f8b9e103c08446ad9d423ada343c0250165109e3de842687cf247c48843b580aa0ddc1a384c50bde0ed2138c66d02ca09c41f3434398020d0c34345e597f217bc0c242f19802090c2f782f10bc91aae73e81ee8d432984605462d8d9206921e6c6c9079a18b2347cb7f1736191a11bc319046d1a0632b82468cfb395c72a8ea91d560a2447e83ce8ce7145c00046518d9a0a2432842f7a06e13cc17b460d8cd618322eac5d50ada175a06fc45d01be0ee21cdc0a30735196e0bd825a8ca30f743168bfd00061b2408b464b97ee1b640e7464593ba300a195c733086100c61bb832b1801004601880108c7b225c31e43f18b5e0fc41c4434197f639f41a0463f835e19c20e7cbf70fe610440e7463785be0faa26bc2e312560ada022c0450259084e26b83f283cb084c0b481e48c67300426983470d0d040e18a8251020517962f281168c632fe459a81ac872718d41c9462998162982310c16502fe0ee230ac66b0d75184e5fb81690426077a2f4c34709f5176e36085da843b17a410e8bf68c070d1c0f0435186a2072421a4387885e145c1c3454b819a032c09c851d17e9145608a87010a2907460e88e5502f206047178e2d18be395a07ec4ab01f90f861f08c0283df07bc5fd40db8c26036a008c0110a9508ce1198bf2898313045f945918b22300a222c44517f912e65fe84b908b9122e171848a8a170dd428541e793be079a2adc55b02890b7616e83ec8837007400c8220803f008c00f822083c319ac228408b8836022c0f0460186e20dd42ce83710b4618d435845ff963e1fcc1494025877e00941da45e3980e29822edc6030ab1095e600825718660efa2ebc56918ae) (ReplayFast.packedGroup 6 0x1afc17b80550eea0b94310820685ef36e417b80050ae214ec189825a85ef38bc1778bf701e61b4439f8e9d052240c47da81410926088c73e848105ed0e3e29f8504855b2fcc2968c0080f32fdc0d18c05071a222c5c481f3055a0c045f98bf7058a0e3c03c853f18010ab602a83fb18020a140b9428185022ff41ce8c008503203c40685fb03421e14102423597ee2fcc255803b0b8a173a0d0c72d14c2301c02a8c0517e606845fa82e50ffa2f2c2648555014204b411a82ad17e908d65ff8b1f076a162c1c6828504b506862078bf717ea30142648055111608d40d082e517e9068609180a716b610ac02a8280809b2fdc1a2804d0b8a06840898511042e059c1d2459f8c26172c1c6858b065d00c675580311d5100860118021088d031606280c70921033606680cf0921126600c801b088d103e3968bf3180a2fd42c38c0705ca04b4601888b17120e340f982ff068e30021c7c38f1801085e5fb821717e612ac01d85c50b92184c24c840e8b0f302c530457f8e9a185a232c8e508c9103e20781168857210c215457b8e62277c2fe44e38e1230021dac3b5180108d611a8bf487230e447d444c39c96130a1e4ce9509c500de5ff8365079200da0fec1fd07ba0a320fec73f03f9159e3a783cc849f300c4ee824e8ab71ff458f8bcb160d1566223874e8a370e3c1ed41fd9d2a3a742ac81fc8a2b15241f643518d6616841a843b39eaa0eca271c73f0a290bde7b18f570e4610cc7b583cd1f82138c35482f6873b19ac34f428197ea13241ce851b050206821d9c38107650d0e39d83428ab339f439d451b98020a142f242ad98020d1c26982ac87db131c2ee83ec8a2b3a741a842f789ca196417b450f8de615ea1f5cbf509920faa127c24f18050da67aa83688913015424444d184a20e820cecbf7122a06721c1cf570705087610e873b0c7611fa248c68917fe0f7c60044478d263002219c38b075d108e5ff8117048600da1f7c2ef01ee38ba01bc4ab006d0f06720842287670fb41c5cf631ed50cd619a8c7d076d0c5e5fa84cd062d06e65fa804f03710d0e111821a85930dcc2f3843283530d1c2f082c909d212440d48325180a131401242c986e63012070c18b01c106a6335869f17f2301416484c5013a178427485e903522fd428d85c1009e06ca164c7f303622fda0d4cc05098a0dcc335869f17f206a427485bf02ca0b24497830b15d90b2660284c506e617841a384e909fa1754335869717e60e2c1d982c902960b62164c2c90b060b4c26883f28503300400b80150b460d0a022cbf502660112016cc0b005a301c530402d8bde302c1c68a6d065e00b433a805305ca134c223812f071a302c53685ef065e0d1c2b2857104922fca016c5ef068e0fec02984d302f600b42d183c0805b05ec0d985a30caa00b4172811f18160ff40bf8bfd0bde0d1c02984d30502300c6058b8917f50a061c6818314f229b444d828107b6159c04d84510dba04ba177c2ef0e960fbc34186d080e3085c0388116840f081c5fc43519cfa2fec359835107ba3a5439d4501848600de01b838889871d2c2e8815a894b028c2d144918bc2175a244c053061509ee02a827a849b28c4284824c81132fe4402808888b3029430144538da21cea215cbfd12560ee21b0c32306c10e5e39f839682b7056c3a583ef0d0613b2211c70d1c960fbc07b8e2f09d90466184833f0966199c08c441586120cfc25986070231103e2078bfa82b31c340ac43ed9f0e10521e6cf8708450ebe7c3842a875b197c26143818cbe3dc21bfc61109850da63088f7083fb3ad40fe43519d6a1c620e8c1d11d150d060e88e8c80170744005417982f23a2a19fc1791d190c260bc800a843b087424842f1843a3a22177c6c109110bb636084a482b7056c24442dd8d96114a06dc0db0d550abe1a88c02850b315460081a702f6168a109c6350e0907be33c851483d3036c0f741958da6302a0abc17b075d051e1748212828b18dc5fa401186d2004208eca61181500ce1bb85008063031c302402b8066390c0e886c1028a156c15780331c86074436081450ab60b740ca8bcb05e23d340198e4303a236a436081450ab62fe40a381390dd236ec330850f17fa3a5408e820d03fa0a1460284ab00562fe45e586610a1e2ff40bf8e950ffa2c7c2558157006207a460041578b1629b45308c07071a055c12d4147832a2f2c3fe89151b5200cc7218bf917ea36e43748dd11b9e18ec3c7814705da18f433042ed8066390c0e886c1028a156c5fe8e95023a0f3410681fd1d663a7473e8e8685bb1b24106830903f90abe3bc86c9041a0c240fe42ab9796198431e4285858a38b473e837f1d0e0bbc74e85a11d6506560198e4303a21b040a28e8d0ab63afc0ca87651cfa151212ac69d180908d6264877c845b30041b281a683d30abc22c41578ae20a143634033806636e40ad84a502f2055c5fe8e93045a07a40198db902b612940bc8157045a08d45fa8086846b3afc0ca87650cce39f474541e987da07a4106834103f907fe2ae861882bf19a42964157980230145308c07071a00cc6dc815b094a05e4255815700760b142e2815f00662fd40438ebf14da0e346dc815b094a05e41ff80f70ab63a340ca87651cfa15120afc3ed0ab6057c10687651d7e08cc26085af067e0c8c18e847b055e18d402f829482bf))))) (q (q (q (ReplayFast.packedGroup 6 0xa4481884c5001a298480f8b891e96015c1bb848d00a20b5403f8c0b02b200346018c0107fe01e481882910bde0cbc34e8697209e29ec7ee8f631d7e030203fc1f302e60c042b4806703f2045c29e83d3076d015e7ee8f6302b23afc71681811d262ff41ee8237040617bc1a380250c66190c6dc8f9f02b60cfc333876506fe1afc15d84dd09ca13c410b8153040e0dec82386cf0cb2109426383b307b2147c0a48da9030901467b1815900f21a5c82786850d1a1a746018c0107fe2ff43278c0b110617bc1978347052240c42628b8917ee00345ff8b1f00fe29ec0288fdd1d7e0302028c1f30c8e05cc180856900ae2e940b2817b016201442ba813d0bfe049c2138285076e2cc4088864b07f60c84064835d03c5015e2f78347098a05cc2b4817b00a20a141db820907f6015a060cbf7181617ec07a8f4b1c5a06047498bfd07ba08dc101864f1f6a220c530901f17122ffc73e85b102f2039c33384cf0eca1afc04bcbff181617ec07a8f9f0b620aec073859b012d01e67b1815900fe03fc0068f4b1d7e38b40c08c0107fe3a4c5fe83dd046e080c601864f1f6a302c2f7832f068e13f4148903114c2407c7ee8f9f01820b941738db9037a056c827833f0cce1d941bf82bb00f2147c73e8e86818305642628f9f1fba03fc75f8e2d03023a4c5fe83dd046e080c605888305222e245fb82b71cfa0b2c2cb81790922166c33384cf0eca0aec35f84dd098e139421286590d9e0aac82780c1037b0b241b984bd082506ee1ba81b2836f413c15540f597fe2c7c1ca400d981612ac5368c0317123004262800d06ca0ffc5fe8883086a0ff40d981f301e904565d1800881ff0b0c168407f836e06ec03f8bff180a06cc2968c00812f131c04b40b197ea0924352409789ba0a9a03fcc0b180a01fc1bb899f133a1a2c6008a6d068e138c60181f5171207cc53d85fa80ff302c0588bf7163e06fc0de8c0b052617c40db81bb180a06cc60084c50a5a03fc53682a507fe0cbc1a38bfd14f6220c6018b89022a048403f81830de20d6416783b7009207c404b4115868e301426281b7037606cc30485a30002138c21a851703ea072425b81f281ff30040ac81b7037630140d9829508ee168c08a824100fa03fc231411598162fdc60281b7037606cc600852d180639f4530901f1f3e3d2c58f81bf037a0a4c2f88fdd1c5a2ff43278a6d02b23afc0c08179045a080c33387650dea0aec7b181bd209e40c4197829100f2147c1778e868163301c53040798d7e3ed41f68f5501623dac27282ab0d9e1964212811500f10bde10381528337066c08d42db85b60bba178d04f06f507d60f881f50abd0a9e27282a680e3045c024807085b7174435d42b19f7a0314393412d82b6174409642ab89ea0aaa153c425054d0ab610381f6854f13c432c82170d9e054c82382a68557085c82381f7054f0dec103421f9fa2087a14dc4f920890a2e1589038850318ac27942719f863f5a129cfc109c109367e08fd6846f0c2425a400b801612d211ac4ad096908b618484b28433002c2594217a0e2128a10ad07105b5081e838828a83cb28b412640c18bbe03020d0c57b180504462328bfc8203044408089d311da0be41904011830a094a006c00d0021063e28a8c00830b0bbc1784159981629b40ac86a1180e0e746004159805a2ff43278c02826317bc28d412d82b21d2a091c2bb09bd00b61c6811d005a300a060c66507e500b6091802d01823002091c02d180a301c5fb85b50592300208ac0ab0ab103d60bd8172805b00b460540799f6a01e2038c3d300e101e627f80791f8102c67da84e11f823e7c1d9407987160f32029c34d0dfe142432e404d86d600ec2e2831d0d7100b6536802d18020ffc1c6402d805a1cb2022c4ef0cb500b60168c01009a1ff448a8bfd05562fcc2f78bf500a6134c1728123013602840228325180a0e34142825a809b301c530402d8e5a00b46038a60805b30045f98c05005a01e46018bf317ee0b140d1850b068e17bc5fe888b171202c4098838d14f6298453c8661030613f4197804d031e267c0b7838f01ea00f433281c30b5e086410a867a805b13145fa8329097e0b9401680a1025a298460340f5865e2fdc16281a303ba2ff449683250a0a096c336827101ea1b9c08a417f805e04120b5c0e7079503d61978bf7058a068c0ee8bfd064a03d412d800502ca1e02098c3fd036607cc0bd8674825b2fdc28582c50bde04b4288825b065e05ec07a85a3046e044a058c9e50f0901366038bf317ee0b140d1892d11162ffc02684ab0076130411981e5046a1b842e286df0aba0fc400283230bee05ac1c283fb00b60d542a680b111c6240c22a867f0536100a026cbf317ee2e244458bff09560134098831a809b2fdc5ff85c517e600ec25584c9042e013419183fb01420e14058845480f329b460281a100aa222c5e58079122a1ff40bf8055180a081a0bfcbff163e0ed42c5855b071a1984155884912222ff4171817f0cd606142d38609054e0e6a03cc079180e161a103cc010bde08b203ccc0300f20e74600407997ee068c602888b03422f2c5fb8bf305022ff403c8669055a0ed4530901f0b3e36a417683091c5e0bbc19f84b30cce3d2c21c907113ca24b41ee8e931fba03cc827838d16b6060c38086fb1c8630047b186d10bde1cfc74e81fd06fe) (ReplayFast.packedGroup 6 0x9f20decfb5084a093405586271f7a08840de4281852239041a08bf907ea2e2410e87650d7e131c13b84e505021964212824d1f7a1c9c10d83c9110607cc10a427da0620a44140417b97fa220c0bd811a832f2fe442d843e82930d1c6e78149028204f42368360800f2cc459c83030ada001a079ce9501e62ff47208bf9032e09f2178ce9517fa39045fb8e2d03ee13b41a8421597f21fcc7e48fcb042a290c51e830307ca104415641739f6a3e7c6018425049a05cc39a42ef97ea36ec09c849285d72fdc3d5869084572fd416f84d3049210b2097c12f17e905ae35f8f9f05621acc38b8e55003e08ac0b542b19f3e0ecc10d8f9f1806109412682b10b710b9e32c8425049a02ac3138fbd0442058c14c42bb97ee1bcc42d832d05750b9631c83da85b70a4481883b302461394140865909521c9c3358639088d05e609c8da91c8239f40bc42bb85b62fda0c2c05d1c822fe430b8184851f36ec1e08e4117f212c40c2c1850b861c5a0bdc11102f614ca079ce4109da176c2a580f282031cf449a8f771ef2124439c81010e5e144c2188919051d032e06780cb018e24d415d42e18bc20ec216dc6f3083107ae5fe893503d505260a081490bb20cf2096cbf90fe62cd409642a79c822fe442b8da9055a12c2097c443025e173214dc6d1072d0a2e2878bf6842b15d421386a2840f2ff429584270cda15d42b440db8e4e036c14c41f7878239045fc8bf71c5a0fd4276871682f719b4376407180e213d4145821503ee081c1539043053605ea10cc2b504310b561a08218856b0ad41a042ab85560d0207fcbf9166a03fa168c425049a3f247e580ab1f7a290c23f83430e4d0b3e16f81b8835b13940d642cb98162e242fd837c855b0bd45fc429987060e420dec1bd0e4d095e12b86a705090a063678281053107ee3bd81fa8533085c14c82f6835b10942788659042e1b3c0d641fb8532081a0d6c299055904b61af8ca70359036e01080cd0ca100b60fd812d0792036c75f802d1c810b260b28648857714ec08d87bd11bd056659a815880af17ac1708056856b0bb416d805c85570f0438684c2842b412410a42a7a0920d9a14cd04705e10a2e812903484a73d5c1c04217a09e085a0c8c19104a50a161d7825284ef0aec1294257875e137a10ec73f078908063a78faa82b70b8c100815a81e70874079422d8bfa08b208ac23f0ead043e5268114809b01345ff4101821e040211cc6b300ba14d211bce551cae125411c42358d1e302a022cc0b1712220c022422d870e0c52107c2df037207e2104c4db087907e62648bfd014a0b7c1938540825b04b402e41f584620c320f8c1af035607220f6c347098a18520f1cc0b14c103ce5fc8e4301e507767ee865883af133424540418c6a010a013c041004d03ce079845283ab144418141c9980a131413b41bf898e0ecc01080cd0e3e0f220c2c1851d3906f61e4821a83472cd453b8130832f19f4366417d91162ff4495843682bb2ff44418ba902ba10da0bdc291203905e67168bf71e962ffc0cb870f003e083c0734027804e070a0bac473180105ce7de84990e4d056e02a845e82b317c42b08648827713341a3854082631af42ff412f85c6122207fc16d027501e6720807917f103260278721025d03060be81ec81631acc1d940978426004c30a407f8366113a03ccbf71c5a0fd42294051980e407c148805080e34094145405d85da0fba022cc0b17560112006cc0b001a301c53040498682181a006cc0b14da00341ce8c00808b2774206400d981629b4605804918022ff4601864f008a19d40ba817b068e17bc0ac800d058a301428584c50366019c227838d09fa04c418082ff006a15b4038805d095e123c2cc8487004901766028295086a1a1434685a3027a016c0864049980e2982022c29100fe2ff4601864f1f6a302c5c48c010bde40c444183dd1d2605640068ebf03e618a41c68a7914f619a480f8c051fba0cbc0d8852d209e3d2c02280ab1cfa08d4101805d1e962ff41ee8e931cfa08d41018c0b13ca2ffc35e904f0bf6193c7da8b8911062c7c0aa82eb0de203d42d88359160e3d8c15a80e7099e063404b8b390d7e390c024876480bb38bc03c81811d0e0cfc1e2851f0eca0eb47aa83810866137427284f1042e054c103837b208e1b3c32c842507663e7a024c1d10ccd01166008bfd1806302c5c4888303e619a4602852d001a17bc1c6832f14f60d1c16281a3009214dc0228c0117fa300c1a385ef1816220c5c4838d180a0cbc0f98669001a068c1628a7b0a5a01247cf8bfd1806193c60085ef00fe302c4418b89071a0cbc0ac800d180a29ec0f986690a5a3d2c0d8904f1fba18a480f8291068e3ed48188ebf0c8614dc08b85650162302c4f28bff0d7a13142fd866902b2003416281a3163e1bc41ac83d1066a095c0fc85a30b320af4243806100ba115c0ea81d7015e107a058ce2f00f2060408c833f0cce1d941bf82bb09ba1394278821702a6081c1bd90470d9e196421283b30a3e39f4743404993ca2ffc35e85fb03ba012458f86f1066a0b3c1ac407f9816339203cce2f05dd0036006838c80af132c3468298801b00346038c0b14c100360068c0480a3408c8238353042a0d9c103869a801b302c53680790d2e413c342868d0d3a300c60083ff17fa193c7da8c0b110617bc197834709fa)) (q (ReplayFast.packedGroup 6 0xe9c32b8c070cda045404f80d3081606ca069ca7918062e24602800d17f22fd449781e70cc2036c0f780d301b9027e600838d0c7200fc08a8c03180a00345fc82f90006036c5fa809905be16b41ed85a3013e03a2067cc05007e19c431f81ab036630146008c0b019a300c5c48645019e301c01f807c81bb093c01e85fd044e157206dca79100e1984182824680fb131423b86010482028c070807c819f00fc602867103560334601863f18162e246008645162e259c07e81b30529033660084a717fd032e6008c0517fe0d94255835681872cd47b190310d7e131c028c49d035900fe0968c0117ee03940068bf9019a215c01f86f101ba109c3de80cf018e1fcc6028c0b1106032c09d80c3028e01fc0a580f90296407c0668031001a2fe4072819d1d7e38b47208bf71b521b440c080f707ea30143f9885701ba1ef4600812d1816032c09d80c3028e3a4c38b86b3068208743b2807f17ea04e46dd816304a60bbc16a820d075a109c2ba84c51f6a220c01f85a511c6053417184d70b9a111c06d80cd029a00346028bf717f21fcc06e8c01025a302c09d80c310ae1ef4065814700fe131417185cd088e24dc0a5901f006203940ce8ebf1c5a39046d486d1030203dc1fa8e930e2e1acc1a0821d0eca2fd409c8dbb02c6094c16a820d075a40c47da8291007e00f42908919123616942f88b311ec61cac2b3828502b605e41008fbd04e2082c2788c031f3e0ef424f8225043e01440db40db81de01540eb8127088a3e7c124866d098e189c0c884250416036c17b816081b73d2c1c180db1f7a08940db85a905c103e6225862f01f2072c5988b9d0e160de4603857515b1056e255836502e9052e6058a6080ff0d1c5fc84270aea131444187bd10ae24d4156844b01f202b42f887030cda029c2b4837500fd051e1a384c517f2318c120826504ce098c11f860d02b20ab40dc413b81ba193c60140cb81ba220c0968c01019a00345fc8bf70fe603942d2819d0f7a215c60282b905c6056c318862f0be2032c2628347034e0dd409d80ad0a56081c053866d00ff13bc03f413b84da09ac0ac40cb91061ef447180cb04f212e2096c585181503965ff84a7180103766058bfd001a2fe45fb80cd0fe6301406e8b35025a18c41af82e300aa0faa06ec00d17ee38b40c080f717f20fd406680dd033a3afc72086d107922ff460180e518023e7c7b180490eca15241f68415075a3a5401880c71cfa1cec366872b14c2095c80f8fdd094e13947a581b70532196425483d702e503962c281a9180103765ff84a71801030e0618c05001a2fe460584a717fe300c1658b89017a0df40d183730b1903360668c0b14d903360068bf917ee0c5458f828b06260f746008e411c5a060407b82d506820fd46058fdd094e3d2c6018f9f0c9e16e45308fb5203e03347498667087203946dd81f7051a0dfc24e84e5027603945fa80cd17ee302c6008c05094e13146018a61180e2e241898883001a2fe418a8b1f05160d1c3f983730bc2143427481b5097a0fe427e814b03e62be429181470abe15dc15d858302ca14ec06e84d7055104ee0db8f630cb20ac41118da905dd03960668bf71816300460284a7098a300c5308c07001a2fe418a8b1f051616e47a58fdd062638b40c080f707ea390449a80e51816300c5c48c0506e613a40bd83f9066e2be42bb40e59ec6039475f808681cb0b541a0866708723a4c80f8c030c9e3ed47cf83dd0eca0dfc24e84e5036e196415886b30da21c5a066cbf71816300460284c5180629846038b890626193c4418315163e00345fc87f3019a19ac1a384c506350336323813b062600345fc893517ee302c18a8c01094e300c5308c0703523d8c80f864f1f6a2c7c14585b917123e7c7a58fdd11063904716818101ee0b540ca8647038a2e9446888c91d7e080c1738bc1063a1d941bf86bf093a13940db8659084a131c06684e709221ce40cd88591232039419542e79c822fdc716818101ee0b545fc81c51d7e080c60581a91ec619ac3278fb5068e40c418480e7071a133c3688280827723344678bf5028a1ad4167813b09120fec28882e6863b0d0473e8544862b30042538bfe86272fdc6008bfd0626302c6028c0317120c541078b1f0cd60d1c262800d17f21fcc7ee84a71e9629846038f6306362ff460381a9203e2fdc716818101ee390402482d508722fe458f828b180616e47cf8fb5038a3afc3b2837f0d7e127427281b70cb2109415884c705e212446dc839f08b10c6e1fe858d089e0dd41b880330146144427d81ec862b00345fc8bf706262c7c1458bfd180a300426287f3049e298424d83f9180e0fec1ba80330b4614442f443139802129c5ff420f97fa0d1c1078bf4861318e41c6403f97ee2c7c01f41b7a062301c80f82910d9e06da0e2cc0b11162f2c0e2866085772ffc15d85ec81972eac441874301950c066018b89110623941cf85b70a9e111217fc0350e6907a65fa81391b7639f40f442f789560db417b42f98936093a17bc6970296141a0bac5530b5e05d20cdc513033503ce6dc8bf51cfa03ca17ac0ab0a02190a173c5f10bd106fe5fa81391b76390414786b3076609dc27282e704f9031635f8f9f1f6a39045fc82f5079206fc062821b04ee05cc12640518d9e014217acfb500921d9435f84c704ee06f4126c4e50cb2) (q (ReplayFast.packedGroup 6 0x18602b800d180a30041bb8c0b0b1a017c26283f9007e016c7a5804d1d7e07c416282d904fe0394603901f068e0182025cbf51b7604e420583c1055606cc09f82d50cce04945fe8e9308721af41f082cb07ba193c3988c07203e40c47da831f052214444d18f79099e36a4147828d0d7e131c025805080e70d1c1628393056e0a8403b82e901f501866058c0317122ff41be82911c820f74749800b040640c47da899d133e1a2c323866d15f23f747cf8f63071a060c39882b5063e199c28b89a30eca3de437a86bf098e036a02fcc01094e2ffa026cc0100ae0ddc601803f0c9e01345fe86710c7e06ac0e4404d8d42301c1bb804d133a267c3408c02809b00345fc803f058a30145ff804d019612ac01d85c5046613042d7809500be071431a847a80b726a41628c05095600ec4d681fe80af30046058057094e3d2c0068e4117fa0f74749800b00b636ec155866708720f045fa813914da39f46d485350bb60a34111837f01dd016e0068bf91816018403a86691802027c02b850d14c2301c6028c0313c6279423b8371068e131401f82c5010e016c04f8c051802302c066805700ea01842538f4b001a39045fe83dd1d26002c5fc82b50cce10e4334850d010e38bc368805d100e24ac5308c070522407c53690311806279414a84a1095e3e7c24d8fdd1f6a00fc3328653046e060c06b8717051a0dfc02883b3044639f439d405b889e01cc04f8c051802302c02b807500c200345fe8bf90cd229846038c0313ca220c4958347098a00fc162844f0a7e1d14053805b01c20eec1c681830cc20f94380840706de0c92039c0a70b4618d4092816703de00f40ed85cb0af22d6c0ac81650479018660580750cd23014600809f098a3ed40068e4100ae2ff41ee8e930016220c066803f058a2fe475f8fdd094e143414a849b18063e7c7a584af094227944f1820302da018409281ab0bea01ec2fd82b709ae01cc03b8e7d068e0744333876506fe023c7a58e4117fa0f74749800b04060744333876506fe302c60189e317f227940b68f9f1f6a034453080ff0522407c818805d0a6a1acc1d9805101ad023e5fa8dbb05420ba41e080ed0a6a1acc1d9808f166a29643e48ba90526301c097843b01be03e2047d03101f6301c80e8b17059a16e4028406180ea302c6028c01001a390402b8bfd07ba3a4c0058ebf094e3d2c101866908ee168c06c86670eca0dfc07e8c0b14da40c40068bf9180a00fc60580cd00ae01d4600809f094e19a4286849b14c2407c5fe88831806278c4f2816d01a20a4449a8e4107ba3a4c0058ebf1e96080c14a84a1095e3e7c7ee8fb500c219b433286530a6608dc0c1849100ba0ad4333876506fe035c06180510bfe0ecc717829a80c300345fc8c05007e0b14605805700ea300404f866901a22ff44418347126a0a5425084af08ee1314227853f00c20ae407083bb071a05941f280bb0abe0c94047808d05fa0eac24b40fd9b760f0473e85350d6603bc53640fb8ade033c60a40ef980201d404f8fb5094e19a42868fdd1f3e3d2c1d982771816298480f84e5036e19647b182b081b339f40e840d79f9616e44f980d90dde2b8406b81cc81c3302c5ad40d1980e298203acc051802027c2628fb5001a390402b8bfd07ba3a4c0058c0b1106033401f82c517f23f742538f4b18063e7c5c481950c8e0df43368ba5068e01d4403892b023a195c603901f071a36a40d88291056a199c21c80e10356059c0778a79001a2fe45fe892b1796201c6018b891106021c33c878503de0f9c0c1803d01a2070c0ed85cb0af22cc40ac835b02ca15dc088858e81df2fd46dd8139030a0a341bf80fb052240c407781710b36039c02884c71ec61afa07dc3f9011605940b883a90b36039c0618293025e03e421d40e198020d1c3368c05098a00fc0068bf901a6089c0708a79100e300c5c48bfd0cf21e140c1811f060a06cc180856b0a9d03e61e7830e8117301c0b381ab100e0b1421481590ac6157c14e85ff052615c401c85cd0b9614a404540ef97ea06ac1a384290ac6157c14e85730ae20eac31240e5980a29941f040d3852a06ec13f407580ae2ff46058c05013e30046018b8906fa034c148803f0362003472083dd1d26002c2538f4b1d7e080c1a390311106191c3368f9f1fba3ed43aa901f071a01d42fa80771cfa158c0e886a30cce1d941bf805104720eca03acc01013e015c5fe8c0b180a300c5c483471106191c336803f01c2302c602809f180213146018b8900ae2ff41c68755203e0df40698291007e06c40068e4107ba3a4c00584a71e963afc10183472062220c323866d1f3e3f747da8bf9126a01d41fd81b30b46047c20583f9030636e46d487310556186407d86670a2e14743b2818506fe1acc1d980da81c32fd420580dd836607243a285a281b7014410a859b007216ca069cc0b180e2982067c5d90ada096a04fc05717fa193c60140579816300401f8c05013e015c2c6837506e22984603811503d9015e60580cf013e03346018b890cd62f2c6028c01098a00fc162800d17f2047414b8c07071a015c08a863900fa0fdc1fd81b30c6a180408f840b005e09d41028bf5095e140c3988087014e17f40e1846b0c05033e602809f007e19c40d5863f180207241b881ec813f302c0668c03180200fc1628c050c8a033c5e586a10672) (ReplayFast.packedGroup 6 0xc942d980b5074605c42ca81b30b01014623a845100ca018c086404d8cd21602018cbfd180a300400782c5009a0d1c335838d02ee00c2026cc0b180e2982015c677118a231c21d881d10360d3a007cc05002e302c5ff802b09563d3434b8255001a39045fc8bf71c5a0fd40c086bb068201347da8c0106ca003c1ee81e3180e407c0288e930cce017c6dd81f7051a0dfc7ee8f9f00c20ecc13b84e504fa196421282f5029a3d8c158406187ba003472082231b520bba02fc00d1c8238b40c08bf917ee0fd435d834100a2199c5ff8c03009a300460280171816003c441804f0cda09540f18c07203e0d1c1ef8fb500563d3434b8fdd1f3e07141c68ebf042a1d941bf849d09ca09f432c8425098e3d8c35f405197fe300c0268c01180a302c0078883009e2fdc0f18c07006e13141a3800d17f21fcc33588cf119a01445ff8c03009a300460280171816095434b8bf7001a2fe40f18c071f3e407c1a383df1f6a3904716818107ea1aec0158f4d20623d8c2678fdd0a5a19a40e2838d1d7e1b44140405197ea02640a284f7059e0c9424483fb03a9013e6058b8902be15f2007c04d18022ffc1ef8c051f6a00347208e2d03022fe45fb83f50d76005c605802b1e9a40c434b825517fa083c024866b009e0a4401b8f9f1fba071475f876506fe01445fe866b068e003c0fc40519b7213b417883b304ee3d8c10d81bd0e4e19647de8363061213c432182170c8207ec0a9404f9816301c530404d980630145ff84ab002e09540228bfd18020d94335804d068a013c5ff8c0518063004026801704aa01145fe866b06ca12ac02882df014a0c9c00781b30b7501467a68c05002e302c5ff802b001a3904716818117f22fdc1fa86bb180609540228049038a3afc3b2837f0d2e30040268f9f07be0f5c6dc82f10766048c7ee8f6304361c9c254865906c609f480f8a60809f2fd426a8099059e0b7c052859d064e09cc08982430ba603c41c4400f97fa0b7c2628bff06ca12ac007804f0bf20a9430d83c304e6108a026cc0b180e2982025c20b04f900fe1638c0280632ffc034805680430b5c34a4017980230140068bf91816012c0a684c5009a2ff444187bd002e201c292892b0a5602b41a3866d014e00845fa803106ee2bac2448721025500c6026800d1c82302c00b8bfd17f23004025817d068e1494441892b0a5619b460280ad014e300c262844f0cd236a415a866700623a4c02e8593004212c438b828d001608342538f4b06fe3f743aa8c07007e2fd420581b302ce06c40638291071a407c33183fb0c6a3e7c8188fb5100e017c0a682c5011601dc16082bf05d201842f88303040e3d8c2b882111c5e1afc12481e907da041417f805080c316ac18782928043302c00b8c01001a2fe4026804b02fa0d1c2928bfd110624ac295866d180a02b405384c5089e29e43aa8c07007e198c1fd86350cae201c02f87bd058a01fc39e81830d7a1c040f785f3007a1baa00bc07517ea302c0258585009a2ff44418c01007e0b14602800d17f2005c3348337052a02fc1b884af0042004c0d584ef00e6135c21b4021980a300460580170cd20a542578c0313c600345fc89e502da0cdc1a38ebf009a390403a8dbb0556199c3b28bf507820bcc2538f4b06fe13147cf8fdd007e102c09c8bfd0c9e3ed402585850f7a238c4418e930b2600c40a682c501ba168c33686650ca60284295844d0c3e39f417181d70a6a1b9404980e9025201541cc86b30c8600842b88f630b7a05441d9849d084a36a410d81c710ca19643938e2f087a0d8c7de8193166a19048188070802f3004602803f1816012c601858503620d1c26284a700ea2fd4205804d17fa193c5c48883058a00345fc837d03e6037400b81ab0bea13bc0b38077056e135c067855f016a02b42ba80a7084e018422840759816017c0258c030b0a01345fe864f1106301460084c5007e0b140068bf902ba24d429580ad068e06c433680a70e7a198c22784510cd20fec31a8393056e129c03a812509de059c03b80cf02b2157c05a813100c101d60d9811f030501860a68bf900721b6429381df0382182c432808d04760cc202fcc01094e2ffa026cc0518021314605803f0b0a0d1c08a806100ea30146008c0b00be19ac2c2800d17f20d1c01f811500c201342628669066e1294227404d838a3014600803f1816300c025804d0b0a017c0068bf9100e0454069892f171219ac162838d00fa0fdc1fd8483036618d401784050386015443280eb059217ca03acbf508161502030c03f181630146008c03009a161402f8bcb022a2e2432286f9143a06840c1811f036601f202fcc05180200fc162863f05b206ac0d9805f08ee0dc40f6405f981630146008645007e18fc16282d9035606cc601804d0b0a2e2403e404d98163014600804b029a00fc1628bff095600ec1b2804d0b5e090a02bcbff095600ec1b286da809b0e246038a608097302c600803f058a30140068e4100ae0ddc2628f6318063e7c5c4858d00be26744cf877100b60fe47ee827f09d61a2c1fd8f4b03e22be4323866d0096302c6028c0100ae0ddc6018b890b1a017c4ce899f0d16191c3368af9007e13ac0f8827f098a0fe40068bf9009a01845e5811d052e07141028c07071a1e142818731068e2ff4053842f063e025c0f083090a2e010c23a803907b5)))) (q (q (ReplayFast.packedGroup 6 0x2ce435f86ad06b6131c21c80d7084a0dfc32c849d0095015e33581770dad013600b8c05180600cc0038bf7058a30041a3868d0d0a193c5fe866b022a175c0bb83db027a00fc2428401036500fe6018c050c9e2ff404e8c0b13ba003c0198b89000e2fdc1628c01098a0d1c0c58543034217f4035818309a2174c08f82830ce6084a019cc0b180e2982015cbf7010205c43b681c2804b060435d83410cce2ff41ee8e93051a1d6438b4007980a003c00b8c0b0d2e09540068bf90fe6001c6018b8900662ff44418a7b004a17c42ff899f0d7a17ec398802b081900966028017181600345fc82550d2e003c601803317fa29ec441815517122c7c60080250cda07cc02785fb13ca267c37880f50af20d6459c818d0ced009601f801704aa3014601803317fa0e34022804d180213141a3868d0d0a02142b4856d00860f6c012848d002e09546028c0300662ff40268c01068e0e342b486850d1a04f404284c5008a001c162803b0165010e5fa85cd01360b5c3b1403f802e09546018c05181600cc5fe888303c6407c0068bf90d2e003c53d80451f6a3e7c0aa8b89000e01343f98f6318023904043807f126a3afc7ee82ed00ba0ad408c86670eca1bd401f85f10bfe065c4cf86bd0b7217ec24e805b032a10342728f4b174a09f435f8659084a131c2738100807f00cc5fe800d17f23014601801704aa30046058697001e29ec441815517122c7c01f866d03e6013c2fd89e5133e1bc407a857906b22ce40c68676807f301400b8c0b0d2e00345fc800f04aa1fcc601803317fa0bb40438ebf00ba046472082b50cce1d9437a8fdd008a3004026807f03c6407c1c68fb51f3e001c1628f63068e1a343428085042a15a4073849d027a139411984d904f900ce7cf8c03000e01340078c05002e1a5c12a800d17f21fcc6058f6307ea3004262834720623904335811506120e345308a7b203e3f740318fb50152021c75f805700ba0ad42f885ff133e17ec02d8f4b00ca300c0078c05002e302c0068bf904aa1a5c6008347009a19ac53d84c5000e0e343f98b1f14f2045418480630152015c2f885ff0d7a1cc45c4899f0bf617f4345840d024200cc6d482c51c8200fc24283f7036618d4205802f008636e42d783250c2e1b5415381a4807f19ac2628347086a162423c8227007e11bc6dc857e80cb0864101821d0eca1bd40628281126a18bc0734063980a005c605800d17f2095434b800f18020d1c0268c0314f60e345c4800714f213144ee805f0bfe17c402b405f9816267c35e868b034228742064057822a19ac162868d0d0a13f42eb856d027a00ec192809d00ae01ac234806f08e2042c16981d30619015e22d848502fe06ca01dc035004a00de2438104804300845fa40079c5a001c5fe8e93001a2fe41fa803b1b7607dc00b8255180a1a5c0078c0300c2060407b8e410682199c27681fd05aa083437a8bf503c6407c01b8fb5163e0a2c0268f631f3e3f740c7827709ca09f432c842502e61cd410d84171e950126343856880433ddc1ec83d50732008201dc01704aa300c6028c0b000e2ff40f1901f001a3904716818101ee0d043338e93006e3ed45fc800f163e0a2c02686970fe63d8c1fa8c01007601fc75f85b91fba04643b286f507ba38b47cf849d09ca09f432c8425031e1acc3688716800f00dc0268c05180219ac1c68007180a005c605800d17f21a5c0078c01068e0134601866b14f60e345c48037163e0a2c262868d0d0a006429f809d090a19a4228806d00d61d7c23485fd0e62041c35e8579058614f4181400780ae00345fc8c05002e1a5c605825500763afc6008347009a300c3358a61203e0e347cf8309006e3ed47208e2d030203dc16a83411ec60fd42628447000e220c10a89351fba1b4410e8765041a1bd424e84e504fa196421284c70d7e3d2c1b28243009e0efc12c88cf0be209ea003c00d17f2301400b86971816003c12a803b1d7e30041a3804d180619ac530901f071a0c2401b8e2d030203dc262868d0d0a390402484150eca1bd47ee800705e236e416f80a503f20dd406440079f3e05547da8b1f0516302c7b187f30a92063c0c884e504fa196421281731f923f2c2dc821b000e0bac7a589af0bfd015e3b98317018101366058c0714c100de6028c01098a0d1c00b8685006e301c601864f17fa19ac1c6863900ae00345fc801704aa301434b8c03181638b40c080f71c82193c0248e9507ae00dc80f8c071ec60fd460080871d7e3f7436884150eca0f2437a8f9f031e048c272827d0cb212a402f8289009a1b3473e807880bf301400b8c0b0d2e00345fc800f1ec6095460189dd010e3afc716818101ee0fd43278e411b521b441e480490eca30043f98b1f006e301c5fe838d1f3e063c1eb8fdd203e105437a812309ca09f432c84a91712164433586391d2a13141a3868d0d0a111c393821b0e563d2c1b2824302920efc05b85f11b7205841a48005039d015e5fa8099062e135416782df014a0b9408b8137026a0c9c1f181b30d6d013639582990e221c9a01dcbf7010d00de6058a608063077413e400f980a302c5ff84ab18062e2400782c5007615746008365009a00c432788830eaa301c1a384c503e617141168051180a003c5ff8c0106ca302c2558c03009a00c43aa8c0700760e2401b8b89110607cc1a3838d00ae) (q (ReplayFast.packedGroup 6 0x1c5c146806106fe0ecc13b84e504fa19647b182b0807f00fc2e6809b05ae14c201fc11f17fa2fe408b8005015e0c6422b80a701421114089863511ca14ec0b3830f0dfa0f3c10440319806005c12a8c05005e2ff4022800d17f21a5c0198013180213142a38c0b0be2298480f8fb5000e02e428b8e4107ba3a4c00585d91f3e38bc0c08bf7058a0d1c34686850122019c22780b507ca045c11080a7010602040b886bb0682199c0188a7917fa220c5c48bf9126a0ee45ad803b0306048439885a3007e0c7a018cbf51b76102c3a284ed02261c5c1a2828d00c23d2c10683b3075a09dc024876b084a082c018404985ae1872021c283007f089c21a403b97f202f437b402f802e30140078c030066302c5c4800717ee0b1460084c5068e1a34342866b022a05dc01d84850cd20fdc1fd81b30c6a047c205802f17ea15740e185fd08d600fc6058b89143a29e4345857c807f01443018325014e02d41308269057a198420482048077005c6028697180600cc3358c01068e05dc0038bf7022a004c2628c0b0086301400b86850d1a30041a384c50026176400682550d2e003c60180330cd605dc01d85f1000e2fdc1628049002e3014019868d0d0a04f401f832480930acc014404380ce1b2c08b86d901222794071811f030500ee5fa84d5014a092435b83c68053302c5c489dd0cae2fe453c805f0066043c0148bf9021e27745c482451116224434585790e022c6c5fc816d098a0ab433782e312520af40f285fd04a2174c3008635086a000411384ba805308d42068a1d034217f40c1857904a2047c3808b130ba619bc109892900020d6c25d4013871a30041a38033002613f40148041180a30042628347002e1a1434680330ad204f4009800717ee0b1401d4041800e2fdc01a8017180a00cc1628c01098a1a343428041001a39040038e2f0302106c35d83410cce0b54602801718162ff44418c03180219b40278f4b087209545fc8fdd0c52407c0228fb50932000c34b80331f3e009449a837f0a5616e424e84e504fa196421284c71ec61afa020cbf5008e04cc095819908820a7c0e18059029e08c2014c017180a00cc600834709fa004c0038bf70d1a1a1433581150bae157c0148c05002e1a14346800f180600cc09e856d1802001c5fb803518162e2416289dd020a042c24284a10422094411882d30bfa0c3412f84208053008409e866b058a13141a3844f0146097c1348601086a12840fa8210804312341fb83fb008206ca009c38d002e0954602800f180600cc6058b89180213141a3868d0d0a004c1bb899f133a1a2c0148c0500260ddc00781a700aa005c605899d133e1a2c6018b8918020d1c12a800d17f2010c242866907ee0fec32b81f300be2bdc575855f00c605940108bfc808730140098377001e069c02a8c0b133a267c345800d17f2300c5c48c01068e010c60280170066300426283470d1a1a1433585d700ae0b9409e803e80872ff449a8a7b15ee2bac2fd830b03e614e2014c04d17fa01140218b8914f617ec0f980850091008649a830a8027005c12a8c05180600cc6058b89180213141a3868d0d0a012c0268bfd110601140218c05002e302c6018255180200345fc8697001e00cc025804d17fa01147da888307ba39046dd82ab0cce3a4c0038e2f09da0f04530901f1f3e06045fb84c50d1a1a1400980ab0a7e173433682e30546013c2958ebf1e963f7408c876506fe3d8c24e816b0499004e60280171816300c12a8c01001a1a5c019804b009a2ff40228fb511060f747208dbb0556199c74983c105aa001c71784ed14c2407c1a384fd1f3e2fdc262868d0d0a0c942b4825b0cda013c7a58fdd08720194602801718162ff44418255180619b47ee8c01009e00345fc8033064a01147208dbb0556199c749800717ee2fd480f84c50d1a1a140108013001a39046dd83c105aa3d2c21c8c05002e300c12a80451f6a0f740038e2f09da2fdc5fc869700663e7c00f8717051a01841bf83690766064473e84e504fa19647b182d08027045c01480130142061c22a8189015e08a428c841c80530dc40b28bf517ee0b1426283470b4618d40b3807700d22fd45fb82c50d1a1a142208467015e00a42de812905ae1122034c2dd05c624ac15e4065886a128411b8717051a01841bf83b304ee139413e8659084a1cd40638f630561010e33481f3010a15a41ed856d008501361a3866b067a175c0bb822a8097005c6028c030066302c5c4800717ee0b1460084c5068e1a34342804d00ca121433483f707f6018c5fe804b110607cc2e3856908a204f4035810880cb301400b8c0b009a3ed400682550d2e298480f8c03006630041a384fd1f3e001c5fb82c51c5e131434686851c82015c5fe8e9307ba220c005804b015614fc336804f1e963f7402e82b50da21ab421c805b094208dc012871706fe1274272827d0cb210941d982231cfa1cea031cc05001e300c0198c0b1712001c5fb82c5180213141a3866b04260b940178051050d016e2e3845500d601b4084404b801a39045fe83dd1d26002c5fc8935180a005c6058883009a29ec53c8fb5001e095434b8a61203e300c0198f9f1712001c717818117ee30041a383250ad2096c33681f302ca013c0f5852b0a6611742fd8f4b1fba05b4248847f11ce238438086bb004a0c2c7b183411662) (ReplayFast.packedGroup 5 0x10d40b686bd023e3d2c250857901c636a421c825d0b962c6c008828d06fe002c0b2826f00760ab4044802d127e014c75f82db01e60e0a005cbf7068e15bc05a82310a5e0762004c00717ee00d460080130bb2301400b8c0b18062e2416284c50d1a1a1434b80390a2e010c3928143020a042c11386ae800b004c2f8800d17f2005c12a8c050d2e300c0198f9f18162e240038bf7058a38bc60084c5068e39040178bfd1d2602e41ee8883008a002c28b8fb514c2407c00484850cd20fdc1fd8fdd03e618d46d482b50cce0054192801f005e2ff40068bf9126a301400b8c0b1106300c5c48255001219a42068ba5000e2fdc1fb83fb0c6a07cc00780130be229e405c851700660b146008347064a02d41f2802b0076045c0c180050e621cf418f82a9148e291429d83e90aa1007e05a83e517ea36ec01581390816061408b81b3051a001436c8361067608347a580a706fe06fc75f88071256055c21d82a901aa14ea00ac5c708a211d4035806d07420a0a004cc05002e302c0068bf9001e300c00985f1005e2ff44418a7b14f209540228007017230042ec869700662e245fb82c5098a0d1c3468685006219b40f989e50bf605b435e8b07003e301400b8c0b005e2ff44418c03180200c4336804f1e9609547ee800d17f21a34342865314c2407c0228fb51c820f74749800b0d2e00cc7cf800717ee0b1471784c5126a14ac2998491056a199c21c80090156016c2508237004a0dfc24e84e504fa196421284c71ec61afa004cc05002e302c0178bfd1106300c60080310cda013c7a5800d1c820f74749800b17f2003c00985f114f62e240f985fb056a199c21c80071c5e1b4402e8a7913ca05b449a85330a56095434b86bd160e172c7ee865314c2407c0228fb5017200cc7cf8bf70d0a11fc012871706fe002400a803d00460c1c17d81c0807b190c08b849d000a139408d827d060a196433084251d7e02c2004c00717ee00345fc8c05002e302c0078c03002617c40178bfd110629e45c4803103e627940b6893514f617ec38084610cda14cc1e782550d2e1af4583811f0aae194c05c8033058a00fc0038bf7001a2fe400985f117fa24d43808461180a005c60588830a660f3c295800f04aa1a5c5838b1b1626172c6018a61008a00cc1628c01098a1a140118169033e0c1c117830f11d200f40d584450a3205bc2d180a70c9a1dbc21a845506660024250831108f900fe08b8319022618d40b3830e803f2fd401f8c05002e302c5fe888318063004336804f1e96003472083dd1d26002c6dd82ab0cce10e40038e2f09da0f0412a8fdd14c2407c0228fb50d2e00cc7cf814d003e))) (q (ReplayFast.packedGroup 3 0x172c297834a8017040c1cf862280132fd402381330496066416b8725006e0aba000c005002e3014019800717ee300408a8021180a30040028317000e2fdc0068bf9002e095434b800f180600cc08a866b1c8238bc0c0841b0d760b541a0801d0036050401a8019002617642f88f9f058a13141a38c0b0d1a1a140048c051802001418b866b000e2fdc01a80130be2003400b82550d2e003c601803318162e2416283470d1a1a144ee802902ca15bc05a813d020a042c11384a104a208c42fe831f0386108428b81af0146000410940098c1e1b2c2278db9014613b4300821d14c229e453d901f001227942fd8fdd0a5a) (q (ReplayFast.packedGroup 2 0xc24283f707f618d40138104800700346028017001e300c00985f1181600045fe80070172145c12a804517ee001401a801d003630042ec869700662e2416284c5068e1a343428589089e029c0048a7b14f2145c5fe888300062e245fb8bf9126a02b400589e516b617ec0b686bd07721c042bc83e508c2) (ReplayFast.packedGroup 1 0x5fd8bf3181629b41c68017180a00cc0038bf7058a001401a80030002001432980408007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80804004000000000001000000000040080009000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80804004000000000001000000000040080009000000810000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80804004000000000001000000000040080009000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 84, 87, 103, 114, 156, 206, 218, 227, 235] 0x80804004000000000001000000000040080009000000810000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 113 ≠ false
    have hv : Q7.OrbitH7.ext p d 113 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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

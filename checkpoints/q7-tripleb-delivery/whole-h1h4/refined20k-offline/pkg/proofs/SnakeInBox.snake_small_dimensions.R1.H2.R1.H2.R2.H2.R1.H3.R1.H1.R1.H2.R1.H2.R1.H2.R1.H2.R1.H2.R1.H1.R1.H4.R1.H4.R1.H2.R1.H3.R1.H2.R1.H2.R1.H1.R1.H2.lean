import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c48851)) (.fork (leaf 0xee1d439853) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e639c718c3)) (.fork (leaf 0x1722644b889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1722dc5a8b3)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235c4c859)) (.fork (leaf 0x19623c45883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x15222414809)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11f88e)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1dc33837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023f478881)) (.fork (leaf 0x1e62d459893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce38c63867)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12163b272))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb5563234)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a22c448889) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1da2b45588d) (leaf 0x141852))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xd4da2246)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 1 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 10 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b635c69853)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1e22c457891) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13783e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3cc6a8d3)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19a2744680d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7a0d416825)) (.fork (leaf 0x1822e45b8a9) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4748d1)) (.fork (leaf 0x1722c454889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xcd593242)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x20220430841) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x6a054)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e23a473869)) (.fork (leaf 0x16629c51883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11d80a)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2744a893) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1de33c5788f)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17e2c45788f) (leaf 0x143856))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xdbdb035e)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 12 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822c4578ad) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13683c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3946a8c5)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15a2744688b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xea1541a815)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x120890)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c69897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x5)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422744c821) (leaf 0x125643274))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb956b236)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ba3546685d)) (.fork (leaf 0x1a625c49883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xee1cc33863)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd85a9248)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1d42a835) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x16e2d4598a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x17a2844e81d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb155b2b4)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14224447889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1622b41882d)) (.fork (leaf 0x1722d454839) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762b4558a3) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xd159b244)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c6a859)) (.fork (leaf 0x15224444809) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722dc53897) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23a472869)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11e88c)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2644b893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1da394568a5)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x144858))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xdedb624c)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 0 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 13 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1cc29833) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1b22644a889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee3cc5b8b3)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b23544c859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x109145) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc758730c)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x102a03) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023e460881)) (.fork (leaf 0x1762dc59833) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x11b806)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c23746a89d)) (.fork (leaf 0x16625449883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xba16c2a853)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1da2c45688d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd65a5348)) (leaf 0x1de33c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1d439835) (leaf 0x129822))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1622b454831) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13a26c4681d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1d239c728e3)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f636c6589b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1f22e45b899) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1f63d479873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13866927e))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xcf597242)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x14624c41803) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2944a835) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d239c64869)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13c848))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc05792f0)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2023846f8a1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee35c5b897)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1de2c45782f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xdcdb2362)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 8 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 12 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635469893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1822c4578a9) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b62744d88b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1a233c668cb)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x19a2744888d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1d22a453889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xcb58f240)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021fc3785f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x4f01e)) (.fork (leaf 0x1722d459895) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1822844e821) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbc5712e0)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13a2644a893) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762ac4d83b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12581a)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 7 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 3 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3646a855)) (.fork (leaf 0xfe1dc39867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023fc7e881)) (.fork (leaf 0x1762d459893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d239c53867)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb355f2bc)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16224446889) (leaf 0x107607262))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f63cc59873)) (.fork (leaf 0x1762bc5582b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xd2d9e33a)) (leaf 0x1de344678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1922a444809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x14620c11803)) (.fork (leaf 0x16e2cc53837) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xc3d802fe)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce39471863)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ee39c5b8a7)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1de2fc5788f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xdfdb836e)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 13 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e234466891)) (.fork (leaf 0xea1cc31853) (leaf 0x12789e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1422644a889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3cc5a8b3)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235464859)) (.fork (leaf 0x19626c45883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x102145) (leaf 0xba1340e80d)) (.fork (leaf 0x16e29c4b837) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1da3946686d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc6d8623e)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021e43b839) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023e478881)) (.fork (leaf 0x1762dc59893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee39c53867)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xb6565234)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x12e25449883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xba15426845)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622b45288d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xd5da4246)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 1 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 10 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d439855) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822c4568a9) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ba2844e89b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee3cc6b8d3)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f636c6985b)) (.fork (leaf 0x15e2444788b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1d22e454889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xce595242)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x14622c41803) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x7506a)) (.fork (leaf 0x17a2d452895) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1c62cc51883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbf57723a)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x134838))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ba3544e895)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e2c45782f) (leaf 0x145683286))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xdc5b1360)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 8 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 12 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635469893)) (.fork (leaf 0x1e61cc31833) (leaf 0x128820))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b62744d893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1de39c678c7)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19a2b44688b) (leaf 0x130830))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1de39c678af)) (.fork (leaf 0x1622a453889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xca58d240)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be3646b897)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x7)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c22844e891) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xba56d236)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1a626c49883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023e440879)) (.fork (leaf 0x1762cc4d83b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd95ab248)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 7 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 2 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b235462855)) (.fork (leaf 0xf21dc39837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3a473867)) (.fork (leaf 0x1ba2f44e895) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb255d2b8)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a224447889) (leaf 0x106605262))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x720dc1a833)) (.fork (leaf 0x1722d44c839) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f63cc71873)) (.fork (leaf 0x1762bc558a3) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xd1d9c336)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c23646b899)) (.fork (leaf 0x15226444809) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x11620c05803)) (.fork (leaf 0x17e2dc59837) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23a472869)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc357f23c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe214426849) (leaf 0x17e2dc578a7)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x148689288))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xdf5b736c)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 5 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 13 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae35469893)) (.fork (leaf 0xee1cc31853) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b22844c889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba354668c5)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be3746d85b)) (.fork (leaf 0x15a2444688b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7a0d40e815)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xc8589310)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021f43a86d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c460881)) (.fork (leaf 0x1e62dc59893) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844e899) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb8569236)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13625c49883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x20238440861)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x124898)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 6 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1aa34c62895)) (.fork (leaf 0x1ea1d439835) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1e22c456891) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239c71867)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc738e3)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f63dc79873)) (.fork (leaf 0x15e2b45588b) (leaf 0x140850))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x122894)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x18628c41803) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2402803004003004)) (.fork (leaf 0x1722dc59897) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc157b2f4)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2023846c8a1)) (.fork (leaf 0x1aa2744a815) (leaf 0x110619430))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f636c5d89b)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1de2bc558a7) (leaf 0x146685286))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xdd5b3364)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 12 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622bc54831) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1762744d81b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1b235c6a8d3)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f637c6d89b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x104147) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023c4778d1)) (.fork (leaf 0x1722a452889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x121812)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x2022043f861) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5d03a)) (.fork (leaf 0x17a2d459835) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d239c72869)) (.fork (leaf 0x16629451883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xbd5732e4)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1622bc5388f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xdb5af24a)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 3 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1cc33837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023fc70881)) (.fork (leaf 0x1762d459833) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x139842))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb4561234)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16228448889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2ec5983b) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e638c59873)) (.fork (leaf 0x15a2ac5288d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x123896)) (leaf 0x1a233c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23646b899)) (.fork (leaf 0x13623445883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x12222408809)) (.fork (leaf 0x17e2dc53897) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc4d82302)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e6394718a3)) (.fork (leaf 0x13225c4a889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe214426811) (leaf 0x17a2ec568ab)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x10416f) (leaf 0xe05b9370)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 5 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(prev h 13 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c234466891)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12781e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b22644b889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x17a2ec5a8b3)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c23646a899)) (.fork (leaf 0x15626c45883) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x19222424809)) (.fork (leaf 0x17e2dc4b837) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da394668ad)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13e84c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc658523e)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e43b859) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023f470881)) (.fork (leaf 0x1762dc598a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ce38c53867)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xb5d64234)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba36c6685d)) (.fork (leaf 0x340580a012223846010) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x20230440841)) (.fork (leaf 0x17e2ec5989b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xd55a3246)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 6 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 1 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 10 5 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622bc48831) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1422744d895) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1be36c6b8d3)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b634c6585b)) (.fork (leaf 0x19a2b44680d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa212422809) (leaf 0x15a29416825)) (.fork (leaf 0x1822e45b899) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d22c454889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xcdd94242)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x12622c41803) (leaf 0x12d82a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x72064)) (.fork (leaf 0x1ea2d459835) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1662ac51883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11d88a)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x17a2d44e895)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2fc588af) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xdc5b124a)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 12 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61cc31853) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1622bc56891) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1762744d893) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1be35c678c7)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19a2744688b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15229c52889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xc9d8c240)) (leaf 0x1da3346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x85)) (.fork (leaf 0x1e62ec59893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844e891) (leaf 0x125643484))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb9d6c236)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16626c49883) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023c440871)) (.fork (leaf 0x1762cc5583b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd8daa248)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 7 3 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 2 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21dc39867) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x16e2d459893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13a2544681d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb1d5c2b6)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16224447889) (leaf 0x105e04406))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f22e45a899) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1762b45588b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xd1d9c244)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19224444809) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ee2e45b897) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc2d7e23c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ea3945a8a5)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xdf5b724c)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 9 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 13 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61d439853) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1722844c889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63cc5d8b3)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f637c6e8db)) (.fork (leaf 0x13a2444688b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x10c145) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc7d8830e)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be3646b8d3)) (.fork (leaf 0x104a07) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023c470881)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xb7d68236)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23746689d)) (.fork (leaf 0x1a625449883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2b44682d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x124818)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 6 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e636c69893)) (.fork (leaf 0xea1cc2a835) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1822c456891) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c718c7)) (.fork (leaf 0x17a2744d81d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3cc728e3)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f636c6585b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x131832))) (.fork (.fork (leaf 0xd216424809) (leaf 0xda1ac1682b)) (.fork (leaf 0x1722dc4c839) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1762bc568ab) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x122814)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x18624c41803) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x610a212422843084)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d239c54869)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc0d7a2f2)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023846c8d1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x110619268))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x17a2ec4e89b)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2ac5388f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xdd5b324a)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 4 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 12 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b635c698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea394628a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1be36c678cb)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be36c6585b)) (.fork (leaf 0x19a2b44888d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x101147) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722dc5a899) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de33c5786f)) (.fork (leaf 0x1622a452889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xcbd9031e)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x5b036)) (.fork (leaf 0x1722d459835) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c22844e821) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xbcd722e2)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16a2644a893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f62ec5583b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12589a)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 7 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 3 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b23544a855)) (.fork (leaf 0xfe1dc39837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023fc78881)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de39c71867)) (.fork (leaf 0x1ba2744681d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x11a804)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a224446889) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e638c69873)) (.fork (leaf 0x17a2b4558a5) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x123816)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c64859)) (.fork (leaf 0x11e23445883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x18620c21803)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2b452825) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc4581300)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e6394718c3)) (.fork (leaf 0x110197) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1622bc568ab)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe05b924c)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 13 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61d439863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da394718c5)) (.fork (leaf 0x1722644a889) (leaf 0x114621440))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17e2ec5b8b3)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23646a899)) (.fork (leaf 0x1962ac45883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x103145) (leaf 0xda1341680d)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3945686d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc758723e)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b826))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023e470881)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xb6d66234)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13625449883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2ec5983b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13e675282))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xd5da4346)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 6 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 10 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e635c69853)) (.fork (leaf 0xf21d439835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x110a1f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f63cc6d8d3)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e2444788b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb214424809) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc54839) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3d479873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xced96242)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x18622c41803) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x79072)) (.fork (leaf 0x17a2d44a835) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23a473869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xbfd782ee)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2744c895) (leaf 0x1348b8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3545a895)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622bc4782f) (leaf 0x145683504))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xdcdb224a)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 12 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61cc29833) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622bc56831) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1762744d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ee39c6b8c7)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f63746d85b)) (.fork (leaf 0x15a2744888d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de39c6786f)) (.fork (leaf 0x1722a453889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xcad8e240)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c63897)) (.fork (leaf 0x1021fc3b83f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x87)) (.fork (leaf 0x10f1b3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227448821) (leaf 0x126645274))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbbd702de)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3746689d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xd9dac248)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 3 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 11 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21dc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762d4598a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3a473867)) (.fork (leaf 0x17a2744a81d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb2d5e2ba)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x14224446889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f63cc69873)) (.fork (leaf 0x1762bc5588b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xd259d338)) (leaf 0x1be344678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c23646b859)) (.fork (leaf 0x19226444809) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12620c09803)) (.fork (leaf 0x16e2cc53897) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239454869)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc357f2fc)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1de39c578a7)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15e29c4782f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xdfdb824c)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 9 6 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 13 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61dc39863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622bc568a9) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1b22e44c889) (leaf 0x115623444))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da394668c5)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19a2444688b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x13a2540e815)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x120810)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021f43683d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x20238460881)) (.fork (leaf 0x1e62dc59833) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844e899) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb8d6a236)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ba3546689d)) (.fork (leaf 0x16625c49883) (leaf 0x133836))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xde1ac33863)) (.fork (leaf 0x1762cc5589b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x142854))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd7da8248)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea35469895)) (.fork (leaf 0xf21d42a835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x138840))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb0d5a2b2)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f636c4d85b)) (.fork (leaf 0x12223c46889) (leaf 0x105603262))) (.fork (.fork (leaf 0xda14426845) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822e45a899) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e2b45582b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xd0d9a244)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b235c6a899)) (.fork (leaf 0x13224444809) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2e45b897) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11e80c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x202384688a1)) (.fork (leaf 0x16e2644b893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2d4568a5)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15e2ac5382f) (leaf 0x146685508))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12681c)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 9 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b635c69893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822c457891) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1ba36c6a8d3)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15a2744680d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1422741081d)) (.fork (leaf 0x1722dc5a839) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023c4768e9)) (.fork (leaf 0x1d22a452889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x121892)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x20220438861) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x6604c)) (.fork (leaf 0x16a2cc52835) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c629451883) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xbdd742e6)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16a2744a893) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1da3345688d)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622bc5382f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xdbdb024a)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ee1dc39837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023fc60881)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee39c71867)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1398c2))) (.fork (.fork (leaf 0x104159) (leaf 0xb4d62234)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a228448889) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1722d41c835)) (.fork (leaf 0x1f62f45d89b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e634c59873)) (.fork (leaf 0x1da2f4568ab) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xd45a1246)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23646b859)) (.fork (leaf 0x19623445883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1322240c809)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e2a4538a3) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11f80e)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e639471863)) (.fork (leaf 0x1422644b889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x17e2ec578ab)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xe0dba24c)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 1 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 10 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x233c530432b82e206da194c863164a21720bac175036d0c9e3ee8b190fb50c964c18a6285830b04530432394be15bc0d8877f0e7e1eaa190c82b0c9a145426b431f905206c218ec64714cd0c6e0eb8446863315ec5314083810613dc52d43178c8e0c3218ac8250a26194c26b416b90b605ac430430d94b6280c344430b839a18fc2b685668613277c4e14307845a064c10e43058ec2216a181c863162e218217fc9ff1016216a17dc7df162a1f8a178ca6713922c9c4e242ed9202240c0d842e38fde1fa40db42e1834a052c10b42df93fe299a16ec39705ab10f420c42d3887e283452d42bf90d60afa163c369069e0b161878311035d0b061518843057f21bc0db42bd94b610f415dc08103c50ace3058af70c090aa61d28a6313da0aa2070c0df01c206d2155cabf0cd50aa63a4895912410a9e404880d03610a9652d81ed154e07a2151ca61107e05c442142a185ce0bb40da429f9dae3b9a103c2071a910a661038d46852f081c6a24295840e350a149c2071a81032e0658c608523032c62f428d81963172145c0cb18b50a260658c5883bf077c629428383be3142140c1df189d09fe0ef8c4c84fb077c62541e183c230d213dc1e1186509e60f08c3084ef0784617427183c230b2137c00b184909b60e78bd484d7073c5e94267839e2f42132c1cf179d098e0fd8bb28407080c5d1425f84062e82102c2051729082e1028b9283cb2e1410581e516ed09561058b728497295414b424794a20a02121ca5104fd08fe3a78a628473277c275866a846f27fc3b18946846b182c5708608844f161430442218c1e15cc2ea421594c61d1c4ac89228427070c271881509ad083e06b8a58840f34f40008d3e804f297c164802705a108062ea8adb0ba507f65d58bad03f313b453041e19852073461541df988e164462441dd986e2a8c61c41db98c616bc63240cb98aa074462b408b982e305454f8bee8017002c6028c128017083c04581cf17ae08245e482071772080c5d480cb03ba077c0f081f903b6002c7728ee31671002e0058b4683b7076c5aa41f983fa2d7a0f0c1f916d9077e0f08b7c83bb07745c640cb84022e6a045c1cf041207ec101820517d62fb45ec8bdb17aa2f145e38bbb176a2e8c5ca80cb03ca077c5ba8b7716e22d940458b6281972e145bf80cb14b1083e0e7820903f62ffc6008bef041a2f9c5ea8bc717662eac5478bac841b2fbc5ec8a9917b5082e1058b61037a2d8a105c1df16c9073e5e581cf179908260fd8207176d07ee104820b03f607940ef8b8717122e045ba8b7716e22d940448b62841708145cb420984062e92103c207040a08045cc420784062e9a102cb8f00062e42101cb9d03862e7a100c1dd03f62e2a0eec1e103ba2dea0f0c1f903c22daa0fcc1fd03f22d720fec1fd04023b8c7708b368403002c5a241fd83b62d4a0fdc1dd03ca2de20eec1e103ba2da20f0c1f903c22d6a0fcc1f903f63b8476f8b3483f7002c5a141f983b62d420f2c1dd03be2d9a0eec1e103ba2d620f0c1e103ca3b7c76e8b3283cb002c5a041e183b62d3a0efc1dd16ae077c0f08edb1db22cba0f0c00b1679077e0ed8b4a83bb07740ef8edd1db62cc20efc00b167d07765a681db94aa2d22005ca51167500260048ad9001507660048ad70015075e0048ad5001507560048ad30015074e0048acd0015001e0048ac3001500160028a83000d07460028a81000d073e0028a7f000d000e0028a7d000d00060008a7b000507360008a790005070e0008a77000506f60008a75000506de52b8a5314dd06d652a8a5114d906c65298a5714d506be5288a5514d106b60058a3f001106ae0058a3d001106a60058a3b001106360058a390011060e519800a82fb28b4005417b91da002a0bcc8e9001505d63bd800682e71ddc00341718ee6001a0b7c771000d05ae3b6800682cf1dac00341638e66000a0b0c7310005057e397800282bb1cb4001415b8e56000a0acc7290005055e390800a82ab1c7c00541538b4a001a0a8c5a3000d05262d08006825f167c003412d8b3a001a095c59b000d04a62cb8006824f165400341258b26001a091c561000504862878006822b1434003410f8a16001a086c509000d042e2838006820f141400341058a06001a080c501000d03fe27f800681fb13f400340fb89aa000a07cc4d3000503de267800281d3132c00140d5898a000a066c4c1000d032625f8006818f12f400340c58976001a05fc4b9000d02f625b8006817712d400340b98966001a049c4b1000d02462578006811f1214001408d88fe000a045c47d0005022623d8002810f001c23c8004810b001c23b800480fb001c23a800480f7001c239800480f3001c238800480ef001c237800480eb000c236800080e7000c235800080e3000c234800080db000c233800080d7000c232800080cf000c231800080cb114c004405f889a002202ec3910011016e1c6800880b30a8c002404f853e0012026c271000101261378000808709b4000403f84d6000201cc265001100b60958004805704940024029811e0012013c05d0009009602d8004804700a40004021804e000200fc025000100760028021000d006e002801f000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x80e0f2826317c90796133846908d6080c102846703c911ae0fe8bb088d311645e0446796fe12b45c044659a5e001c69844639ad200146b5438794b2387c1c38e2088c3298c73e89871cfd10b65318ea9085a3a9a22fcec703b23b22136cecf00123b42135c26317d209b422c82091789098e135845f03fa098a22fc459178511766ad87651ab9078e0f18a5a88b32eec0418bbc88af305460b85570aa206da22ac4910a81114e24b85d6889f1614303444d8e8a1eca223c7f3088d00d61b580350a89111e3fc81b6888b1644041868503c50efe73183bf1cc90c063028301019a06da221ca6312462c444924437907a2982180c601024e181217bc30105ee06d20f6c1ed14b510c62168a62883b1074533442d93ba10b4533442f815e0e0c1a8442b830e06240d7442593b223cc4e54417815e0d42204c3d707b629c2124ca71049207bc0f444058ec62192201ca6507be04dc1e5404181c206d402080c08803066c0a5824f042d028604d8a58813b027405081ae87ff0e8c1d081ae87fb29843a588b710260fee4ec8364879f29844218b1110890d9641f8a6086c7247c531435b90ca05d442d435383e207aa19bc1e303d200ac196c1f303690cae2a9855514e50c964ad895712aa25640db854d0a9e29ca18fce6312ba39920e3c1c7151a072a06ec3cb14c9036e2048216819f296c20b841103c500de2708540804b20ac18f40218f0a06c200fc9ff020a219200cc025003e00840678019004500d62738a608067326c658403199ca07dc673402381b6296200cc0cf006600d452f8031004a00dc0018023003e008400c8a6706760cf419880dd0aea298a06ec3c514be299c19e832d14be0cec06e8a5a862f29941cb83ed07b105c64238a6082d71d8c4ca8326825f29941cb83ef07b104b64328ae910c503765048a5f11ce0dcc3b180dd10ba13cc0db874714c503761a981710a7d00660de83cf14b600840118037006600d452f816b004a007c0678a5901ba1c6c18b84f5064a0d8c0d8875d079e296c0b58583140600840118037006600d452f8025003e033c52c80dd0e360c5c192812f0c1e0064096866d0b4e15d4531412d837a0f3c52d816b0b06280c0108023006e00cc01a8a5f004a007c0678a5901ba1c6c18b84f5064a239c307801106b61a443808707025a1a942e985a903620cfc3bf832b131e2664539833711961eb2195c38314be1dfc19287e506560dcc39f8a6286c7183c2d485690ba50cae3cb873511f6298a097ca5b025e054c37c87090d22193c10c431794b6280c2c186890d160c5c327812d04321c24192833082d700d452f8325079e296c01980250042007c01b80cf037a000c01a8a5f06ca296406e871b001e239c0b584f309ea06dc171875707060de43bf8355036216a42c4832b046a170c2b388fd14c50cae52d871b14be239c0b584f305c606dc3ab838306f21dfc27a81b1066215bc531416b94b605ac1b1832a87f3252c58a894e82d7296c501816b10c2216c0db875d02420d54347436594b2094c06e435b94b60d941ad869087ef16c41eec56f0acd0f661e48a6483ab3a440ea8e9287a3288451b43cf8042007c01280cf07890f1e2b781b0878b296412780dc82eb04140ba40e98ec627fc07443bb94b2096c06e43b981ba296219ec6f906790ede0db8745108d0cd619a8a5a81af296454980d68667271458589ca819f00d452f8325004200dc01a80cf14be0ccc1b98a610e96298a19ac58f0669020e0418a58875f372c6ee43ad9c56074c71643a79d660e9a1d4c69314b505763af815d1299075e0eb8ebc874f075c75d43a592ae2554539430b8b52162c185439993f227bc539439388422ae420c439184362adc10b438f8ba204ac2e7437592922cb44a64353821a0d4a1adc149025a17321a9c38f036d0cae52d83530c960c32191c9ff06e904be0a8812f0b990c562ba81b681d30cfc42d40cf806600d401b80230042000c0de8a590106033c18a835b14ce297c19680e90326085a074ca5f06761be42d583310ba204ac4738373065603a41918a62871f297c19581730f5103a626c80e9036e0e363ab886286ef18dc2b3435b862a29640678037006a00840188a5f14ce00cc1968023067606f41ad86f90a820cc4289832314c50d6e0c98216865328241ad43158066008c010803714b2020c0678035037a0c541c68329042e2adc10d431594b2020c067802300420e3c019803514be00dc0de800d0df20c54192833106ee0c8c531438f842e2adc10d432994be239c192837300061be42d583310ba204ac19583290eae06dc26c832314c50cae086832a871b297c1bb438b8b561c3430886088713184430a8a7286fb266c1e443798fca2b843f14377919e29821bac76310b50dce52f87ab16321ea20ebceb703ae3ae21b8c58f128d0d4e52d833f14060d4a1b2c125024e17321b1c589067d0d86329865103610d6e2c78688867f209419f43558c9a192c0d843538d12216c326864b0eba06c21a3c5150a8103ee07d81b08687237c4314341833e085a19fc82303610cf6384819304310cee4c18a628673180457d8602866f1fac3f68a72866b296c50089950d12193432582ed03621d7c4a3424b8ece092a199c8d911820d42198c5cf15f6173218bc31714b505c652f811505c606dc0b887a8865f27c44fd8a72865b)) (q (ReplayFast.packedGroup 6 0x97c2868d1884fb09f42858d0284fb09f42848cec84fb09c42838cd684e309c42828cc084e309c42338cb284932ae42148a5b084e0922138c1db051232720edc1db04fa32220edc27103b631da017c1bd00a600ba1bbc5b511ee07342c5857106ed0a760e688fd0ca20fda142c44b05390a0e224828483cb0794141420b83ca30241058461183909c60f2827108be302a0eac1d50859156e7308e6e8ab3397c73745539c82394a2a7ce411ca1153670782988a7b37b4700453b9bde37fa29bcded1bfd14d66e58dde8a6336a46de452f9b5636f2296cdab1b7d14a61468d94840f343410345279a1e081a292cce319ed148e6708cf68a3b338c67c45119972332a005c00b19510a460058ca68507302413841e5850607945f0428397ba2fd2136cebf04d909ee75f8ec48407080c64842558406323a005c2030016324a102c25518f1080e288827b05220a0c10282031885144612a8c7c88f3095463d426d9d8609b20ebceb503ad10b6751842c88b33a7c23c41d59cf207521d6ce7708b10a6670e8298852f386c14b43879c320eb41c38e24875b0eb4718450f9b3611ae22e8d86851b3564146428b9aae0a2a140cd550501118e6a8827e88bb0a4c23584631a9e11746af446388c635b2235cd771af1081e68f820684ef347413b42659a360992232cd1704bd0a4e286829308ca34542358d2488cb1194699450d99fe142e674850999a6141e65e8505995e119e64c8289990a09f60ed8c7284e3306c10541db88c2076c144827d1876306413841db83b6319a230cc0708bf2f745f841fd96e207f214fcb6f03f909b614f826d08be3b32136c26d1da90a7e14f846108be3b2a230c26d1da507560ea8e8f08c23a120eac1d51d31116622c8e8d08c23a0a22cc1d51d2d0a6614c83871c510a661d68e34852f0a5c1c38e26852f0eb47194295852a0e1c7114295875a38ba146c28d052a11746b3429588c635d2146cd771b010a2e145828d08ba3592146c4631ae50a2e6bb8d7e85030a04145845d1ac50a2e2318d70850335dc6be427f84fe0a0422e8d608503118c6b7427f9aee35ea103c20704fe11ac696427f88ca34ea13bc29904ee11ac695427788ca34e2132c29704ca11ac694426588ca34da12fc29504be11ac693425f88ca34d212ac255051a081461f828084ab076c635420b84160a2c13f82771879082e0ed8c6883fb099422c81fd04be082c12a846689bb23e4531443f9d0e265c7444405887e101219bc33714b5040e0e681410232040a26bc0010f121d7c39a445394c22764239444f8386137426b44258c1e113a031c1c300d2018a01ac36900690f763098452812b070c04a808100c50f46057819b049e052c1114353839a0f72195c42514cd044e52d811306a50c964aa895706560c92004c00907a1140e28980368643070c19042dd85ba299a1e4c3c914c9084e28f86390425107e2a18ae50a91035e20f8a668047035c011430b92060c2a280c41f14cd106620c8a668843108453344ff8d22296a27ec68d14b513ee3478a5a89f31a2c52d4007800e1c9227bc0010e6913b64908a6288a300143be41d983b21142272c84514c113664208a6084e7000413944d590862982261c0030985074e0e988f089a71ecc52f44d18f62297a267c1cd02050e560e98394899b07442d344cb8386018a164c2c914bd13260de802e80c3000c03043cb879629921e6c3cd14c9131e0e6856683cf079c52d41e983d2296a134c00704d107ae0f58a5a85a30b4452f42cf859e297a165c2cb14bd13161e98a648983248c53144bf924a298a25ec7a914bd12ee4938a6289731eac52f44b783b228ba25ac7af14bd12ce4e28a668963002451b44af9382299a251c91d14c512864e58a6688b7271c533441b9386299a069c0d314b10f0620d8a66877b070c26b42798012116a133c3bd078229c2023c0470946297a102c27904ce307c0458c2114b230146048bf3040a2f640588bda84cf3014133448b830a12261278222890f02b405481ae890b1bd4275854486df0dbc45b835089071d8c17f4481992a185c64b447f8012116a06cc0d914b111f60de878309561222113c60f044d11ee441888714e5119e2338b8284cf099c606442d885a3ab223cc42d1d5507f60fe8bae88b311645df447794c21d2c468883e88eb1eb452f447394c20da41b78a5f0e96211a177cdad05de36ba238cce50d3e339a237cdf110e237ca236c005036911ae69181df1a4111a66798cf519ca339c66c8ac119a111366d687f11b5d0e4e3448a5a85ab0d3454b8356859b297c1688a85059909be1f783c884d70b8c22681b684c702bc1114259823a1c4452d420d93ae2744539420990da21a453941fb9016203c16a8a6683c3296c0f781ea83bf096452c41a5834e06940d741dd8726299a0e7c58f0c01071e09d821881970c640e340c3837a1222005c1dd08d2032c0ef8203188a07841358263001607ec10481cf184a309c10680c317b6305c2918bac81872ecc5e3826f17b230545dd80c314b109be5ea8bc317a62fa45fd8c05181d098e1318be304de022c5fb426b84de022c1358bfb1822002c613446983b631ba0eecc8118fe11a40ee8c7088d3080c6208283052209ee0ed8c6c840709ec23482671822080c1358bfc88d3308c1338c051819099e1018bf917ee0834102c1e517bd) (ReplayFast.packedGroup 6 0x1cfa3a6c2a70bf91a363468a60865b07c4196474794ce10f40c580d686530ca452d47439036207c0d8473f903e13d41de473d94c6276c35e409d829a003401d809c88d333d42348ccf19b11ce610f8a95042d1cde4ff832a813b06bc04e84c88e6b12ac399c5ad08fb124406143c3878629c218dc5ad08f90606438831a82ff05fc0c08a708e63110472645c98b92133a347c4e7036d147e290851f03610de634783788e5f020c42d472d91be216a395c6470e53280c4e6472789c21d040d8471d8e3a298a392c95115ee252a391ca6313b223cc38e47218dea13ac2a0471f8c76277c4e6471d89da2bc425d471b8c8e28044e647198ec213da38bc9db139905ae46f816a83cf296c0f58a9303cd1c4e4ca82368e0b16ac2ea40fb91e627fc4e6408f811e058407d469f9b3236d46db844d1b0a11820b9c4d30bca05cc0db40e5814a19d2071c0e301ca29c234eca630af2261c2e7468b930e0f3230ec1df0e2207aa2a6c1d1036d14a6530868b09b110fe21f861c88f31a742a642958d3e1a7414a43878d3a0e1a14fc29f08f1117e324845e85031924140428b8c920a2a13fc6490a51095614f8254840b0a7c1024203853e080a0fec29f0c9207f413f425f83fa0a7c324825e84e30a7c0fe8270851307f414f86490512371213ec29f03fa09f20edc29f03fa076a045c29f03fa022a288c00b0a21075621f81d4875b10fc1d645538d3e154a2a7c69f0a9d0a5e34e829685331a7470882988e031a7c71e44418d3e38fa12ec5130a2e06c20a1c44107d60e1412e8278823b0474267413f827e050c0d746ff829605340d746f7806233ca365c3dd092e184c36546ed836e157c3ac894c8dd3265c1ec46e78ebe0672372c4d9161a1352371c817103206c2370ca010cdb276433646df94b2026c06c46d18bae1b2e57885d08d9329941fa814707b11a3645d868c8d8b299c3238a03095d1b0e279885e8d83157c47983f88d7b23cc2af84be8d770514126821e8d731d240db46b589221c0c2e746b1849e026410e46ab83fa0a7c0ed848100651aa61ef813b05d70f2c56783cc85d30ba41758a708d4b1e2c27cc8df11610bbe1778da11b0636321c9c4f916020e4a351c3f90ec60e944c889468d271dfc3c181b085231d041b1400b853e0a443518c830d421a4c00546a384aa002a350c17718e11a7e71b84dd1c710a7e61b8319187107f60fe849f053d1a7670a867d1c251a4e10282028d2304ec1f683d482cf059c0b988628beb17d452d468f82e6059c432468d89d60d92345cae502e11a263b189528d0b0514340c253072119fe4c28a628cfb2354530467b807a132233cc0c9018a14fa33bc60f0b0a180a33ac2310276086a339c60f0b06182a337c60f0b0608d2135ca5f05c609aa336c8f3096518f62c882348c57183c2b9822115be175a105c24d0c79079630781b6820b216c3158865020a06da045c1e50116082a23ac2e308e919a66c68da08ccf1c0c11c4177992a05dc64b4657839e163c32b46659976330a304ca5b0b0618240a483a889ff296c2c184ff02921822331cce50d56339a07ec10501fa1352085c12102161352330c4fb02520e4a086c171021a0d920cec73d09ed066e10488648323066c0ce81ae831f063c0c881ae8cb32194082885a8ad315a4263465781721822135c1b704d61d1456f84d08b4b296c34c85a48cab131c0d8464f9bd237ea326c4f5036119266a5823f1a9918f60a282168c5b0fb4262462b8eae21940b987e48c4f189c15f88608683093c1a0462985c606dc3ab87e48c4f2ba427985f28c4b2bbc2e846239cb639aa30fc38305a918760ea83ad03ae116413d83a704d9099e13381b48c2f15e42e646118d3606da2ffc5a90b5a06c225accc319b10e7e1cf8a6488eb11d458684b48bfb138c1de45f994ca0fbc2ed45f58d3613cc27d45f3857e06dc3ab88648bdf137c1de45ed842e2aa410e448f891e030a2f5ca5b0b061a6427f45e98e96179625c80c509a50ede53082c1057e13a41db45e394c21d2c4f683648bb3176453245e194be12744c184b88bbf13ac38185408bb729940a283d88bb305141fa83d88b972964057825301b1168637c85a08b9316444a345c7819203142a145c58ffe1fec53940a394c227b423b409f813e028c0d745c3932e0f3211fc23f14c116e645a88c5074916d652f83df008a0b222d3c1e7154a07a22d2c58709fd168e37985a18b561baa2cfc9d914ce10c40c5841c8b3b26540e744938926030a2cdc5b70b6a06c22ccc137035d165e192855f092e107a2cac98f0c2a18122c9c7db0fbe059c180457f8b6616c40d8457b8b8a17241b14115822a04840034567892a030a2b2c5b106a5158e47a88f70361158639f84f684d709ac52f450f91ea143a215c1af0856040a2afc95912b606da2aec0a30a15143e3a084d6873f0f2c55784c48343068c0d081ae873b0e7c1ce81ae8a1b23cc531450b8076051c264450991a22982283c8fb11fa06c2282c8fb08d71d7427b416382be058c4a342959c76385c14a44679bea3812232cdd31bc5118e6d88dc484bf097c6ce44619b12367222fc46508c511766758d00889733ac683427184e23352224ccbf19a910b665f8cda87ef31d4646429398ea321a144c27f0a1e36ca13fc25f08d6367a12fc28904be09fc1498d52851311746c5425f84fa))) (q (q (ReplayFast.packedGroup 6 0x14fa355c8df0fed0b463a0868c80bb297c3eb8a7105a201741ac445986fe0d621d3c459074d02c645e80b10d5510fe461843e88c722fc2314535917e14d21d7c8bf075d097e05888bd04bd09c605888bd04e109f605888bd04f9076e05881da811702c40454033917a00ca288c8bd0a21002e45e800b197233320ebc8c303ad0e9e46183a691db22fc6e348eb917a32da474c8bd1969238e45f8dc88bc7233c2f144e58cf21f720b7c679057e06dc0b784e491c31d8c4a8404b80961322210ca6708422af41e048db94161fea46cca5907060d3216dc2db00450d5e1a78a9d06ad235e1c180af069923562c2895b10f102b605682c48c231a64308403d807a00ba056c03d015a00ba2dac03d10c5054e243834c825304a40a9894c8513297c1b485b483fb22f445f80b103fa118c4638288919715c4324444b8896099243fc74b10fd231e2338d9891873abc5058eb0917f29846e0880f1b8522f66558195195922e653283df073d1bde52d8cd119ba1bda06ec4dd01b922d60528369069d22ce3988e5a91531e243c581b0913b298c4ac84ba8b3304f42cc489b88ba117a44cc5190f161cd2449ca6312b21c722f6c24f015e17b2448c24f027608c404c8222911f0e0c04d8350911b0f841e6488b83621d0c27b488986260d32443c32d03d9220644080b197b22f6c0588a58910b1ecc6d2443794c2233c27584368daf33f436b48838c6e18e40d84881980a022a43fca61116e05c243ec13b10f70f7c1e6472794c214a439383ce90f3253458b894e90ef05040a382c490eb04f409b82c48e8f299c1cb8746838f08ac0c981c681df03bc17c83948faf0d743eb42f79b5a0bdc6d7455384ca33bc682454d9b5a15346d742658aa6099222fc55308bd09de2a982768a4f154c29342078aa6081a0fec55303f9097e2a9825e8513154c1444863815a01442644851815e2962394c81d0e51213e53389df101612ca184ca6710260c22332ca67144a2074257446999e611a423886648eeb12a43ba484d85a610f44a4484b941213d43fd484787c2110a422ca6507be04ec1e548438d762a5410544ff94b6182457484fe90831d5c435812c89470f8425141d98852076233fc78b09561f6a1f0c3e10cfe297a41fc9471652252241ec9d901f520ee532862d15560c5a377c6ef0df629ca067c083019d1eee25486130c090c063dd8300819707bc065468f8d1e298241cc613091a1b42015ca5b049e07a401581e2906f020c17f40dd8b5e037241ac4eb0a7d2086512836101f51a3e34782c08fd3298443587e8878b01ac03885a90ade1624410402994b2296c03f824f078a00a40f4476980fe1da20f7c1f503de29c2419c07f0ed520c62c881ea905f13c4227411794b607c408b81e6905718fc32081b08ae715cc34c860f099920a60ef8711060d131e2c684c68aa7344c3848d108407154c10188251915080e1018ca2904b325464b8ab31905124e28b84929043141c32a481b94c615e43a588058946200e59483629003256c530855f09ce0b023c3c22b015e04ec2454187932e0f6208ec18707360472147c99707da253a139c28f04e5123e3c3848e8c5b0e5c31647ff89c20ef23fdc85b163a21723fbc8e7069a1fd60578a588fe7051411147ef849e29623f6c4d50dca0dae1b58a5e860b208c18247e3892e1f8a3f5c60f0aea17523f4c7490a511f9e15f81b70eb621923f1c0b90da11f7e2c3894a8faf0d9c53846bd845a029410c46b994c627642af86bd0e4615d435c47c7815e1a12292c2191536087a28ec5250a3a33946738cdd19a22b0466747c587fe1062324ca6313b60d8a083c543020e15022a7c22d0326088a220c43113b21d1a14cc29908810a0614c854e84cb0994140425584aa328a2a9c203194911062208552851b1104727428b851619241468d968f7f0a2c6c947b38516364214bce0d052d1ec60588a588f5f02c452c47ad816229623bcc0790ef11d36038874c8d7b1af4531471f90261c7a34ec3df0d391b9e3bf86e68d531aa4532466d8cda299a370c6e114cd1416411850487a7265c1e9454d8fee0bdc400854c8637125418d43c39cc639941df83c28dcb1b94530450f9022143a3d5c1950b5e1b4c10b4243847e090a1fbc29f07ed0c8627084f50641036652c807f01b10a961528a5a87270e4c52d47a98b22163c0f687a7849e296a250c9ff09411e964ef845a8f47280c22d47a1814e132a3cfca6707fe0f0238fca250e3d1e761ff82728f37276453347998a0e12ca3cbc74b14bd1e56533880b13fe19b23c9c9ff05e11e46705829682bf0a9c0d8815f10c91de63bc8a628f1f08bc1128a708b271c442c9478d83be085a3c2c80b140621823bec49d093e0b223bdc80b14cd030605280c08ef3157c2bb84ec8eef15c426347758c26181a152c24f0549182e06380930c1507260c9822d03911dce1c18358816702cc2654771814e02ac0d7476f8e96178223cc4790a9d1db66c28d8c8ed7296406c8a8b07711c063c4878b0ecd091e11f8246870f37dc3808e07070d169e2d38a5a8ed3007400b8a5b049e0cda2a3c54515b6151a0f2c61303c91d9e322864303611d9660b8c1501d629623aac9e7096d1d462268a5e88cf36b45638dae852b119c14a40218f0e00823a7c8bb116113f627d8af509f917be31984f50bdd1cfe28a84df0c66) (ReplayFast.packedGroup 6 0xac415788630b3f0ffc1ea44e787062962269c39705b5091e531823f14be260c24e88cf06e5012673983ac807f04e40d8402194b200fc02483a300420e5c02b83f5048d12f6169859e856f04e447781b0818f125c20f80c70da10a0e2cb832509ce151a123c3831092013c156824305060b9210ac3691091008652c803f00920e8c0a984dd14c608fc52f89830536008401f839714b2187c52f88b70092298c4c18a5f00ae08fc1fa8383009e091c143828504961fc43c084d280431be4467849d097a140c28d8021020e171c2b78215036d00fe52c803f07ea298c2f5823f14be233c24e8372807f015c1fa838307b213140a082af056e0b9401f884880c7066403144c1887210cc204429b94c615d44ad84c08507092c141829a8043297c01085e090f704d443d483393da259211ec3db04791c66176871880b302644e5404f809e016417240df94b2037c41945eb930e13122c0c6470a0e17aa2b4c5810ad11b261fa86c913a20f624bbca59028e05040d7848712ed054e1c1815293a305040d749cf80aa15723f8c05707061fc417249cb828a094c2a749c992ba39524e3c9010dcd106e22d8b2d083509de6778276938b254457c894c938701e42bb899e9383157c27649bf831e1fca21bcb1d086d26ee6dc85348f5711346c24797815e094c3d544b98f2e12e23dac74b0f6919d604c867493730da41ab4621857e188410449b783be0e424dac647096526be3c086a914bd21864308b1310bd268e17189a28753296c388862f075126ae04b82c6892712ac24949a98b320f2a0b9c10d02e605c214bcdf7052d269e04d8772934b1efc6d241a383160e8c1ff82c5130902560d18094934712a43f043a994b6160c34c83a88cab0ddc0d8459b8b361952223c429088d21262438772826f139c4378848821304dc08449658362158c2b88362838f04ec0e38a9b12c9073e2cd81b109561c440e749a18e821c624cfc62f0c2219aa470c43113b20f02136c9ff11c1075e0eb826c933b163c19b499b8b0a25224c8c75b107d1f2e473834c8e531c440e7858f14021f2c41f461b89c20d922f5ca2513b21ca21d4c3a915d217aa30cc6190c3629ca4c5cb130d8525761d883ab083124be04582928e8b36e4474455593da230a231c55f0d11111e21380e285b710cc23141d3888e074a120c24103c104c6098874485af0b5c16d433794121d8c41f41d38aaa074a196c433084e035a17cc1ef05f20cb203fc01d00fe0cda489c1e714b11a3e03e80770d1d23be289891291c7398c4ae8e648c970b141a645278aee13321e2c1930d790a2e03a864b07890276008800f013909fe293828a840f081c145427b8a4e09fa0ebc1d704f514d6471853491d7238c6ed48e991c6376212ac25511d5080e10188ea84ef342c13b48d9994223a20b7c16f14c1208640e882091231eb446c47c58f8a299a3d3c63b0f4d21f647a88ee88d720242354779925e299a2a2c7af0a891d360cf88908c5b21f453245e38c5a29922c6c07d0ef10f8e033874c86f723dc1bd41d987c6076222fc5e314c104e632188f70b1a159201ec1390079117622e845e8dbf296407186de930b01a404a497f92b6160443c49778102034a3aac8d30ea925d643c8951141611122dac369111d04ce09985b4926f1bf437883a492572814495444b99de112a196c93706590bce15f855f05e606da4b9c361107925c6202859e92df0014196496d833e093c131496b8abe25424b4c00112cf145428c81b092cb08ac0c9821e8bdb06142f6415182a22522216ce5514c6390c18f843e806700cc216496391be19fa22ec27100621172179c75b0e92114207ac2f3036903c660b80f1182900f6055803c81e703cc07a49618ffe06c2476c0c70126180a318c63108bd1a7e043807b010a1bb2318c93308b90dee318837a817b02f42a0446791da119c34f495f8862035a4a7cd0904ed07661b381d89297327c47444ef9b6a23b2227c4ef089d24de17981ee926b00cc662493380661122498cdb511da3752488c55f1299099668282648c4700cc6628cd88613299c415830881eb03d4538423b884e10720ecc23b03b109f613e845e887f15643988623087d1d16115819312211a0605786808c530afc31481b705c62c4c3a284508eef1c44337450b8c1e15d42e9437b8b1a1dda04bc051012e142a01dc03b099108f611e837b03b1122e04c822d0915123e252848e925f10d4231c4270a01118623084628c6718c431981b0925b0d443f64039842e00e410c492b8e2a12c23d3c1950c6a1e9c10b492980fe06d2493c24f015e085a2e2cdad0b8a36ba492c8e70c4d248e47388fe8d8721bc36149138c8a244a490c0af0681174630984970ba1151628d834114b102f605e8544923f06543238219045524761bf835d06a1246e0f781e69233145c12e82a708d5245e33e88bb069d245645d8540922713d43ff491184a6098a487c2bf09ce0f3a46cc51b11b12426403862691ff19f445d835088d71d0423545e389d6178a47dc4790ab123e605a818e91e3061435d483d901620f244eca630e922272477c7410ebe13da461c7e90d1d04763a083648213042408e45058e8214123acc4a503610fe62af895107f21d642c381b6817f02fc30248bf8b0e0fe245ec2a3021606da3fbc709083d012e00c804a84bf097c231453f8126)) (q (ReplayFast.packedGroup 6 0x13cc504858f09fe195c0db855f0eb6254a3c2c28b0361198e1f483f314e1129e16286aa891b0e8c16240c3891a129c061419d8d26067226bc4ab0f1614642d684910185128626b8a6288ff27fc2508b05095d11de4798a62880f13cc4378a031016262c3c2439b919e12744c187b486c715fc2e742c9804229920e2ca6507360f62086c877025d03563f6823f05910256018866314b501a6034880b07460e8404f8a6313b20e5c20980950f02043204ac4bd069a11dc4738817090627fc3b180d50362162c38b406994c60e5c20981bd07fe01a452c80950e6e296a034c1bd00d20ffa090c1210abd04360868407082a1374531874b13b2128c4c1836300d20c640e2822c821b0e8c1d0809f14c6105420981af037a202c4b983690a12298c23f850914c61d2c4ec810d134125ce4b986ff045a08624b9c34f144a15844b949a194c6260c24d86b88773020c1dc49898e121bd410c425584aa3254101820518e22ac464b40e3814a038a4c2c38311ce1d8c193438180d60e02348c04f0d2124ae03c89a28e33021c4e145b780e61c62180c7b9060107fe37c81fe8ac323d42b044e789ce2992269c4d314cd124e2db849290f721ec53242db85b6299a43fc99312550cb61968a668d1f0214347470790fe298227ec4fd14b50cce1998a668497262412540578e0e015a40bc817138d06260c4898491df203447744a18942299a4cec55f036e1d6c392498794ca0f6455584c487f708fc1fd8a6092ef1be4443496591e6128246dc04f025d16f62ba82008b7716ec2de854091a31bfc1ec441b8836299a2cdc9ff10c915f638486f9043915ae2be856b0b3507fe38488f08323093c0c8821681c708b44df40e181c207fc07148cd941213cc3fd42bb8576299a44ec6f90b561b2a443c5ab0fd520764438a5a8d8b299c512881d05770aec59586c49127141c53348918c7621264ed84b2903729940a083a307911e763ce81ae9007299c50089b48fe3261c53147df94ca0f841e547c38b5e0f2a169c2d31406106238bc995107d09d615f886484e709d4139464991be04b21dcc8df06450bf639783b885f318ec38b42f5884a0afa0f9c445128d07c60f881f305f20bd417e81b489af15e4324402585da06c401284d68f4b276c40e80fa8f471c3438a820888d3330c37b8cdf08d11dbe2c8858f03c51cde4ca899c8df70fcc53246c18f620d321b5c8d106d518ae2d5862a877b18e41de4137919e04da092ca6300f2256c09286c08d630fa41e644ed8d2611aa092c12509d91a4643181ae8ccb233c28145618ebe158230fca6713fe1992306c76311b5176e11681850d6113261ef8690898f1bfc24544b989361b42251c4a314c511fe52f898309710fd633e835687030bb42634153870210ec23f4023858a054a010ca630046008414242b794c61d244494167875e14da069c8df115222c202bc9810ea9008e15b8a5b0c1a1be42648a6307ea187c52c805704b6176c26e83a107461bec1c1848712ee034c47f80230d16020c04083b707fe00bc24f841f020e155c0db82f30f86059a2edc3f50bb51bee189880702a51b2633e88c28c3f0fd43d6851b14b222441c1887706220d441ec83ff005e0b0c1e645d989c2151a15bc4c914c6008436485d91176201c46f86a511621e2415b45d987ea17641d083a314b20e0c0a9848710ee0b141a8861f005d1b261fa87ad0a362964448838310ee0c441a883d907fe00bc30fc2c3079907d652d818b086a07d2306ca590992025c273860c83eb07d40f444e78026005427345e986d217a2306c3690bd30b144d3426184c209e2273c3a30d9113265318a5f13061d2c467849d06e5092e37d824a897b027c1a743c78de615e42ea43b794c615d44ad844285b316ac2e842cd89d2267a14dc1e50c19090e47a89a0804300845338b0b0f2a298a10ac6130ba501564ef83b680430fd42738a1d14462bb44558897114a176426e83a314c6008443b834b058a1a2c0de80550992268424f84b9139e1be41418503078e110a010c5d914c60e5c1d084dd09ce229444b889f11562bb45118a1d07ea187c2ec8a6307460e84010821507c2260c52f82cd05b2090a10ac5d907460e8453184dd09ce229444b889f1156296410a876314be17a43a5829b057e05cc0968865097a296a30fc6f90c3e0a0c43d87a30d16298c37c82831342296402b83830ec61cdc3b78a090fbd1e8e53184dd088615d41fa8a630c3e21ec1d183a109ba268452c80570706121c42487630ede296c12d897701a60f3404082c3005e0ffa3b7c6f911de28242f0857f018e1f9a2f4c5e914bd1cde52d825b12ed139e52c838307ea139c1d083a314c6121c0a9835110ee0b143458863093e23fc39b82c307991cde5318a5f0e960dca273c4e7061e0c4436446c391920e2230fca5f119e1dbc52f45e194121b0a273ca5907060d3405744a393da128a18aca630abe12fc44e8314896f1ad40d844a394c6260c40d42e5919e12741b942bb94ce191c3d142b1828a0f52010c2b100420a1453142b18042299c585879514c50abe12d82ba84972334125428794ce18ec3d2428594ce202c39b424b9436275425b42479006128a121c09f06d20d620a3c8e70605013e0a389d08043008402183f514b2015c273804f04860a1c1428247062221dc125802110ee0c5a125c24b05ca) (q (ReplayFast.packedGroup 6 0x13742fc856309ba17ac4d1805b03ee250c49d83f103c6296c27980db036e192453040db8a16022421240d784ba1be422a405b91e629940fb81e314b613d42b181bd14ce13742fc88f7127623d450984ab01ae053c0a5859d14b20b140ef87f506ae0d3402d8385130a297c0c984d312ba087440f84c481af13744798a6707b20ec40f18a5b0bf2064c4798a6703ee250c47b893b11ea137420c80d709ea21442b18a1301b612ac341481f87ae1e3a341c1df0671078e4798a6709ba17e40fb8083128624ec21e819f08320c3c18889fd076a14bc2b184ab0672077c34181e28def021417940a991021bda027c04f10ee02a41a641f791e607dc4a0893f09ba299453383d9029a052c16286ab0ff6298230ec81f0e5907de30e8a6103ee297c3a588cf120623cc26e83b10a0210c4533895d14c20c4c52f874b09c20d92481c5631306297c24a83728c3b23cc0c98a6683ef23cc533819314ca0fbc48185ab11e6299c4ae83b114c20c4c1da8941128624fc594885f10de21ac0f282fd0332187415f857503ee1332481c8f314ce257426e8a6507d60f9448188f314ce2574189893f0e59240e188830f0dfe214452c8525123a0cb43c747ff861e1bfc49045158a2a1ffa2cccccf126513b62768a648a5f020c27a8a5914b6093c0cf81e289db0f7c4d443ab8fbe0eac30041ad94b6334401881ab99b209da0d4c4ed0361063651081ab035206340d683990a5d022e045894b11b22094497445f8b0627ba21bca610e9627b421b845e8a2314442cc48eb88da239c3fd8a60840f1124440851d0dee081a474cdbb11d122866dd88ea8a6b36ec29a47bf9b7223aa3d9c7bf1b4d14b63d9852c84cb33c4132425584aa3322005c2550015080e1018cc69103080c66444498406002a058c0b108911cee0588cc487ef22041fb429f91020a7a045c08b07ed19161f089970989190e39d81b0848f091c531412580fa049223fc47f14cd073e3228643039d205e4548816833b01d40ce42599206228208dc11b04b124ae4b28a668c3f187c5334649810e1922417c9ff12e51ca603b892a8dcf2034417429b80da0a6a2b5c8fd0ad515863bf85608487202412144938f06124a33dc69d073d13e63c084f88b631bcc4d045998a3a1662103c94f040d16664f582068a47296c66880310a45160e045829e8997296c66880310b050e0652d8ccf08e2160a14ec62f00e216c42b683808397109c10881ca820b16ac082858b053a298a0ccc9950ee90416530880b0a26145c0d88a630e822764294886f142a298428b851303620bb440586e714be29941ef819908260c44082419994ca144c28b82ed14c2202c0d886e714be0f7c53189d904861d043b18a590a3627fc3d686c1122e239c1b287fb03f2020c265841503320412265c8e707be00043b184cb0b3204142e18397081e0ffc4a3867b02661644068872903c52856391889d0abd22862c5871282df1d8c32c8a610fce05bc3ee853f812214fa3b2c8e7114211b61b48350820b00042cc83ca817702ec08242fd932a1eec11381b6841f083c47382fc81e31d94078846d08ad09e61f98278942726540e745b78202157a06fca590132093c06f429b80ea0cfc2db404780f601dc388858f0535011602380450b9d0a4653189ed0521284610486ad057d02ee05d87da81d313741e4401f91ce03a43b1833f003d119e23384ee941f209c5334a0d8f5e146c10b49fd91a229924fdca670c6a202c37049a78b1e1c5a211c39708451cbe1b489a6803300640d744cb81521cbc265489193fe2242439c8730ba51c8628d872093eb1eec57a87748d4f1c24379821c8a9b305c60a87650aa2153230bc3e107be298c381861683ef1a9c0fb8a5a850f299c405828693e70c4c40583c093e339cc5328a6703163a7416e842c81c7094c071488f86d2223a1fdc3fb14c527be641848113c127ae234894e83d7296c0c281f703d5042e151810b03c927a626e88d48687020c1a149e787ca0fac538488d8de21bf45394601911a299212cc59104b21802465c8cb14c5279624886d08cff1d8c4ca867e8e5b1d8c396452f91e60be2296c52d0a5e231c6d249e394122644308429391020a4a38cc6f509d627b438c464b8266192a3a7c8070e9d2786645894a8bb322ec28a85d88ad701ac03880750ca215aa4eec4dd072e1c92011c8d7061e008a4ebc9971345187e479861e93ab07e41fe491f93fe202c4e64805827602bc48f878714b51d4e4028a628523298c47a82908c5b265c316473b8ea61cec445458399ba33ca2b9c5830ae50a6e2d5829a93a732ec018827c93a322ec2a5c4eb0a95272e26e8997075625424e3c55f1389270e0578a588fcb201c53047698ed2296a05dc0bb0fc91a5653283ed07b118460db861109e61a524dfc4310291127624e85cc807f23bc01f447f85da11fa0a4ca0b14061402033c06700d622a446f87da825704ac0a4866a936b06c43498492934716bc1ec49a18af20d8a119c233044521ce57e85cc8cf704f433d42e585ca297a252c18f0d79091e3f8824687e3184c252860684a31d6c439886482a709441f881529317202c530497394ce282c5048501033e296a433c4f310de219a4a4ca090ec6252240bc1b10eba222a3f6ca6507460e7a10dc1df0e22086a324c2bf0eae201c32447b58bea0b8a3c5ca5b0652) (ReplayFast.packedGroup 6 0x27b43a0871c811312ac32a4007800e1cdc53140078be2296c1dc8a670a36297c37a84ad000e06f40448a5914c213ac073891501360eec0408a6507fe19ea003ca5f000e298c45288970dea26542548a61055e13ac4f688d50aee0d940f989070695001e37a85fb0a361bac31b86391152220c46f87431162231453185630c86205c2fb85e7132a12a446a887f02ba001c0db43b98762298a003c325000e16e21d8c63b144a1e921a5c5e70e090d0e49a81ac800f1abc003432f94c607cc4f688090e8222e4294858d01260afa177c4eb0dea220c04482ef14b1033e27586f5019e07a404d88fe81db13bc450405594c2202c02a406181da0182191ca630e9620ca182c0830c190bbe4dc82ee84e309c4225415b934a056a105cd8d04150bbe1fa854085b30d3c48b83690a8d056649a815881270e8c1d08093012229640998487091a0b1c530891710690af62bf84b6855f1554530429b8cb225aa0d5ccc30355048622a812083d3024c0f4426f817202442e6420b8f6617e20ffca65072e09ba073c8bb0a361bd40738720819f024c04880ce83e7137445c41e9812215220f1c8f70ac9065e74e81051d3500ae0cf802a80ff296c00b807e81af10d43eb406b80d601b406b417991e60ec20bac3971222298a0b7c2bf0685058652d8cd1006218c2073c0e713a1056e3a282ef11d1056666c80310aa5050621c843314e104964c187eb03ca12e40db411f855e296a02ac05514c104560ef871103d1040e1a58e02819f1bd42a540cb911224b205dca05096102de43a82ea813f16ac3bb40758de618aa027c2931266226c6cc84610a9a07f2004c00914c5011e00781a10205007e46084f88013002403a801f14b22984405890113b21d0452d825b000227fc29482bf0316049446d811f0579009633e8364803f26540128a6113b2007c0ac816100ea296c023800912021d7c00080c901261f7447381790a5229640278921025e027c20987df04da21b44728955064a223450d8754813f00040ac89010ebe0d3424389ff0175009624b8a6100ea296c004809f020a0024023807514b6007c53080cf0efe297c0b089010ebe000405b81150fba12b42ae81a1004a21a42cd40258012007c3bf8a5f02b229843918955008e01d452d89d902c224043af802507c20f6c1eb824714b212840ba89b9013624741c2840b0195027e0cf809e822b0584473817514b1033e4ec877f14be05640b089010f6e1ff43fc80cd004a0f841ef84bb12ae062c04f80cf0dde28844fc84b10d6e2732067c5ab0da102de0ff841e804b1dfc52f89010ebe00043f6839f082a103c2098397004a027c082841f14b21bc437e825b065e07cc182409f8416210c35d80b70fed007e00f8a6080eb027c03a806d067d027e04f80090f8e296204fc56114be2804023800912021d7c000810514c21d041d889d91442286c05d809f0a52276437c872312aa0c942cb841f08f615ec385811481771fb41d18247063205040f18197132a172204fc09f13562962023c50f14c100961b484bc80132964004815b02b2298c43e8a60801300244ca89010ebe02ec0128a0112a6208c53081930bc202bc531899512b2157c0f284a9008e066430185af0f190096036807300ea009452d8143017602bc1cb899512021d7c000882313fe1a2414d877f14be298448e80cf076a13144d1862107c21dd418883b70d560d6a067ca5b049e067c21e839703ce0af437f89fd07960f941ed81ee81770e5c4ca89010ebe00042c889450b1e24e42c28a5b05d2067c12782bd0dfe208c14d877f01760f2c52f8a6107be0b6205dc58f14b6270c127876f088a0ee43e58322801301b403a800914b2120c19f806d00e601d401280af0ebe24044ca837114b6067c127800109ee1dfc52f8a61108a27fc38985910b0a02ec0578a5b049e22d406788ea817715f416c86ab122e0c8c05d816f010612a40fc87dd0f42171c37f810506810b660cf80af049e15f42088311088a1bfc42f83410fbe0b6415f448382b60564531887d14c10dc6500837082eb01cc04d8a6108da067452f40bb932a166c191871304da16140ba401f901621f2004ca590ebe298c33c8a5b0746103c20a890100021c4c34184dd14ca0e5c4ca806d0e2609b4209840f082a0e8c5318585132a1d840008009104627fc3c488df0175002624388230ac2297c2c78a5b13fe26543b08075020a26e41a7834d003e29841b588e70abe276424187270952111443487dd03be171c00489368d071dc412783410ede020437f46799402269a310c8d114c9186e52d892910390f561ef83d485ef0bdc3a84619937616dc29a45f98e8a23a42dbc8c71b41088e09d822b0445167653088190c35155e0db81e5092e19e42ab84c284331c243798218843f087c47c839087ef0fdc4a588d9104a0a4a2ccc8e706a114be0578253042d048650582e90242217222ac5b705d10fc646f80ba85d3282c21e895083ef256c2af82bf09d207da132c43508760ba2019c0330aa60994018859887632764405871a83ef29844f684d883c729941f7881a829f21b430c862081b719643f3405b80b607dc4798a6701b60ec41da852e81b7016c0e18a6511e6299c26e83d901b60c3c37f40db83ee016c4798a6709ba13d452d843d03b9016e02d8a65128224ec26e856301b60fb44b140db930e))))) (q (q (q (ReplayFast.packedGroup 6 0x5840188185049e100449381f7073615f42d78dd50d96013c53088bb14c602bc52d8185049e15f449385af0d96202c4ec838c809f380c6f0846f0fd206746f2864f070e0a5c14c81d5052a1194602804e83ab202c05789d9071a245c1628e7303a90e36461899511e616141c643a7932a19da0e2c14b03890e6e0a680b507210e363b189ff1002254a1c4c78f048a08721bdc7d708b21e3a14dc8f3053504de3c089830e960e6c3f5813705c50b961bd88a90a0907f652f874b13060b920f6c1df0af9075672581d5063e07740f641db871208d2064c0c90a91013e2408c7119062fbc0ed804f08ae36142ba860f130612720edcd9903b607f21bdc8990f090dc61bf841686971d7c176899506e10cde14f89ee865f201c16a430594ca0f5c35842d594120b52146c28d07ed0a1e459831f050d07fe0a281fe85d721ac1c642b187d20ac216ac76311be219a15ec80707e1097e3df82bd04bd0b364dd8619057b11343b642878ab20a1a003c00714c509a67398268851b1a844f041518a6e193c23c8150850f056c735826983ae0eb40a7416582ca075a109ce490345083e6cc85310f5614b20f6c16b1cd6075c1d6816483bb0a342ad41d5851a39720d9c7310ab5068e3988e5c833b37a429e417588921472005c00b0a3905ae74d81d482cb3a6c1d3415b9d3a07520a7ce9d074d048626e8174815301dc054411990d2053a086c12114c100ae0158a5a81d3043453240e780e60672067c5170579026e40a851481270bac53240678b5e03a2031c07b0c91017e0ad8162800f001c5324047875e14ea003c00714b100d628388ca800f001c2518a60800f298401a8a5f00be29840108097091a0c3c04d836900c6166400382c5008e04640d0825b021a024c0d981ed060a079a02fca5f012e001c0d18a5f14c226e41cf83d70762001c210805f06d2026c1ac837f070a201c3b1825b028a0f240c584470ef207740f781bf0812282c1348165041d018e04b82c5039a2984010848d061e265400381a110ee1d8c073825b07620d24287806707960f240d883db07ae0fcc3bc80630425001e52d800714c2033c02c8a58819f299c5018286800f2964530802114b6001c39b40938ec618bc3ca80e7013628241b48097137216644078311061e123443b8995066e1f742c387df0c4e13b406680c50af221ca003c00714c2296c317879501ce1d8c1cb8093021a26e2049ca5f01261c4452d40938126033c473810d05a9033e42582fb064e1a4c4eb837a8127296c50480930f6902a604282cc800f001c06780a914c1033e52d86c501ce05aa031c0830dbd001e45588a514b61b1444f8a5f000e273c27385e914b1001e52c8a0914be1b1404d80970e5a020c003848d00c60ffa003c6c50ec6033c00387db0dd20512177c8bb0e410b663ee8b1b0fc10af62d9847c855f13bc126846684fb0e8c023426f8a9a117212fc7bf0b6e2282126cc050499058e6cc89a502c509362a6827c83ef363c6d0846683b71eac12f419794c20afc090417794ce23cc44841638e8a1eac105415d89e2136c1de41518f223a7421f4147857e0aba09ac15d073d02e605c80910da1043e1f78397021d04a650484f50c390486271880d0dc9043e09a83d482030afc43040e7800e29940a2812e819f29940a281fe8177299c4ff884e81530084532400794c2128c003409394b628242d24089824e0542003ca61000e00d6533863b0f2a298a003ca61011223bc0448a6114c6001c28b85630a2e1d8c504862f13da13ac37a81390af2097448c82a70cd61f443e681630ce2216a003ca5f14ca29840448a590ec6282453187190c5e001c2fd86f5028a00d42fa809311ce1f0406782f281271fec05d88b903e621ec04980a8817718bc4f684eb0dea04e42bc80bb0af2265c3e88601069502ee3358671066d02a64cb83f88113296c52f8a6514c21bd43b18089038618e428983e30dce051452c808304b602a408088b88153296c53189ed09d615e40c582ab0b4e07b45058591107e265c374860109ba09bc18a408994be29945308a6313da001c37a80e70a2e158c05486370d9e220c153832f0e821f8c04440a994be298c07385170ac629643d68a6514c21d8c52d89ed09d6001c37a80a9117221ec197813301260e841d1899703620ffc0d0864b0ae2020447382ab0cd604842d340a981ce30142c1844914c61bd453085231b0a31c404580a904f627b427585790cd6145c2b182b714b6296412d81970f5a2994164876308de37846cc8e431ce6373c0038e030bf61b6436e81450a9e0ee43f1805717de04a422b81b703b61abc3598177110a14b41d7853708f210b43c88dfb1bd21d146d785c50f8202ea080c13307fd039e52d8034811307dc38e403594ca051452f8a61000e1bd452c80350da604040734035938629940cf824d0fe6051452f8a6114c613ac00386f5045a07a401a832f0111040645c8133065e123417740e794c6298437a87e30af204043a0880903ee23d407341018c6e299444182ef057a06f424687de806b1d8c53189ed09d61bd42bc866b077200d426e88f511ee1f7c15e4035856e04a415f81b7021e040401a82d906a20c4c0a343b98af2265c3e8860106ee0d2e12182bc82b333440ac8a5a855f0c0c202844482ef160c054834302ee31c439d81ac82bb272c1e640e794c6) (ReplayFast.packedGroup 6 0x7ee53089ed10220b420e9c86911ba23240e941f789521f72027c19f049e10f4057804f043a06fc21141f1854e078612e896081ab10dc53084eb0dea0f1c36887f112f6127c50880d4822b045411a410b94c21b0c085401b9366190431f882b0e82205a00bc0170035076e145832105c9076653386351091035606a84d8839f12442ef41b3941204f20d6ca5f0e5209aa0d4c9970c01068e53388f30f25058e5338163095d05fe53389ff11e62764405833282c72cac22d413f84a604fc10b41619412163c388861082a30c7c531414389be0d1a09ec95b117d04de11589c3091104664cb88d48213282c4ee410394c607f453041018aea0cc2075c7710681036621786c881a71c2437c8524819f0c3c188813f0a5d02de3e080ce80ff16ac2d7839080c30c4418789fc809f0c443ff402382960534011403394b203ac06c401d852629642f68c708037296c1278185003600743b48aa70c35007e52c8a6100660184531804f003e01844288198809f1cdc4ca858f00b602da019ce7314c6018439b8d99053e32ec101833708d2007c67e894f1986320c0278a6714ca071c6388293090200cc4d28511041e0b3453081fd10a2373c48e816301a637844288e0314ce064c39b84d3072e11bc189888913e61aac4708e43070a10a403f815113921d8c02d81990bd6233418a40d381a6007c03088510331034e4ca87630b1e016c50480d312a5039e48781b680ff0efc1c483c280c3366414f8cbb04060cdc234801f19fa253c6618c83009e299c53281c718e20a4c2408033134a144410782cd14c2298c237819314b6058412781f704be14ec7398de10c9e01fc16e8dcf1c8637541408de5052e238c0d9815b03ae053c1d68e6b034639241c3810300c101fe2378de10c9e14ec7398de108de373c6ea8de5052e0a64721807e816f201c16a8a0908c501fe72a828680c310041cd82c4803f298453181fd00fe007c04f8a6114c622742d587370e22013c5338a65072e02dc39b89950ec6016c2c78a0900c21a2440480d38bc2157a05bca67057e1cdc0c581fb08821fa446181b71192234c279886113ee281c34381da80ff298c00f87370d51018639b871100b6073c3c5401f80c216ac37c8a63113a298400f804f14ce296c0c58a65072e07ec21e850108621fa421482dd00fe22ec1a281370d1e230c0f288870da20f844c0897b0bd6127c3be83eb059608fc0f8852912261e8c31e407f803e013c5338a6514b6062c16e8311061e299c52d843d0316134c1cb89c313fa1bfc1f583b501260904204891d14b1018600f804f14ce296c0c58a6505ba0f7c05b401f8b5629842378de1009e298c52d80611b9e32ec5f7833719860a7c1018469035a334466c803100fe12046418c71052624cc22581630c9e1be40ba827f041e0ebc29b889d1ce6146c45d831f132a39546cc8c05003e22ac50e8a230506390c140855902b609a473588b3052e37946ea81f7049a274c2778c17182a1b346d08551044e034c6c6401f94c211bc6f0804f14c6296c0308dcf19762fbc19b8cc3053e080c23481ad19a23364018807f0902320c63882931266112c0b1864f02ea09fc10783af0a6e39cc403851b063e39546cc801f1b0a36346d082af1baa379414b82990ab2056c0eb814f075a39ac72188b281a718a46c2407f94b62964532878680c329842378de11b3232ec19b8cc3053e080c23481ad19a2336452d80310902320c0308a5914ca296c3c3406198e20a4c499844b134a05d413f820f059a380c531831f1caa013c6e781631ce6390c0a8404f94c2013c0fe8a62809f013c0308a61101601fc04f840714c6276444e87e9036d01fe0308a630e6e1aa2030ca5914c2013c03086530ca2039c40589bd01a6298c027807f113a29842d580610d8e02bc08040d381a6297a03fc0e714b6042421e8a65072e2984027814300c2194c328880b032a2c2c03f83df03b2261c04983e510ea0d5c1ae81ef076a079a084ca61009e018458580e7137a26c45328995020a00243b1895106c2298c37c80570922107c19288e510fd039e5318a61009e0184585828481a726d43ae80e680ff146c45d80d280c301844798a6280c32984027806114c601fc44e85ab015e04064ec880b0fd227fc3b1838d05fa23fc473865880ff296c532878680c3296c530804f03be1c5457f870d14c627641dd880b03160a5421e8109144a286c4d6807f00c222741c688c9132a1d8c1d289530b0a1114080410994c2298c4ec891e80ff276452f8493119e1d2c294859d041206a44bc856b06e61264461406194b62994084818b087a01fc08b8397028607641ef898701260f4c1f28875027a0d5c211835d084e09244f380830102078443084ed0b220ecc08c82730c0e1e740da84ad05720ab40bf8060852b202c3868715132a27fc41e826d143625541d28209052a237420243bb94c21e5453143b983ee3752120ca5b030a090214ac80b03be08dc3d1844510c1013e532829514c2298c0278a59100a071c40586e0852b013c52d813b030a249c52c404f94b2013c057819914c2298c0278a03132a23cc2c78689080e157a0ccc4a90b1e06640ea85af136d07564ca858f0671013e5308a6303fa202c0578dcf053e32ec101833708d233f44a78cc3190631c414984810066058c4ec8511041e0ebc6cc8a5b19a2)) (q (ReplayFast.packedGroup 6 0x2962011ca5f00ea29844ef824b00d227fc52c838306de015403c897d0fbe008c512871f091e168c17687a30219036e18580a302ae041431d8a6500120564530880b13be001c0ab863b0b56298c4ff8763076203ec36680da82b3297c03a831b036229844ef880b09c617f437289950ec6065c42a84a9064d028e0ab8a67131605dc531403594be1424530874b13be028c0b984e30069036e4ca80a508da239c11387bb01b500d63c180350d25031630984a90fde0b6435380c482af296c2ed8a5882a329941eb83e5098902460d2800707fe1bfc3ef87390432061c198873d03be024419c41438bb6333a094c75706f1031606285d68217265c4fa409b8b5618bc38882470135014e029809c8137163c04d40d98e6e296a06ac8df121102ae12a83810bb62962053c063065e0bf40ef830680f3126c309862500f1026e32b89e280f3126c10a40738bb62962033c45f190631c4240892f0c45009609484d705d9001e52c8a65000e0514340401d94ce280c0ec400b8016055c0058a59004a01e4531801d0e06298440388bb09d627b43f483cf0af21a3c40082c103ca161426686ad00e6265c4c9898d041226041108067076d01ce53088bb100e27b4347801d0fd2079427582c10af220042c284cd0cb601cc52d868d079e07ec381809b14ca298427583e1120e178c0d3409b8442029c2ff8857013501e60058a59004a0074530807914b6298c039ca6102ca201c0a1401d832629945308807117613ac081813b0c5a071c00e81a30a3602f2012c00b0156296c39f80250bfe07ec5314025801629640128a61117626543b188df09d61c0c0f481d1009e01cc53140ab8016296453088bb132a1d8c46f84eb0e0607a40538a59001607440128a61117626543b188df09d61c0c0f4804f00e6298a053c24f032629945308807117616ac2d7807f0a8a14940538a630156177c0df89ed1186256c1ff85c10d1e161442686b90a0101ce4ca8a61100e22ec4f688c312b61a3c2c2828d0d11013e5308807117613ac53181fb13da1fa41e788c30af2256c34781e510b21614266865b0136158c0d885ff0ad100964ca819314ca298440388bb09d604ec0e381a30a3602f400eca6109d6040c42286a909ba05ea005ca6314c2002c53389df101627fc701846f1b9e320c1358337053e10dc195879502fe36140ca865b0cbe197431a86d714b633442658207129e00742968a59015e088c3d38c710b5e12041ee81591bc2082c0b3864f0f220a6402783871bca01cc01280d880e712046e78c831b3219a4602826e809f390c0a840258b0a256c30785268017298c52c8a6514c213ac4f6800b11ae10bc011827d101e009418b868f054615e40f2804f14ca008c057824f026e248403f8201113a1a2c483811901b1013e39b8a5a801729844f68a59015e29942758763132a002c504858f0e6e0e5c02d86890426256c2af82bf052e2332005cd99180a10dc6c2831f14b237845328e0314c211bc6e78c83001609ac19b8a5b19a2132c018813704f631c42408293068606bc4428167049a193c3c8829900e604dc381824f015e01fc3658579132a29844f684eb13fe202c47987e9009e0be40c6863b14361b3411c82fd0d66042c06a404f93fe093c3b180af14ca1004027839b094e0a6a039c9f1061e0c4437f896d037e1d1c72a8e4300e50a5e47380ca850f202c2cd413794ca04ec09b40eb913a1b2c2d780ea84d31bb42af82e90edd091e4ad857284271c0c5328103092e0a1c3098616835f14b4240834283471c2437a852482f7069c53140bb94ce14343d380ba8037299c26b880b13be24ac00d81a282d7299c4ff8a65100a05aa064c763017a248c0644079849e22ec3818a6509d601dc03d849700f202f417787af0a8a0b843b585af029a02041ee81af0ada25a20b7c57913da29943a482a9048e0e7a0abca6114ce204c45d8a6313b223cc27581fb0e06084c185857902ca135450f8a190362259c0b7882b0bb225ec178866702f6055c1cc421394c2299c47981fb02ca0c2200cc0190d21077653084eb0f5a097447f811c839f37943278479070e0a5c0a8c21302a1059645d81ce82a305440ee816482d7040c53283df14ce04ec4058269096505960b5804902c904f653182b7027a06da14ac1b1093e140a146c8bb1132158c27082a306ca241c138428b8df2125c06385030afd088e532824f1386088a143c103108a1f0c365400b84d6002a142c255001509ae13582548507040c53283d705610a0604187a880f301e429f855683d314fc27240c983d21f7406280c8834f29844f688d50581029e0d380a7042d074646f867e839f14640e7416f94c622ec14184428057237c52d880703a205bc15f8405005509be0818bef050209bc49842819b320ee213ec8bb06d610ba138c1e50b7a06da039c791053215640ad81d7116601240a7406d80da01cc1a5426b853e0a3419b40499cd601220adce7302b505ae739816a833b14d40ce426989ba0f2a0b0c62f02c104de0c2813682330fb408c41c5838a299200ac01504f9097e13f820e849b2fbc1fb8293126a3364081874500be1534138411d94c227b408e424994c222ec403851b017a230a0a1c9ed14c222ec27587030af207ec319866b0d3222f424b86cb028617fa120c6f90d96221c46140e781ce2982115c3970991) (q (ReplayFast.packedGroup 6 0x534162800b028a007c52c88d71146298409d85af14c601dc057819314c601ec365857d03be0bf203bc07711e627643f4827107c2178c024407794ca002c0c9814b029a0b140a2801f14b2235c4518a6104fa16bc531855f00e61f543e9842480eb01dc02d407394c2230c073843111c21d6c084841c80cf296c0188cd11976160c10184cb00cd01a653389d90dc61e62009c14b001e004c2cf4067811606aa030c1df0e220872027c49714c602e436880cd05f500d60818035009d016e53088071176298c029c07d010a039a027ca65020621d4056404994c2298c4ca88d5057e1d8c45d889901ce0f3c4ac869f0e921144270858b0f7a222a00dca6114c60afc4b888c28033296c12d818b14c6299400d855f036e006417487e90746257a00dca5b0316298c2af81b712de018a00aca6309ae2082005ca6500921ec45308a5900a62964532800b0f8e299400a839707de012428b801514c2298c02d89ed0af217ac25f82911272097444181e2802b296453080490f6229940298a590016012453287c70daa145c28986dd0f6205140c9898914c213ac531804f13da158c2bc8057056e19ac00a85790092145c289856314c227b4275876314121c64034899f0d2e1fec0e986710d4500560818a650016051400d830514c2298c4f684eb00921ec40c9898914b21f1c36a81310af219ac12987f3037e08940dd81050db2296c00a8061061e0c44348849f0b9e1f7c300840d02d207aa030c6c106ae10741c280d680a702ec0a2800a809f01242898a6314c227b452c84eb0f622994081801b0ec6239c360888911fe0d440658877061e0c440ee811d06ca214c0e686910c96127c16185b1121a04d2024c04914ca002c3e38a5880930124530817f14c50126027800a808f380c02388fb1c06056c0eb814f009222cc3c88de10c9d013e5328103009e043c2d5839714c21bd41cf8a6307c227b402d8579018e1ad425f8315052224e444183530dce06c2027ca6300a61cdc52d899514c213ac532801b0dea040c3b1804f03e622e443d803511aa0e840b6816914b204cc24382c507fe0684064864b122e020408f88e7090a09a407f860c809f1cdc52d8a6113da13ac532801b02061d8c0b7818b14b2096c027886f138605144b6891d01960c14112822f037e239c1c28a71050e10d40fa841d01060c4c181404f913a265403081b713d20e7a00dc01b00ce002a00dca610036013c531401b8036298a027ca65001607fc039800b14c213ac40388bb079e21bc029899503a229943b1873714b623c438480bd0abe0afc027899a80e7298427589ed03f6014c4ca81d10ec61bd4124888306ee15dc38c85850752256c09582ab03e221340c580830b56169c08a40678a3629643d8868514c9018e43c82e91061014e5308053001501862d58a610e06299408183e10d3a08842e88a63092206dc1bb89ed054e1fa2029c2c914b229943e3800a806b29941d18402804b298415f85390dc9008e03180a506d222d41a8831311ce210200ec8e711be11b2003ca59003a299c532802514c2008c0038a630946297c39780530bd212340a58695030e026c1e2401d94b200d40118a65004a11dc4c58a63003a20ec3a680d8806b296453280a5004a262c01186350b1e298c4ed88f301f615e400e8a610946297c397888f00a60c4418783b1112e019c0484025804600941238a62804b008c531873714c6008c532802502760294118821b0d52016c52f803514ce0e5c52c874d14c626542c78a090ec61a241c9895909e613d40db872914c21e0c3bf87df064500d60118a010c6a00943548a5f14c6016c4ca858f14ca04ec052823104361a244ac8a590c2212a44c28a6300c2029401a835080d315e437980a8806b298c53080250d52299409d809310160f8401a4061804a1aa452f8a610e9626bc1fe88b709d20b8c29984d0804b001c011802514c6027c4ca85ab0e22195c504862f0b1e1844042809b00b6118a012ca61094629840128a5f078a008c0038a65014a16bc0a6814b014e0b1a02ac10b098900960038023004a16ac388858f046a18540ea84ab132a0e2c32b8a6714020a7404f8161067e0154533829d067e1c4431a806100d22884106406988fe144c2d1406194ce18d420d88030dba17bc176405591ba0942012c023000e320c638820509022784142847119fa01544a7827f041e29646028061004a380c6cc89a5004637840398a5f1b06113433480ed033a01a2039c02314ce143445a8827003a298a034ca611b9e27ec23789311c8a073a012ca670046280431a8a6113be0094178406794c2277c50086350d3601cc07e84fc80c333f42a9814300cd015610289e10155008e52d80a3004629943a68a588047298401184a314bd008e1b48a6114b6028c532802302a6055c37985ab033e029453184a30af227b452c80df049e1cbc0298311061e17a41ff86ff07a21f7c0308233045201143a983e7047e0b3c17382d705420994070811103cd008e53080230946297a011c0a314ca055c0118a6114b2296c531805513da15e41bb8763132a1bcc2d5819f014a143c0e88807018a147c44181b1045a122c0e1815d0bfa138c1e8814d0abe020c15582c50f8a1ea44264055916a0c4418784c68047055c2d580a314ca029431d810501b6008c06d815713fe2984286871f0b6a) (ReplayFast.packedGroup 6 0x153c12b80090fbe094c1e285ab06d2122c52d81df14c20c4c0e28151132e19bc4fa801d0c4e05240e084470df201140604013815e153c12983c5001216ac0ef8591046a00741888007001e00541ce80af0a9e0f1400485ab06d207342458a5b04ae091453083130326184c30782bf025a00b401186270eba046c0f28a03029212ac16d842903621d9c2278a650a3e0dc44f38409002500261888007001e00541ce87df14c2297c01288cf001100963a58a62801302bc2a782530622001c0078015073a00b40158a5f0916296c0ef83c50626064c1b98009032607342a782530916077c3bf808d14ca0df42d58025095202fa004c5ab0bca0c44007839d14c20c4c3378009137e05ca016c99707b100ae18b8014804b296c0d8876709ea182453082bf09ea21840a48431004a05c200ac48b002a296a003c48b14b6001c00ac73714c5001e057854f04a629941cb837d000e0b142458a5b03be0f1453083130b561eec337802b0076008c53180d1002900ae530848b14b602bc2a781df04a60f142d583170cde29941cb837d0f760afc188830f13fa0914189819314be0024501814909a610c42148a6313ce11cc3838370802b23fc073400994be0afc313886111ce2c4c279836f0359001e162848b14b6298c39b8a65015e153c129848b14b6077c1e28a6106220c4c1878193062e0e5c4fe837d07ca0054003823d08520db452f81490f0216ac3dd866f0055001e057804b037a122c52d854f04ae091412981df078a29841898193028229c4213832d029227643238407000e13d42c085070e561b6c27f800908a60d4447389f50be5001e0038427032608b443084fb039608440e4818100de00b4133402b924a0d4200ac35f06e222ac45687010b41002643582bf10aa215c18081f6800b299403b8057062200241ff87df02060174531873714b60014422897712422962002c05d14c6001439b8a5b0016007c3de807700ae0024189830f002a296453180af026e22740c8401594c2298c179808501ce09f452c40098016001400f8057062601dc5308a6514c6040c05a8a59007a09f4017849f067a002400a800b000a007c0818a6514b200f4531889d0056077c1cd402b80ae29840058005003e040c52c803d14c6064c187831300ba003c05a8077067a265439b87cf0faa296c1d38339049e03ac0a3401581ce1ef437b400980f20402002c05d00ae0c44187807714c229940c98a6302062964057813f0262094c13180d3004208bc18280050dd20f641f9802b11e6276411b84110012041400a8591123a00cc53188f30ec6101c0bc89c70db6031a019c91b14b500ae532807714b200141ec81030326094c1318225045e02bc02e8a63007e299403b8a59000a0f641f98a610326015c1878311015e04fc37487df02060c141298263044a08bc098876300ba0c4c53188ab112a22b403a86a506920d1404880290ac6138447785d9079e296c015887100661de453880f301de03d41ca403f923a198c3bc873714b500a6530876314c60edc4e38018800b265452c8a6500ae1234028840d0826390c0058cbb053e080c0988c7107ee11a45308193061e0c44057813f004236641298c0500ba39542378dcf02ea298c18f80050a1e1dfc6c287370052019c089825f110a0bdc023400594ca015c24681bd14b2064c1878311015e04fc5308a63007e296403b8a6500ae1234431849f00a202bc02581bd081a104c721800b026231c40c9830f062204fc0698253180a01741898a5b19a200a40338113036a0014048829f001632ec101817514ca04c463883f708d22984010825f09ba36643b182531caa064c531805b036e157c090857512fe25d409381e10f2e175a023c745008d016e0058cbb17de0fdc25a803114c211bc6e78a63063e01f402d80f1008e02c4225805e80bb015c074807700160c5c00f405794b201dc5308a650326298c08180570a5e094c13187630d560c1402e813914b602a405381f5106e029202ec07700ae2994081830503fe29840578917032614bc09882530afa02441318225045e1d8c531806507c20cec57887df0c02170c26e83f30136028c02e808f054e12440358107105a2702032c07714c202bc48b8057032614bc098809114c6019440589d90d1e1ae2032c07700ae2994081830514c202bc48b81930a5e094c2be8263044a08bc35580ab1152070c28185d9093e218c3cf83ff0f8a109c1e583d90c1a0194079840901060dfc2e540ab80ee015c5328103060a07fc53080af032614bc098825301221aac3b1826314c60d3448e83850f1e109c1e0841d09ba10d430683b714b613cc4e387b905e502a61c2843b04f1029e11280af06f502960c98427086a1072051c43112161074505813480bb298448b88010e3a04d411f8a0b0476017204dca6110162764400826c81232274531405794c202bc48b80770016064c531801f11ae22ac456807501360c5c048889d0116034c02b849712420e442d680bd0a86296c0ef84e11412163c2b185ff11da1d844c985970e49026e005801f11ae01d40578a6114c61ef43ea87d305e60e9c21281df00fd0246005801f00ee299418b8a630f0e0362045c0d30d9502065318a650016007c081822b0f0e1cdc52d40798fbe1a2c26e811880ef2994005814b029a0514162801f14b2235c03a8a650296)))) (q (q (ReplayFast.packedGroup 6 0x822002c00b003d000e52c80030016298c002819314c20024189800f002a007c06780210046157c00d89950026157c3b18a0911de27142c3856305e602dc2f94013802623cc13640138006002c00a801f04a6299452d80a900120c3c18886ff02060c4c0078193019e0084011830514c6157c131822f0ec602bc19e800514c2090c00987df09ba1234031801903de25fc1bf88ff002d004e001800b002a007c1298a650152002418783110dfe040c189800f0026064c067802100460c1400d82630ec602bc19e800514c62984121802909ba23dc49e877904ba1e3c48e82bd11be15d4044874f0db61752011c0211caa000c0058015003e094c0c980090ec6366465d829f0406004c63883f708d202bc007831314c205d4531809510de17840298a5b19a223fc25a88e704ee0a1c202825f180a044c721805a8043000c0058015003e07fc532401b801e000c531855f14ca002418783110dfe064c0058015003e094c13180cf0ec6366465d829f0406004c63883f708d202bc19e8a6108de001412181751caa006c0de8863093e0084038856f11ee0d8c0d4894c804306c400b88ef0cca0dac45d88ff14b633446c28371070a00c425a827704be22140108dcf14c60c7c08185c30dd20ad42098e431b5a011a010c12106ea0a0c3bc878e8037000c5328009061e0c4437f81930016005400f825304c61d8c531848d132a252441f8a5b105e06e42154017837a0a54431401580062994004830f06221bfc0578013067a003c189800514c629840c9827d002e085c03f80530042008c057819314c20024532830f06221bfc0078013002e085c03f827d067a0c4c5318015162e006c4ca812080470e5c34a40218486162c2c2825d057e0f3c27081b10e6617744f2401b905e1f7c2188240802f2994004830f06221bfc531824f14b60c5c39b401594c6005426e87df030e2644138401594c6157c532899d051e1a2c3f540138012000c0058131006a007a007c00314ca002418783110dfe00145318a610486064c00580af067a003c00f827d0026000c005800f003e002453180351139004e0e38391124e022c0ef8a5b0bfe138427a80bd01f20ca2007c00914c6064c098889d019d0026001800514c62984121819314ca002c0578917001e235c1a6801f11ce0514098852f04a615f4004828b0db2013a004c00f015e0d344738a61122e298c009800914b6005440588f3076e006a00ac00914b602bc0018a65001e235c081834d0016007c0a2819304a6098c1c280a5060a029a004c0130006002c532800f11ae007c09880af0326094c2be81450a5e1d8c1a688e714c2245c0028a63048604e450488ef0ff615fc0d88083037a01ac24881f9071e02cc15f83ff050e0022009c00314ca002c00788d7003e05140c9825304c608943b18103015e0d34473834f06ce2474530891714c60f843ef86010756170c26e86630136109c05280a3083a296c50588cd0279003e001800514c62984121819314ca02bc00987c7038e005c00780210afa2b6c0ef824f14b6163c00a86130c16174c01182b2802b003c00b8a650026071c531802115b6142c530880700ea02bc48b81930029008e2ec856f0eb10086007801714ca004c0e38a61100e01d405789170326298c2e887eb002b157c00a400f802e000c5328013020602bc007877306ba01d45308917000a298c12181930b5e16a403f85ff00720cf4493896704ae070c2708a5b017a15042dd83210abe127c221802f01ba1e7c2138408802f000c53080af122e00145318243002e16a42ff85c10b7e259c01b4017802629943e381c714c601d40578193002e01ec365857d03be0bf200bca65001e004c0e383e10bc62984403804914c6201c03a89050519005603989d91185004e0078a61100e01d453280af122e298c0098015113a16ac2af801712f62604010890709ba2414294864511861e8c1134021801e004c00a8a6314c2201c03a889d0abe005c53283e10bc6012200bc5ab14c622745328a61015e245c0c9824112ee2764039401580060202009ca6100422992007c00300ea29940818a61015e245c0028a630486064c005801f11be0514098852f04a62834131874f051604bc1828a250012137400786fb070a09843008a0b11be201c1db85f2801f029c21380a5083a296c50581b301a90026532814502060c140c9825304c60f041e4842707e6029a001ca6514c2298c00181fc800f297c2038474800702bc003836906b20dfc1c288e713721cbc5318193045a004c0018009000e01640578829001e298c4dc801503b6298200ac3df0326001c057836906b2298c39b839705a60dfc4dc84190982298412280d5113a0c1a004c193000e02bc53180590e6e0e5c16989b91052003c3e18a6100aa0352001ca5b0bb606243a684c700020e8453087e5002a296c0c484c70742064c53088e113721f94000874d0bb608f41eb83e103de008c0c9801700120a941398083036a0bac001827111761a3a011c76303a2208420c8a0b0c1a0a0438b4015802a005c00482dd04e601040da81f913aa009c45d83fa802b23843f288e70ec60744410841914161c5c32c8585113a17ca009c5af0b560f12007c66f013e16bc1e24007861e0c4400386ff14c9002652d843d022d001e0038311001e00541ce81930026133c18c822d015e) (ReplayFast.packedGroup 5 0xc0344033800600f2018c003007100be001817e805b000c01b402b800600d2014c0030c3d009e0018032804b000c0174023800619b2010c0031125007e001833514cd006e001802c802f000c00b401980060c7200ac003004d004e0018022801f000c3cd400b800612ca004c02100050016531876300061e540078005001e002c0018a65001205144ca85af0ef60b7c3b184ab084a09d2002c00501ee00a2002c00b14c6000c5328009028a265400285af0ef60b7c009800b14c6000c4ca87950ef60b7c01287630246254c4ad835a802706c443e87d505ea057a007ca590016299453180030012051400289950b5e1dec3cd88e711be1f6420b842506d6230a005ca590006298c5328009028a16bc09d86cb132a1eec3ca819503be02bc2be400994c6000c3ca819502fe002452c8681124e02bc0cc8a5a8013298c001877b0f36002400588e711be296420b836b1185002e00482bf00061d8c01d400994ca298c00180250aea256c42385c3012600c2003c08500f6021c47385f28003298c52c8a61061e000402480470f360024530830f14b2001c532817f0f8d0026532800b002600643ca87c7032a00ac0b5801f0b1e0e0c2d6849111fe1a3c0f286d103da08d2003c30f007a001c5308047000200ac336400794ca0c3c01e8a610086012402385ad009612ac003808d002a1e0c1448033003621040f286d10e12002415d800e802b001c3c18a5e801321040f2817d00121c3c0c18af50c0e263c3e4819a80130c0433985950c0a06dc4cc87c909860024432400f801e0872003c04b14c229642d68a65061e001c255804b14c229642d68a65061e00f40248047009e00540278369095601345308a590b5a0c3c01e8049008e1b1415d888f008a04a40198593132e261c09286bf0acd0056072822d043a159c0ca80150eca223c09480330a560492003c00702fe19d2003ca5f130612542858006809f0da4255804314c216b4532830f007a01240238289009e0aec38880450ce6189c06186bf1071013e0258a61061e00f40248047045a08740ca866c8097077c25581d4809302bc52c40478626283a022c8e7113e0d42020c6ff0d79001e0038a66807f202c53340138026299a01eca0314cd00ee1438a668073076c533403780da299a01ac25914cd00ce2038a66806309b4533402f8642299a016c30d14cd00ae1aa8a6680530bfc53340278ca6299a012c8f314cd008e47e8a6680431944533401b8142007200cc17f14c5005e1b08a66802b00540018a671406296c52c851b0bb5005645788a70006058c531401394c227643f4400f8326299c0ca818502c6280c52d400982aa)) (q (ReplayFast.packedGroup 3 0xc452d4009800a296c00a87c70002002445a400d94c207f4531400b8022003452d801714c2002c002814d037a026452d822d0436007c0198661004e000c430886b036e006c2c4800f01260f8452f88cf09320dcc3a58a62801f00140a68011037a0264001822d14b600cc04e801d10b61d740f881b1043e0094068846c8017296c27a8011037a0034530801714c6000c52d8033001e00d4009800a803f296c016802b0c9a007a00bc005032a00640204015800a025c071400380062982004c0090052298a004c015001222a453180370042005c2358a60806f148400a800911521cd2002c00514c1000e001803e806b) (q (ReplayFast.packedGroup 1 0x2994530800314b600cc5318023000a0034007800914b60264116800b137200040c7806114c200cc001846d000e009c00c84a50b5e0bf2007ca6314c2) (ReplayFast.packedGroup 0 0x8a63005e2982000c001000a176c52c400194b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x480008080000000a0006000000004000010085004000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x480008080000000a0006000000004000010085004000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x480008080000000a0006000000004000010085004000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 74, 84, 86, 91, 100, 122, 157, 158, 173, 175, 207, 215, 231, 234] 0x480008080000000a0006000000004000010085004000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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

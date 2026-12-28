import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1aa2744c895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11f88e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x610a212422843084)) (.fork (leaf 0x1722a452889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfc5f13e0)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x144858))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe0dba372)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x17e2ec4f89b)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x111e1c436)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1762744d88b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd4da2246)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc5382f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x132834)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x15629c51883) (leaf 0x148860))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xeddd4254)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xb5563234)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x11fe38270)) (leaf 0x1d239c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 17 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1722644b889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xcd593242)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x13a2540e815)) (.fork (leaf 0x1762bc558a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x1025fd260)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14227c4e899) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe6dc6250)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0x1ee39c6b8c7)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x15623445883) (leaf 0x117e2826c)) (leaf 0x2023846e8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17a2744d88d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdbdb035e)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xee1cc33863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x10d613266)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023fc778df)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf55e3258)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x11d80a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x16224446889) (leaf 0x13b846)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 29 5 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 26 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x120890)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x18620c21803)) (.fork (leaf 0x15e2b45588b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xff5f725e)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe3dc037e)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1de3ac578ab)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x13224444809) (leaf 0x114e22442)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x2023c4748d1)) (.fork (leaf 0x17627c4d81b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xd85a9248)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xea1942a845)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10a60d418)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f63cc758db)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xf15db256)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xb956b236)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x13a844)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 22 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd159b244)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1422741081d)) (.fork (leaf 0x17a2b45582d) (leaf 0x151872))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x131832)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1c22844f891) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe9dcc252)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb155b2b4)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x11be3026e)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xdedb624c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x10fe18268)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x5702e)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xf95eb25a)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11e88c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x13c8c8)) (leaf 0x1f23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 30 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63bc758ab)) (.fork (leaf 0x13e2644b893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc758730c)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22e454889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12f8ae)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x148689510))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe2dbe37a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x17e2dc578a7)) (leaf 0x360300588ae1582a048030)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x113e2043e)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b627c4d893) (leaf 0x141852))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd65a5348)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2bc5582f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10960b414)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0x12b826)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x11b806)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x121e3c272)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 32 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b22644a889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xcf597242)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1035ff260)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4e821) (leaf 0x14685c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe7dc838e)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x1378be)) (leaf 0x1ca31452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdcdb2362)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc56891) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x10e615266)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x85)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xf75e725a)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x12964b276)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 5 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xcb58f240)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x19222424809)) (.fork (leaf 0x1d62b4558a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1005f93f0)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1288a0)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63cc5d8b3)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x19226444809) (leaf 0x1368bc)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1422744d895) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12581a)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xba16c2a853)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x1338b6)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12c8a8)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xbc5712e0)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x14224447889) (leaf 0x125643484)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 22 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(prev h 33 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd2d9e33a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x10c16f) (leaf 0x105e04406)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x2023e4748d9)) (.fork (leaf 0x1c22844e891) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe619431823) (leaf 0x12a824)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xb355f2bc)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x11de34270)) (leaf 0x1de3a4738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdfdb836e)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822c4568a9) (leaf 0x2bb))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110e1a432)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x6a054)) (.fork (leaf 0x1622a453889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xfb5ef25c)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xc3d802fe)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x12d653278)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(prev h 24 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 3 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc6d8623e)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x640a813024043084)) (.fork (leaf 0x1722c454889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xfcdf23e2)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe25bd24e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da394568a5)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x11361f26a)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd5da4246)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622bc4782f) (leaf 0x153876))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x108e0a264)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1662ac51883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xee5d53a8)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xb6565234)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x1398c2)) (leaf 0x1de39c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 17 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422644a889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xce595242)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x102dfe260)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822844f89d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xe75c738c)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63ac6d8cb)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x118e2a26c)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17a2844e895) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdc5b1360)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc568a9) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x10de14266)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12d82a)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x16228448889) (leaf 0x128649276)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 3 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xca58d240)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1322240c809)) (.fork (leaf 0x15e2b45582b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xffdf825e)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3945a875)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe45c1380)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1722dc5a8b3)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x19224444809) (leaf 0x115623444)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd95ab248)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15587a))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10ae0e41a)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xf25dd256)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xba56d236)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x10d18f) (leaf 0x124e42274)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 22 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(bitC h 6 1 0 (by decide)),(inc h 33 3 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e2744d88b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd1d9c336)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xda19416825)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x105603262)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1c22844e899) (leaf 0x14785e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xeadce252)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb255d2b8)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x138840)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xdf5b736c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e22c457891) (leaf 0x2b7))) (.fork (.fork (leaf 0x106a0b) (leaf 0x110619430)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x5b036)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x12e8ac)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc357f23c)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x12c651278)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 24 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(prev h 27 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de3ac658ab)) (.fork (leaf 0x16e27c4c897) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc8589310)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x12620c09803)) (.fork (leaf 0x15e2b4558a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xfedf625e)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe35bf37c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c5b8a7)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x114621440)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x124898)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1de2fc578a7) (leaf 0x154878))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x109e0c416)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xf05d9256)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x122e3e272)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 22 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b22844c889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x122894)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x103e00260)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c22844f899) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1298a2)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11ae2e26e)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x143856))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xdd5b3364)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc56831) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x134838)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x87)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xf85e925a)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xc157b2f4)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x12a64d276)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x121812)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xde13c1780f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1308b0)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe65c5250)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da394668c5)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x11762726c)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f63d479873)) (.fork (leaf 0x17a2744d895) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdb5af24a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x20238440861)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x185703604))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x10ce12266)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ca2d452825) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xf45e1258)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0xbd5732e4)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x126645274)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1da3946686d)) (.fork (leaf 0x1762744d893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb615429813) (leaf 0x123896)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x620bc1682b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x152874))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106e06262)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023e46c8b9)) (.fork (leaf 0x15629451883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xecdd2254)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xb4561234)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x11ee36270)) (leaf 0x1ee3a4738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x146685286))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe05b9370)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622b454831) (leaf 0x2bf))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x11161b434)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x79072)) (.fork (leaf 0x1d22a453889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xfbdf025c)) (leaf 0x1ba35469855))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xc4d82302)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x13d84a)) (leaf 0x1de3b47586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 31 5 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc658523e)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a452889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xfcdf225c)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be2844f88f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12781e)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x17a2d4568a5)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x2022043e879) (leaf 0x1358ba)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b62744d88b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd55a3246)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2c45788f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x1328b4)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16629c51883) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xee5d5254)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xb5d64234)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x139842)) (leaf 0x1d239c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22644b889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xcdd94242)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62bc558a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1025fd3f8)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4e891) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe75c7250)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3ac668cb)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x19623445883) (leaf 0x11862926c)) (leaf 0x202384688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdc5b124a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x10d613424)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xf5de4258)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x13b8c6)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 23 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 29 6 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 12 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 26 5 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f63ac658ab)) (.fork (leaf 0x16e27c4b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xc9d8c240)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x12222408809)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14e86c))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xff5f73ec)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e27c4781f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe45c124e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac5d8ab)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x15224444809) (leaf 0x11562326a)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023c4748b1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd8daa248)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xde19c27847)) (.fork (leaf 0x15e29c4782f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ae0e264)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf1ddc256)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xb9d6c236)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13a8c4)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 22 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e2744d893) (leaf 0x140850))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd1d9c244)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x14227c1081f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x1318b2)) (leaf 0x1ee35c63897)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822844e899) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xea5cd252)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb1d5c2b6)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x11c63126e)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xdf5b724c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc54831) (leaf 0x2b5))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x110619268)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x5a034)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12e82c)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x12be50278)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 30 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 3 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63bc7586b)) (.fork (leaf 0x16e2644b893) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc7d8830e)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x11620c05803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xfe5f525e)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e27c4d81f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe35bf24e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1de39c578a7)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x11462126a)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17627c4d88b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x124818)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2ac4782f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x109e0c264)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x16a2a4528a3) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x12b8a6)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb7d68236)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x12263d272)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 22 3 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1722844c889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x122814)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x1035ff3fc)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1822844f899) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x129822)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1be36c6b8d3)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x11a62d26e)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ba2f45089d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xdd5b324a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x10e615428)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xf7de825a)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xc0d7a2f2)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x129e4c276)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 23 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 30 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xcbd9031e)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762b45588b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x130830)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe5dc4250)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ba354668c5)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x116e2626c)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f63d4798d3)) (.fork (leaf 0x13a26c4a88d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12589a)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x10c611266)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xf3de0258)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xbcd722e2)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x16224447889) (leaf 0x125e44274)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da394668ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x123816)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x106605262)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x2023e4748b9)) (.fork (leaf 0x14e29451883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12a8a4)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0x11a804)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x11e635270)) (leaf 0x1de3a473867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4d897) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe05b924c)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2bd))) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x11161b268)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x6b056)) (.fork (leaf 0x1722a453889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xfb5ef3dc)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc4581300)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x12de54278)) (leaf 0x1de3b4758cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 24 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 4 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 7 (by decide))⟩,(up h 117 [118, 119, 101] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16a2744a815) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xc758723e)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22c454889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12f82e)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe2dbe24e)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3945a8a5)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x113e2026a)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de3ac738af)) (.fork (leaf 0x17627c4d893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x10960b264)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xeedd63aa)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0xb6d66234)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x12163b272)) (leaf 0x1de39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 17 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 3 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1722644a889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xced96242)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x150870))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x102dfe3fa)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe7dc8250)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1b235c6a8d3)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x13783e)) (leaf 0x1ea3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x17a2844e88d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdcdb224a)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4578ad) (leaf 0x15787e))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x10de14426)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14b866))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12d8aa)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xbfd782ee)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x128e4a276)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 23 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 6 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13466127c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xcad8e240)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x15222414809)) (.fork (leaf 0x1762b4558a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xffdf83ee)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3545a875)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x128820)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x15226444809) (leaf 0x13683c)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd9dac248)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xbe16c2784b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x133836)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x12c828)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0xbbd702de)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x125643274)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 22 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17627c4e89b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd259d338)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x108a0f) (leaf 0x105e04262)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822844e891) (leaf 0x1478de))) (.fork (.fork (leaf 0xe619431843) (leaf 0xeb5cf252)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb2d5e2ba)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x1388c0)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xdfdb824c)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622bc48831) (leaf 0x2b9))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x110e1a268)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x6704e)) (.fork (leaf 0x15229c52889) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xfadee25c)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xc357f2fc)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x12ce52278)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 24 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x120810)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc568ab) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xfedf63ea)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe3dc024e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1622bc568ab)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x114e2226a)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd7da8248)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x20230440841)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10a60d264)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16a2b4528a3) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf0dda256)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xb8d6a236)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x13e23c4580f) (leaf 0x12363f272)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 22 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 71 [69, 79, 7] (by decide)),(inc h 32 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd0d9a244)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x103e003fe)) (leaf 0x1ee37c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1822844f891) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe95cb252)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x11b62f26e)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x144681286))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x12681c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1da3345688d)) (.fork (leaf 0x1822c4578a9) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1348b8)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x5602c)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xf8dea25a)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x11e80c)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x13c848)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 7 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(inc h 30 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1422644b889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x121892)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xba1540e815)) (.fork (leaf 0x1d62b45588b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x101dfc260)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23dc738b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe65c5388)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ea3946a8c5)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x13623445883) (leaf 0x11762744c)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ba2744d895) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdbdb024a)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xea1cc32863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15687c))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x10ce12422)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xf4de2258)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xbdd742e6)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x14224446889) (leaf 0x126e46274)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62744d893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd45a1246)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1528f4))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x107607262)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16629451883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xed5d3254)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb4d62234)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x11f637270)) (leaf 0x1d239c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17e2844f897) (leaf 0x146685508))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe0dba24c)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822c456891) (leaf 0x63e))) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x111e1c268)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2102202402803004)) (.fork (leaf 0x1622a452889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xfbdf03de)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x11f80e)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x13d8ca)) (leaf 0x1f63b47586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 24 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 6 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(finish h)⟩⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23da27dc8ef0c52147427b434d869a23f227cc6690d8513de47783c1106614d20fac1f503de0bfa279c0b5064a04420f6c73503da1cea26fc8ab0bb913161a0859f099e131a0a4c147027a05140a482ff1166177400084ef0609130e2bc857f091913061a084cf0a32131a25fc341029213bc26344bd91f61a0439a44bb8e7a268439d44b191f61d1c44e8736895f0aec256c36f069112363a2848c8957091412382fe8927121c389848d8e920ce2245c897110e0d42244c6e10dca0c12243c8f90e1e092c3894465888608f611e823905fd110e0fd83d88487090c12082fe844f089c1168334885f35bc6bf43af875e2f3a216c3af179910ae1d78bca88530ebc5e44427875e2f1a1c3c38715c510961c38ae088470e1c56f4421870e2b7220fc38715b50e461c88ad4883b0e44569441b87222b42204c391159d101e1c88acc87270e4c55b43f187262ad21f7c39315650fb61c98ab087d70e4c55743e980162a9a1f3c39d14a90f961ce8a5287c70e7452843e1873a293a1efc38f14650e561ca8a2287bb0e545104397872e28521cfc39714250e2e502839f071627da1edc39f13e5029647380a4809f239c02743d9851609ea1ebc4af096224221eac6710fb21ec21e9c6710fb21a621e8cbe117c60f2634188fa875f2f0c0008bc4875717ac2f685ef0be20ce436a86d9121102e647584f501710ea601d88f6874f23bc29d896b0a710e965158a2d0747101c4794399883623ea1c9caab06822ab21c8cac9159613d21c6cab9126e2aea1c4cae515ce03921c3cad706e22b621c1ca99152e24c4537409381262a0a005c00b15262a0c1c2800b07360e745498383148a2954533800b073a0e3c5498383152a29ec53e8a6f14c6294c1d18a42870b29644978a5a87072a0c51d89231479002e1d28387073a295c1cd8a49073228e41ca8a2907260e141c4838d07220e0c0058d7d1af626e2005c00b138d0e0e1c189d487230e444ef438d871a27b21c4c38913f90e161c28a0c87270e4c50d4387873a0e6c1c78395072e29ac5368a5b14aa29145238a3d146a288c50a83a707160e1c4fa89f713e2279406d89e2874f28142438a00874b0e741cd838f14fe2a0453783a114ce295452383a3946628ac4908a2c874329bc52c892914b50e7e1cf89e10676278a1cfc38713c90e76525836114990e6e1c78399146d0e3e1cd839d071e0e2c1c38a07141228044fa89f713e2279406c89e2873b0e5c50b439b872a28921ccc399072e0e4c50c4399872a289a1cbca0f000628421caca1d067e287a1c9c385071e282a1c2c389070a27ea1c4c38d071227aa1c6c391071a27721c8c391072635ec6bc89b68727002c4e243918706274a1c7c385071627e21c2c389070a27a21c4c38d0712276a1c6c38d071e35e46bb89b4871f002c4e1438d870627421c5c385070e279a1c2c389070a27621c4c389071635dc6ba89b28717002c4e043898706273a1c3c38513ae0e1c1c48d731ae226ba1c4c00b13790e1e1c189ca870b0e141c38d751ae626c21c3c00b137d0e164e6838391d62722005c8e713750026004896900150dfe004896700150df6004896500150dee004896300150dde004895d0015001e004894f001500160028919000d0dc60028917000d0d860028915000d000e0028913000d0006000891100050d06000890f00050cfe000890d00050cee000890b00050ce647688e912090cd647588e712050c1647488ed12010bfe47388eb11fd0bee471800a85f3238400542f791be002a179c8bd00150b4645d800a859b22e400542c990aa002a153c85300150a7e428800a8537213c0054295909a002a13ac7a3001509ce34b800684c31a5400342518d26001a126c691000d092e3478006846b1a3400342338d16001a0f6c689000d07ae343800683d31a1400341e78cc2000a0f2c65f0005077e32e8002839f196c00141c98cb2000a0e3c6550015071628480068387141c00341c18a0a001a0dfc503000d06f62808006837713fc00341b989fa001a0dbc4fb000d06b627c8006833b13dc003419b8982000a0b6c4bd000505ae25d800282d310bc0034167885a001a0b2c42b000d058e214800682c3109c003415d884a001a0acc421000d055e20f800682ab1074003414f87d2001a0a6c3e7000d052e1f28006827f0f8c003413787c2001a09ac3df000d04ce1ee8006825f0f6c003412b87b2001a08ec3d7000d043e1d58002821b0ea40014105874e000a080c3a3000503ce1d0800281b70e7c00140d9873a000a069c00707360012062c00707320012061c007072e0012060c007072a001205fc0070726001205ec0070722001205bc003071e0002051c0030716000204dc0030712000204cc003070e000204bc003070a0002045c0090706002a044c1eb0009021e0f48004810b079c002407583ca0012032c1c90001018e0e3800080c30714000405f8386002202ec1bf0011016e060800480b302fc0024057817a0012029c09b0001013604c80008097025c000404780be0012021c047000101060218004807f0104002402d807e0012011c023000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x40e08188ee898f0d0426345398a7223ba299c53311dd14ee29d88ee8a6b14d4477487586fe236a112c22511ed087610e88f68e771cec47d47358e6a23ea438c87111f921ce43a88fc90df0024472486d90da23f22e3c5c711e512ee43b88fc87e721cc47e43ef90de23f21a5c34b11f90f8e25d88fa878b0cfc1f9439780120e021c2c83b0ea61eb2017c02f078a23ba035c3ef00d62a8454b84a9153101ae47583e315060e141f18a8311d601ac1cb8a7514ba0f841cc83a507ba0e7c45d83db13de246c4f8438594de29cc1c2839680d729640358a5a920b320434b8c8281ff03fc47742098402082417f490380f601dc17f49018c4a10142394297852e1dcc13e456d963615b458e42b5856a0bfa47fc009070123d642388f19042268c40d48bb9176280a1f1c3e31515226644c8d4291db22646a048eb87c62a321d2c3a5145d0e661cc8a3e8e1f23e433a87890e1d23a647985ef0b951c5e47c82970cea1c5a424cd1d1092347a117cc33045e30d22f9cb6d0be62dba473c8f30bda13542e7474b99021d2c64148e39752193c5d348e196f62db45b7894a91bf09e4493828286570cac47b487d910221f448448dd84fe255413c48d98e8e1d0c48444ad8dc61b9c25688fc919f0a1c14e8282917b106426f447b8652033418044598d460ee436143e98a32147c18243e5832606121efc147028a0bfa152c2a3054a0eb620c8494874304d40a686c0873b09943a588f88443088447b439b8a5a14bc182439386760eb21c8c5290a460c121c7c8f30b9e261c2e5438d91e622141c3c4d30b8d08de27485ed0bc1024e61982371869002e1c688bd070e0e441ca8ac707260f941ef800b071e0e6c1ce8aa7152e2aa452c83a10126296c54c84591459024e5198a470126296c54c847b1479024e52a8a4314a629a453d8093151d0f7e1ef8a6307d20e0c53b43e587d20e0c1f28a7b1522002c55448bd87122bc21c6cb05160622f4579838d15e922f61ca8ac3083a10941f8c38915dd0e561f888bd07c62a441ca83e514f922f655283e315162a0c5518a9912662a5a1f1c39514f229dc1d083978716297a1cac38b07be29921c5c3e3117a233c1ca839711760e2a467c3a5146122f61cc8a40917723dc500803d13fd22e65da8007176d22965f7800517e1228e47b8bfd040e2ffa44eccb50b5632da44dcd15107a344a44ccd3f0ea634f244bcd5f06fe35821f3cd67001235a21f2c3df14d20f9c1cc839b14890f7e1f28897074a0f7a44bc39914852256479888510b3136c2e34855815a047c08c4031824600c408a439994760e6451e48538d421dec1db86c280b3044402c811490a323f4442859310e9213e36286cb077e07a419c477f8f0a1dfc484484d8ea621641a94835800207dc0e981ca8fd30ffc2e8468d8b9a23ca149c29305161a3423947e799ee0bbc67c47e5905e207a3f1c435076a0eb23f0c433086a0c123ddc82d103d1e9667b82e919f11e8e47981b7033a17223d0c14f06711e7e3d8899f0f651c3638688f88b8b17144794769903a2644411434f869e23f23abc8fd114e21b229bc53711dd1d4e44a88f28e73126437e873389460ce2398c07d054609f2396c2c7058a0bfa394c3070622241a392c8f70b56089236ec6d30dba0ce237ec49902ae125225cc70f11f112de1af82b106a912d625b84b9121112ce3ed87d70faa1f6419c84b3096a242236accf70fba33e21fbc8f906720fdc24687148d7f20b434e881c8d7706bc06481868b070fec237457f8b0615fc484408591ee16dc1948561043a0444042805906691ace34d83048d5b10e43b746978eb61d5419c46959272045a349c7df0fc62422348c52b10d91a3e39c88fa8d1b100447c468b8d3a1b0a10fc21f11ed1a265908b368d0f23ec45386f50d021a1639f897b0e711a0e38b88f88b170aac2c5466183be079c361465f8d020c12178c2f1120d197608d893b022915d62ba88ee8cb71344263465989da1f22306c6cf0c19195645387ca8ca7349c1bd8d288ca3251c0c24541834e1502316c6810f91183625387a48c0f0ce433787168c0b23ec3cc84ba8c0721c44cc88768c0309f44ac82788bff315c63445fb99820ddc66145af9a9216ba2edc95b06a1170e158834a8b6f23dc194821e8b631bc437c82788abb15746a945af8aba354212dc25b11f116b63eb87d5121116ae3cf88fa8b3b1a7c361458b86be0d4a2c0c5810935162612682610d81161e0f481eb0d8116064b8849c8aef23bc31485768af322a427487c88aef14740ddc8ef0a6e06ec29a45718ae223ba2b3c1630acd15d60e081bd0a65159e2b383388ab7156c477457388660fca2b8c1c3037e14ca2b7c4d7067115ae47b8329044115a63c7877b04f5159e28382510d8115662cb84c6866f22cc2ac40bb866e02ea12dc25b12a20972283c1630a0d1586194811485cf33dc1738cf88abf1d5c484455d9a9a0df46a7455b833a06b4299455989e21772295c6f70a551546231846b0935153624a897f092d151e2d585a90609150e28e88208a8304f40c145098ef61422295c6f5060914960b281bd06711456237897f08d9144e0b383388a1b23bc29a898f0a6514263c3878f11f208ec13d450784960ce2282c8fb0e7a26b439b450382ce140613983388927124c47c44ff91ee088c4a9821e8447088c47b44fd8546) (ReplayFast.packedGroup 6 0x124c24684030c0d27c61de84a308e927be24683390cde1c524f6c82d107d27ae250840f093527a6186847a93cf23e433a8893097127961e0883b0d85278e20a83c4863f0c7c18049df8f0e0f044ef49e1894614924efc4050c6211ba4eec191034a061a4edc4f1083222cc2ee450f8c52143a4ecc14d027e11c24ebc5c702c21a324eac4a107fe11ca41fc9b11385054e18988ef09b620fc3d9415182a2054c088470f91f2224c38742938522128414949d380da01c417f49d1829614ca4e7c4e90bc925c609e8970939b20a4411450f8a1e18724e5c3b7072520de48485ad106e1ec228dc51b0a2e0c124e4c3b90725271e0588876938b1004250847293871ed43d986711383136419c49bf8f6609343d649bd89b217224ddc66b0cc526e628e861c936f23e420185cb02d21c4a4dac40d0bde26ce2f3898d0bc525c6039897093631f6434ac7db06710ad634a811485670acc15a49af83a22392065c02700e2032c012458b8b1623f20a1c14302820bfa4d4c1d511c9267e057887693330b0c16082fe931f047c091833493070ae44c0c35f06a925c60d3819301920632106c4470789082e105820d05fd24562c988f292273364676491199b233a2211cccf195a108a487cc87193124361f68c769217317463b48eb98ba31c2471cc39189d0f461e88c2291b7303c61148b9981e30a2451c8b9114522ee5b98b86914b2dcc5c6489b8ab22d7244ccb4716b9225e5a38b62883f107c59b438987122c4a42bcaf9162521061c48b0c8fc72be45864785884e2454644442787da244c63943ed87da244462f43ed87b6243c62843db87b6238c61d43db87a2229461243d187a20f6c1f6842717b10f461e88c1087b718341ed890d173d1836306890b171118362b988eb16e915ce2ac88bb16bd15662ac889b1691156620f88971671107e203841f1645101e1c48407161d0e261f5838915f50dde3c183770c191096290834109da134c2ac437f8dee0fe419f85a1082a15ca1bac63306fe1e14420889111b5029e1ba80a687170e2c212439f87162a1c1cf8857153d0fae1c583eb0fc62a22329c6531131245e48b88989237194c48d4969922e246a4b3ccf51a0925966798d0492c733d4681495d99e6340a4adccd519c9256666a8ce292ab3294215495398fe32524a8cc7d1929253e63f8c92929b31f4649494398ae31aa49dcc2f188924e66188c44926f30c462349358842306a1d7cb93075d24ce5ca83ae92632dac5bf492f96d22dfa494cb6b1701249e59f8b528017002c597492380162cb2212ca8707d50e2e212838b14c1109652e8a7487cf355c1f3441d9aaa0f9a1f8cd571ab50e966aa8d5a80d701ac58b400b80d6002c58c4395874a2bf2035c92307e2109420e806b072a2b12491c3a5160124861d28afe87cf35641f3455d9a96157244ccd3b1131246e69c889891db34dc47649199a6a23b2329cd110ca5245e68786528ebb34343ae489d9a161d72216cd09085910ae659842a885332c421445fb995e17ec44e8cba8bf717ec663491598de244e62d8911989a243e61b88e3984222961e88c0c88432f7c210441b97ba106a204cbdb0811228e5eb83ec87a3109c45188a517aa0f445f248a5914a2fca451c8a318010ebe5d283ae87c32e8c1f043dd97420f7245ccb9d07b5109e486842711722e6c4718baa917322e45dc490d970a242e5b888eb96b622ee5a2889b966a225e58f841f9616101e1c48af687d72a741cf438990ae0e2420f8407157a2a6c1f5438987122ba242bca850fc72974538439993e20e62217c9ef07310f9e21783e7112e35921f3c3e71ad910be21787e3112e358a3f1c3e71ad5194e3298d251136346a329c6531a5d1d763ae8d23113634623aec6531a5910b62168d211136345a216c6531a5510ae215889d197d10ae2fd8cca885310a444e8cbc885317ec66444238846227465c44238bf63312210c42108460f445f64423914a2fea210c8a31811106e20d842107a22faa210c8a517f1106e4518c068813102420d83d117d1106e4528bf68813228c60243ed87da10241e88be6881322945fa43ed9146300a1d7c3af07da238c5d943ed91722f021f0c42d07c2238c5d843e191722efa1eec42b07ba238c5d743dd91722ef21edc42907b6238c5d643db91722eea1d2c3a5084601ac560841a874b0e24576439f873e108420483ed157d0e7e1c48aea87330f841cc83a507ba0e7c1ed88ba89bb137447946a589a6167c26344fd8d3e1a9427e8278813b0d0406f80af01391c5e14787168cb716ac3ae827e855f0d0415780a1013912d619d87e289670d0432d41d38faa1f5c25a84b2839700040e982ad0395160e1a080dd01620272257c43d0b050f4e19f8572800b00141e94381895e23f2004c32700120a841c0465788e225d423b45cf830a25040c445cd91e6173c4bb85cc83db07b447d435186a223f21a4c34911f90d4e1a988fc8b97172c47945c98b9223ca003c0070cad14f629e88ee84af095c47c46638002198a1bdc37b10ad22fe1be88be8d33001434c437986fe0de2218c36108611c5638a88f88e7b1cf447d47378e6e23ea39fc73f11f51c4638888f891cb00040e547138e2623e243bc3410139096612c88f884bf097c47c425d84ba23e2285c3710a15012619f8048804b0cec012433d86f60cf2022c0030089))) (q (q (ReplayFast.packedGroup 6 0x1f444c587ca967323dc0198329043e01042b04b378c4a23ca59ac625080a11ba597c59b110e21e24c2c7af130a1ed2596c6810cc52c8e442887893771a6c4dd4b21905a2aca561cac306092c7e453852b10f129d6147823f1431278e36589f304a20ce2224c44913c50c7e0398a7486070c0c18f473389421cca58cc49912f2127258bc8ef09b620bc29a45c391fa0d7c2e1403d807a23da56cc43b08e50e16335838480bb017c02e8114815b02b408f8116944b1e0c3c689088cf323e444386788d0723e43418710872b10bc58488ef15ea297c1ca8b11164921264248a24922f212448b495595b22552211cccd15b2108a216c849085917ee56c85fa924310bc49048a385ca228a204c2e50811106e172841a926b0b9449a4389873210bc1c4406b885e01aa1f6c39905ca10bc1f68c7087a30e6421782e507a1226e2178399113515ce21783990ae5109e1cc82e5085e109a1edc399085e0b941ed8c4e90830e6421788408c1b10bc1cc860c883f10bc1cc841e880f10bc1cc840687d710bc1cc83ea870710bc1cc83828ab310bc1cc855916c5249e0058926921b10bc1728399121925a642489688ca72124329491b9092246a3aec8490eb92276424889c92b733344ad4959999a2562214cad9085110ae56c8ca708552c566668cd0962733346694b0f887a11041824b0d8f1a21d2585c0b310ed2c1e3128afc807f03fc01f81028dd7037407082fe8a5323e418286eb0cd212e2075c4350a52272a074c0e901d60bfa582c82710562422581c0c107961ce2580c8f30b1a2bfe2f7838e95fb1914293861c93371c444cd87128dd71bac376830495f70c94058811095f3220c4384a9983ee07f417f4a9791fa169c455886c94b72a642548a9694b3296421d8a5a95ef26c43d94af181c62bbe0d3818a95db1b5467f4aeb91de0ed452bc6310a691fde67b87f719f108ae1cc842f080e1a2420f856d161108a6114822b120d0ec652b88fa87270f1c1d8839295d3069c573c0b502312b9660f88f71882310c571c22f184e2b866058c1295bf30f461f822f1816236a56ec5df132a17722cac59511e52b6e4198a2a95ab17bc20685e085370a6c15387ce957720b441149238cda1eb2005c42f12462ae456a800a9573297c579442f9572137455d439987320f0c2174ad999561e3c6544ad79aba0f9a56ac39500d527be4f788f88827112420983c4846b0ee422c82350d892b4e06b8ad186460c02567c073145d2b3606a80268ff3307c61347f78ff21fdc19c4acb81c6039440e4a2180ce2882564c8a910f12b1e332867d0cc529e653c87ce958b0a3c1424ac38cd61eb2226c449089a0c12560c25103d61cda55fc30509de130255ec8d110f1125e45588b706a5009e0138024829704bc0a58496956f133c29a40db81b6036424a4ab5893604ac24a4ab38672270c33882610d952ac647e88ab10e12abe25183bd13e22ab64b98470941b10345064aab894a129c48449758da220a4365467991f219e420284b88d0725d4341425b8746101412d4aa9953a25cc4de4aa78942103424d4aa591e602fc06184d9138607143464aa3864a0c02550c41307a52a7e31883c10a2926f647985ed13792a7647985ed09b21a32286c8ef1076136c2864a9b894a18bc23b4a9591de0f0441983e903752a4e0ea8a8695231b1411a86c2951f0f0c1e0802501aa23ba546c039065e02d40708110951718dc3188187019223ba544c1d509b22a020dec5c7037a172a543c1e111c92a1612881eb0d1d2a060eb882d0f5929fe014802494fb053409f846c94f710642a64a7984661f2253bc35706a929d60c980d7030d29ce45489ce948329043654a71883217a2536c231066929ae1b7835494d30c0c4834a35834e28d2533c8fb1156299620c8734873f33ac67d412d963604b458e438b8ada2c243f1436386c60de21c1c38b07060e7a14fc29f121128fe0c98a3f11e5298e58d857d1639298667b87f919f1297e58d81271639297647d848d0d0a0f8c33f840f06711a1634288fa94af1d24207873a94ab336c6754a53874a1072528cb431695293e0d7818689930fa42644a4d8bc606dc2ee4a4b840a07fc17f4a49827204ec17f4a47832603240c34a4598b23182172cbd10cee2f4a171c2e505c5065e33a87b68323065c0c88906899313242634a439156106445e81b70bc528ee2f58a3a948325bc36447ab89b21f6c3d549cf8bda273a51fc4db11dd28f62638304837f06fc3464a3b8be2242251ccc79191d28de0d78a3581c6060a065c0390195078e0f188e4946704d408e8496946301cc148827b03fa07dc1ef4a2f851e09ea516c4d3060904de29a81370a7528ae1f4881c945333bc67f4a278546237a1cec39d066928964b4889d0aba24641d285af08390b8e1718906944704cc0a684969443064c35d4a1f8bde0ce250ec1b1120d286e10281ff07bd286613f895704f528561df8a14942f20cc3624a159066284e362899b0d8d28461fe83c4941f23ec20c873b03da144c24d4a0d8bde178a505c4030e3128262f784110bc5281e1de86c513b205344b98474940b19c436886c694070fe41e24a018f5a06fc3da493f830624fc0c449ff877e1b140a7853687670ecc1c949fd89ca17b42f249fb838a06e42f249f9893e25ec24c49f7905a27d633a89f38d8604fc365460791f2) (ReplayFast.packedGroup 6 0xacc185830098e71db4041827a97cf23cc2028be680f7069c0c1403580f600d40124c7186b20d74092437986ba0de2206c64909e2103456e4c6f984626fc0e2833896931bc45a442e1816a0b82635c03d079a0442634c039151d317e47e88870dc621c262ecc2d15c9294647e88d50de221b24f1c4370c4a1872383cb7b11c217cc528470382c61c1c38189e2924b2bc44928a3498b72c6c2c28b1c974b04dc5d2853a98af2c4c673889716ee2e2c1ee8c13184e30f46298c6118ea322c5d385fb19de259c44c88bb1146236c47188eb121e33746758d01113a194c2ae8a530b5e23b42168a6d8daa33ea049cc33186a024c536496f8a7a25bc29d4c51818203144f7473f91f6123439f841107c51d1631b864f03151a0e47c87450d05313e4d8867f0fa131360728540988f167c2d08304988b30cc36e8c348acb13542f685650a1530ee27784c6973313bc2634ac98b262b225cbc8fd0df221b2515c1a701c613ca4b5ca2b12d6271244fc89f165317c42f04b13973218dc5cb406b962601ac4a28b1080d701ac594494596362c74584894486670ccc47b4c398882272a517c23b145d30de26d86750f590cae19583230f9d30c627a84eb16b530be20c8ab483bb07744724c2991de188c58b4c258d3e211c416882498471ebc4ce87b2888f111c2258304984323dc01d82a3043904960928121120d0fee1fd83c4983b24242f8888b0b95306e47d8735134e1cda60cc76b040e09ea5f3c8f3110e18c42cf8be6982f0f7c4c1887698232bd442b88ef164a297a328c651030d303e1518a4b0c012cae0f88b2a915f22bc4374c0d8c8610dc24d4c098c9e069c2f149b991a6190c21b89b897df234c1cd864317c710dc30e474f91f61bd425e455f8e9e157a5ebc4f1108e1f225e6c419178e074c2d6879516312f1e31e84a5093d2dbe1d481108df31be447d46838ce61a0a39fc8fb091a0ce433f873e896b026c25a4b6d8e662c621e7c3cf043d2cae145828293cb19ac4f24a2b8802128423a42bd857a0afc59c44b587d212d24a5c3b508ed1aa635386a90a8d24ae0c2892b031524c64178a2a925324c44948b6d16de2d944a58b56956f1cb41a4495b910a1eb24acc8f3110a275a0aec47102ba11ba36dcc330db630d2017c14d02661272013c02711de0cec0128305005e2ada215c42b12b51026215895887bb0f742044b1380d62caa4adcb1312b517ee5898ce0884317ec6438c9e8837106c172842118392ee620d8c18962b106c60b45fb8bf62c52214cca308512ce603f8bcc8c6f18dc4794085967202125d7c0bf178d2e8600a8bd68cfb19f45d04b07886e2c1a4dbc9b711e52a4e0ff823915252d8e3c38bee96071b8c5dc4afb817e2c0a51fc0df15f506660c98199147e14d2554caa911e52b361568a929517189454541d783a2075c41686ca9503075454041538616054a106c59907fa0832100c20117c503ae35180ea938f02dc5d7424185820902288c3cd0a21112637984488f4b33dc67c87a516c5266e15f89c68817266c47c406f80de2b321fac59107ea102c1e245178b2e133c28b84c6980f1d4c42e834e809f0e8c02748579242215a602c64f0c86061a5bac59116e9300e35486a7060912ee45384ba980320cc5484bff8cea20b43614bfd80fa28625fdc2bd057e0bfa5fcc59b07dd2fde47e872d06952fd650c88f697e7020413d4bf1831e1ca25f7c40517d12fb61de86c897d71cb44724be98cea224c38c4be7899e171a57cc8fd0dc6229c57c4be58c6222525f1c2bd150d2f86650842897bf23ec372841507c52f760708bdb807200925ecc305072213ac2c78bc297af26645434bd397a623f25eac83307821b0a5e9c6e3110e2f462c98ab0979f1b8c5dc4bcd81020bfa5e5ca9106712f261508282978f26c426c87ae978b23bc1da8b169787134c26340eb879a03aa5e0c7d90cfe1f2a5cfc6e10d022e7a1e9c3fb07a52efe4488874977b193c49f4bbb827a29aa5dcc887176f164c5a44bb5975e0c124c1c2b705720bfa4c0c98113060adc17f499591e626542e34bb3972623ba5bac3fd16e92ec61518284975f028c04c858f157d2eb633a89e492ab25544ac4bab880e1a2452f426984d223ec3a588f89753322c5d3cb15193a17ea3f7c7ef19f1168e2d285a306092e960e1833884d332041348c8295db19dc3d84ad799ae336c678896712d2157456b85af12322bb444e488d911a21d25d1c41911f52e863338662973f19b4331490f921e108a5cec9070642049408a46b38d4e0e6a350c6a10d652d6e0718b5a97371ddc3b749898bc626242f04b958b22105c501443f887e0fe42c88b7481a3034406a82fe9727136c41787ac932b26542e24207840e23da044c08906692e365ab85f316c22dda52bc8ef0782295a5c4c07f04152e1e44287b491cf23cc31888e6970b135c3d64b81956a29345074b7f8dde1bcc1824b758de6105c1e2424184822dce0e881ef150d29a64428af686130c2453448e196fa23845ab8b6096e3062c492818296d726c43e74b6980f200925b1c2eb120d1f9e3bd83c108e1144628884b485e333dc67c87e705e12d7e019833496bb2c4c66f4b5b8652044241cc627107221d25acc7330939115e22b84550609271e06f89c696a7169c5a4c8ab10f12d1e1d18258923f23e412f891f04b12d1632185dc9317)) (q (ReplayFast.packedGroup 6 0x6f64798487189206f44db4d7d9612297c1ed4b0d918220c431a8b0c9af72a6453f4a538e661f8423a48ed99b62274675865319f6157452945af8ca610b42ae88ed07e216bc1f34cc7818e331a2eaca1f0baa174c53c4bf991fa234c5fc4d79936a35de4e7833892f325e411b4c1d983a23ca6bacc09151535ce1b880929ae32aac1d04d6f905a32726b6c93f1ad718dc56c4d6994de2bd44778a8314b60e626a0c0c71a8127064e0879e9acf23f409e895e99df17ec6774d6593063312265c58f099520d64c188349a2f345c2374d5f95ea23bc5848a5f1abd358e03983e4971f309c61e4089971e0f82020c04101112c965928b3a95af2f846458b5d174e2b5a6b0c3fd082530f661e8c5287af0f5c4d84d5f8fc61a226aecc6118e9104e2c884129047207c4c988229ab720b455d8993103d35662168cff113a29b26abc4e90fb613642f6850a9aab1a245a64d539506296c2ac46db8d12226236bcc33186a1b6c36b890894a7294c6a8c42d1a9f23b42d74d4d982a309a6a5c899117535266458c2718ea335661e8c5318c108c6619823118692b7e56f8c52997b220c65e4b8b8cea329a514cb4d16ae2e345b08cd487bb2e2c1ee48a394de2a0c52d889a885f1894217460d8c1a228a424c95d16ba28a44244d47877a1b126a2ccf70fba33e26a1c90906fa0492265c4ef1785131e26584e3098d35060a08cc69a7f224c4f64d3d910e2b2238bc7730d3e1dba387c89111162422381c291105a224c387871707fa32a43814d3b860a083620a820c9a7319d441688930f590f461e883db11c634de1178c0a965f234c4538b2e9a6b236c4714d2f8cd22cb2319c63310e934b61dc85349a57163c2c883049a5302f447d848d081e1812693c7490815349633987b697f323f44438bf890b323cc4498858936f26dc19c4d2391522d520d4c1a900fa060a1ddc3bb0946195a4dcc5a71371348647783c1106606ea68fc67f0d0928de03e8a369a3b19d438643fb8b4a0fea68dc64f16e1346626d89949a2f04d42394d158b2623ca689c405070f224c1c34d118f1e1ddc13d4d0f8a4613ac5e143fb882e0fea1fbc3f70609279e20289e69a1b059419c4d0b8f0e19d43614d0989ba21da682c32911ed340e31b8af094db194c4768a6c95bf307c47b8c15184e2b7a679c79d10dd32f633a84b895f718dc0c54af7817e030c26c8af6817719cc65e4051817601421e5c73315f60f2c64cc97b093d315e60187990edd312e1b083388a531e1c2944c498b3e16842944a7786ce29da0d1c18f0346062a5d5c3d111c5122e45b848a96ab33cc1824b3f8bde17b44f74b31831e06940c54aa18b222a8214fc18f034a061a13ac275053d2c4e47e835706ca0d4a536c55d0b5e294a52cc4191166306a48ccce719d629b23c2c9190b5d0d6e1ab835b120d10be20289df1a0603fa211cc4b1892315a1cccb3114b22eaa172cc4914b22cc4589842305ca0e64217878519312b5e6258ad684572cc452c822a9093312c42448e39892238a4a1cc49128517fe62485fe871329641c443ed989229645988b1307d90f4652c8b3107a1226e52c8b31113515ce52c8b310ae5109e6248b3114b22c4c213484194b22102306ca591662183220fca591662107a1c1ca5907051a2659886888ab32cc452c8558924f2cc4493400b9662002c59f8b54921b31245988a59162624322aecc4b0ab916be62585ae98a731246294b3d96622cf259dcb31167531566248c549a071e1c1e1846e93cf1e1c4f34cf59032205430e4cf389de1f224a4c8fd06a625241a54ced886e1ccc23c492d84f624b41414ce9854601f413c4ce589ce1f6c4d04a1f8bda287a050c0a110ed338e4598bd699c3240c13c4cdf91ae111430e43db9662312452c8c1f07b5336626e87ae99ab2de45a1889899a720bc28e881c99a3134c4ad4ccf9662296442086891572107a1d9c3c70765333644c88a5914a0f72054c82d1039027e054809f10ed312e47d8d45116a351a624cc49199a312447d86e71895333647c823f189523865b388e099970ffc292c5250741332647e88d310e50e86239896d08ed06fe0e281be829b0e840a689a30d9114962e385250b95331e050899e966723e43378cac96632cc42ca8b32998b23f41af823b0695330e039829104f5170e47e823b0b85330661986d31869257e47e895f0691327e3c38c9e991333ac6458c88997f2d746774cbd8fb21ed245dc8bb114532ee475890e930b1f644c24cb9835201f449f4cb7854601a413e49ab91f61a3c4d58736996b0c145bf866299671dec3c78282996301f451a440794b22a0c52d840687d729641f54caf962a30aa656c8f90f0e32b23c4c8f905061e24656c4050e1932ae147806904fd32a634e86a30609329e41687b492bf257c1a74ca58b2e166418243eb94b60faa282c5ab0a0a106447d4ca38b2a0d2a650c4190e81327e1db86c8993b211c40f4c9b9332160a358c6af0d6211ba263c52d098d26863e689a10f9d325606f80e709550a2614e828904f9276e32489da99270f745bb8b8a99132e9c66d47d389e21f4a023c257008e097a643c8f9080a321a059c0b3055d0f7658983dc91472c4c45143e196260f82499cb1312650ebe58983ae87a32c4c1e843db96260f6a643c8f9110e12e2642c87b155531fe21c877b0edd31f626c873298ef) (ReplayFast.packedGroup 6 0x25de2c688fb0832190c4bb8247048a188c702802706760ee417f8e070a6925de6ce85eb13651cbe479858d040620cc51388df0b5625da38ac0270cd2198c4f9872f149a1c52703c4dd1371381633486810cc5367647d84191b3a22cc1f18a5d11b21b6450a4e018cea20cc479889309b61eb21fbc3f711f529061018e0113d2147447d86e110662902701c8f3080a188c42c8bc51949290647d88f30c4619d4520889309b6165c4eb87b7026e26c22b7c9b10f6602ec2b74e0191e6136c449882f0cea1eb25d2cba50f6530de41d8c369bff0b245554be38c522f8a279c0e30601037e06f82ff007213ca175c12906690ba617582e9120d37f63a1848d077e37f2140c903050134ee3c38dee9a5b0dcc0da80089483188c26d8d2d01cd0fde52089f308b22a141fb4b758b560a8c5c0445588aa2dd245fc8bf12111c56303848d0e29009e124820d01ce0d0425589d30072009a073c4891a75037e07380de8a9f13d42a781108af715ec46c42ed85da0cf21c5c38b15722c926fec57f0a6d1fbe3f78cf6944f080c51347418832123433f88b30e8137ee46b8c030edd25de47d841911661cd43218a4d1b5a25dc39f45399466052c29c4977877e288c55a8a1303ca111a043c97711c501d603a8087044137e61c983048bbf06e40e285de844b09c411243d78faa1f5c1eb4df7807a00ec24a4df5912636ea6f9c31308f50e2e42b8b2507162c9a6f8c643075933861518ce081bf037c17f4def878220cc65486c29bdb193c5264db996822d2c6dc88f296ef2ddc1f04de1873623c24c6c5ef0fd11f363e8898d0f9936b64598dac903722cc3218d950e4e2d543e487d1021a3782304c60b0c12206a4fec0bf09b227f26f5c8b30d4632a42d18dac9b670ef42518470888311046d94de98832178a3e7c4ef0f9d379e31b84709bcb0ef42384cad934e32b26f1cc411285378627487d90e71377e4518ddd917617cc479489b91e6226c2f988ba948f01cc5234a3180fa2a2a2f2c637080a171a0acc5dd02b217924fdca311ac505660ac89fa9bb713ac2444dd981260d846224d2783e2330a54cc147028a0f7c54c88e495af335c59d8c7912a2255456b4b8d96962e32245ca090916349a39dc4190e752e3e47b8c1f045e2e3a60bc401182d1eee65487ba8c8319042938dd68c971e5c458864b10dd31560408b91167129e60ff8c5493f71f3c53c89fb067110b65ab842c990f309c66a43f18f0e321a1f3c3f107cd375e3128cde8e2f235c22787169bab36fc4d84dd3887618dc1d04dd187be358a6e7c30509a61a32693c4031a4d37361de8b6a879702fc1e54429991610a26e5cb390a81372639983a09b8f18842394bb180d22ec26e2cbb91855370e64684289ae735cc62245e789ca17b42f34a0b8e92282a6e0c33f0e5936fe20087490e3136f62698c229b770c1426987ac9b73225c4db49fd8b1a287c2e845138ea6220c1a5441d89b2144a1d2c3a5083925f63cc8d948bcf179c4be89fc9b6f2e341ee4db5876e0c126d9c787076e2cd2208c403082210c216dc2db05ae0d224b0c961069536c60f88bb09a2723cc2cb86251a2536be1c187e29acb310459d4d4f98da23aa6a5c23b051624b2024c05500912bbe0648aee9a9335245d346538b1a278a216c8f3168217cc6a542e799ba33ac680889d0ca60fc41f38d4f085a33ec67e82e719ae24426b0cc0b1911350663d8c8e8ff31fe461e4c9b916233ca644c8b9187e25de60f88da8b5f33ec2d7471592ee1c521fdc43d07f5319e6448cfa8fbb33dc3ee8cf8969322ac55e4ad798c22b5a354c8d10d522d22632c4d90a1531561228a86982f0ce424684309723005c0098c16937305140098c9a926718a44dc44c78b2e131a20dc93308350ebe1d7841a926b24cc49a455d875e24d21f8c55d07e10e962ae83a4928731544a14b3d98aa319a59dcc5518c901ae0358b3c87c32e441f04b27964e2cea687cd6511f92ade55b88fc997b32f447c4c5181a6314225ac09709692ebe0618bae974300445d042a9855203341868aa2833f18dc0cf46e98dd23582550c2b91a812a4e2c78d0e93cf0fe4550414d93ce23e209ac13502990ab61568a92814b13740524cab847632aa2d2c6d10d9e28ea19bc5a5082e190419b4dad89de2d126d5c23b051e28625a2c419168936a64d0816b0f3d138e271833913620f540b589a089c71f6c27189a083b7076c4724387870e23ca508c41714211e2e3c5888c95af323c63a8ad6973f2e7c1cd4da78c5618842d64da3848e368a6d2c58d0c39368e25589831a8122965bb88a49b4331b463a43cb81820f2a6cfc23b07b11b0636489a30d81367645984e9134207142f04d9b89de22f26ccc4ef0b1e17826cbc9830695365620c88b3154e126c55a89b113421f44274867f0e65364e08283048e2f1e6438b4c99881e10c2352c4ed0d491ce63998c990e7136460a28a1b0956237a6c7cce719ae1b544244d8d995234bc1824bbf8f0e20c45df4d8b93062522344c689112d1cc60f887309a53030c6944bbf8c6a2efa6c4c23b16551ab6468869f0f321ab2536c89d085a29b262bc7770872315a6c3c89d0b5d361650f85e09b0704f465c4d8191661a045eb4d7f89da2f0a629c8b3083219242788adc872b0e5459d4c1198222cea61fcc3f18a53126416852d1952208a4dbc5f316ed)))) (q (q (q (ReplayFast.packedGroup 6 0x1bd404c87e1083226b437c864f049a126c52681550e66092c087431f98d613d44798aa915aa0ce413989c285a30b4447942f383a20802168c8ef076a18c458b4163910a270a087cb8711e503ce22182bd15a50216042859311e502163788d070b6e026437a86f71c821b8c47c89ad0df20214402852f102204141f4810f01e61f442bc88ef05e623dc1018ce90832058c59585ab0921058e20c8bc70406112c326816319661e0c3c685ab0d262d620b1c31f15221ccc529847112e623ca042c6f11a0e16dc37a86f71c821b8c47c89ad0df2058c04284e905a205e422188f7079e340c0aa42d1810a13d40b18ce30b6e1bd437b8e4105a2341a248c505093a09cc399444b8e720a946598a9085e7341c32781af11ee080c152828316561e3c548873885a330e401e8b5b11ed02160b186f11a0e16dc37a86f71c82338c37188f9135a1be43e487cb11ee1ff44218845040633a420c844b17de190c61c83b7049a0ecc31585e9007a0b440428b1d0b562caa0b1c6f11a0e338c07185b701321bd437b8e410dc623e44d686f91b4a0f3c0b186f90de21b8c47c82f3051e01cc50c88f685e71bd437c86f1135a1b8c47c86f71c8216dc6d283cf09d2341c0aa88f682c71f2447b83330ffa210c422820319d22b3c20c87e1076e0ecc4e5803d049a0214240849105e6058c28242f391ee080c659847108ea25cc479408591ee080c07185e9038a0bcc7228084849b193c0d384de82ab0edc27a80e30132080c19487e10766272c01e8c6b0a9e0554126826104e61b242828cb282ab1ccc19c8dfd02aa32cc23a43cf9a0e038c04c87cb0fa213d427483330ffa210c42288f7040633a456784190fc20edc1d989cb007a31ac2a78c0905e632cc1e78a9114a605540b442f38b56141471a849b05e60ce42528a25152136966838ce301c60a2c0fd844319860a0c49680830b560ecc4e583b7083200f447b83290a0a20b40b187cb0fa213d4274854f10862114635849b1812129439982f3144a094412586cc82c710643ed827313621ccc4f5854f02c516de37a86f70a56348c68388111c8502162db80849a0701cc53a45b79b4a093436540858b6e02141b0816986721b746a3416382d2058c2f083a102a2340a722ccb30ad216ac282808304e60b343998a250c7a126a721c4cb11e5390668386a3101e348a218c3ff08611c5e36f871685030a8c140402d823200b40884e3f8a9e304649e811287170e2c6084041808e010412f4be589b622144df48d591fa23543788a9684bb09741d18be511e538f62cd8e3b910a21c25f5cbeb05fd2e1626d88850f65072e0f081ca8a032e1428087b49c7328ec2c689b28e4b02f405f86dc844723dc2d58725123a088a71bc753110a252271acdfd11f538ce32b847708e20e8c3c782569c6320b43b4456d964a15b46084659908e1962717c7510eb22422716c8b711560d22715c66b165938a60398daa9c4f1dec5574e2591ee0c8c0f0821c9c470fb4710c90f05ca387e3a58c58936f26dc4794e099c120f7270ecc8d174d2c8e2cd8b22897b1e6425e4e1b89b6256a70cc905121d385e3218adc9c2b03341948b969b0f13d42f0491999ce337467589191a02361a709c9d7037e0ce21a6c34d11f91676416859c9b4b07ac13087ca8d9f369436783aa9c2318dc0c9846e83eb0bfc0fa86eb17b5289e0648a26871724845848b1107152d9e5a58b670e0d346647986311a31383e202877708e52726182844d13913836103869f0c01382e2d5879904fd38261f5892116222c945a68559136e23ca703c3c1107614fa702c28f1761380e2cc83c49b7f1e1c6df4b1d9556303258dc0c1077a33b239dc4f5023105560b0815518110bae47d87990e7504b658d8b1d025a0baa700c23506711ab63bd86f10d59294647e88a714a12e5e091803305690d8e59c8a4900f50c6618c8362917f08ec5cb488d91e622142e4487d90fa22fa3bac77511192b4e1898ad29bfb16ac15189ea9b4b28ec36883aa9b3b113c5d6434d86de0d326c6c787078211b2287c6450a1d347e1e08536804f009c479858c97c712246c64027804e14745f1864291ff0a841b688fe992b13d445e4c3783da287a2a7c64f0a9d22de45b88fa975b190c6d24a598ce6261226bc82f09ad29062ff894c941f2ad45074a27824a046250ec9d304f525de5318c5b067114ee31184db0a75135e26b87db0f3d06960d28a1c8e5f13744cf4027804e234c47e4607910e181a013c8d7004d1c563a38dfc8cd3296447d43578f0e2eb2013c8d3004d0a5e47d848d1a3e0ce2013c027056223cc0c8c893186d009e10180270652064418580e30601064610180271be614744798e03112602763368b92804f080c419851d1c0227a438a88f30c46080c70089e911f620cc520851d102a231440588cd052e06441228c950cd2009c19d83b9095614d40a0809c832329047008815118a202c466829712920d5c10188df05420a7410180e3060601cc09e81a703211c5631484370f0e0f041dd896b03760ce440a8a90813b137404e46698cd22cb20c8c1910319122e47984d50a7607042e6429791e6188c10189e911f60ca4419851d0c8610642c6872f0476091464a89770b56122c2d582450476163420c864308a2112c14b8714891701cc14b871506760ee44e483cf1b22284c0dd848b0db9) (ReplayFast.packedGroup 6 0x23dc416816d110a23ca0b6cd07102e080c03e808300fe0204439872d11e627a40b68341060a041433f8b6c82db01f4041807f01020f246838b3917d619dc5408b8702da08cc1828733020a127218fc8f3110a2aa2105c9e911ed055616680750e561c9c37886e311f21bdc4d686f90dea341c68a831f0c6e0e9c06b8443079e341c47983c9110a2aa408781291a0e201440c844b0722341c40b8851189a22145868811100a20641a0819b15ba1784126864d03061b3c0a3820b0ad205546e686c488970c143f08105076e2c640b18732879f0c7c16688f30326341c37c86e311f21bc422186371a2a1bdc37a882d110a2aa447b82030ad2132c1d5c30519521f841db8a910e6611c2087c10f11e50e9e37a86f7063e18dc68a8bee863f1bdc37a831f0736234c68a864313c623ca191cc0d17de11ac23385870e650c7e03a872b1a0e0b3468a80d70ca2061c32784df135a293439386f5035e07aa094c8f7040604a20f5c67f09de1ccc0f542f380660452018c1af00610b3637a86f711de0fa41e088f311de18c458b41eb8fc2126a0b1c1e903d61b1a094c3291841042e2678a56810b080c67440759a0e01d410188f680eb1bdc03a86f5010a2f6447940858dc623e437c86f11a0e2b3c03a852b06821bdc37a8547010a26b4248808300fa0af459c810b11f2341c15e83411672077419284f3107a1064071854704d604a41b884e1049a132447782a9099a058c093898f05e60c7a0b1c11515d2178447b82f316bd04a62d58d07057a0d0459c832509e620f403e84190106038c0948d07064a0af427988f309a6058a094c7330936127401e854f11e6341c26088ef11ee0aa4166820082170a0c3c7828b021610641a08b391a0e0af404180e3064a151c0948d0705520c94279883d0a8e13842668323024e0c7c2f688f28647038c1928ae90bc207143d88677040223da094c1290f1e077419184d311e50c8e4c783611a0e0c9427988f302c60c8a094cae90252341c154878f057a0d0459c81dd064a13cc41e807d01060e9c1b083ab11e50e9e6838e25007a23dc01980e3064a0cd442a864f049a1ce4479816b02c504a660483ce821723bc1f483a711de0f040ee8d07064a13cc41e841901c6112c25984f502d6174c240883d1a0e038c094810b1c49120608b803d0e7223dc2c48480889723bc0ee8d0701c60c94604844b0252130447944918dc623e437c86f11a0e021437b80750a561bd4221860109221bd403a85470a56193c0d384ef11791246683827b0f1e16ac0718547092233a447b449182aa10dc32188f7083237dc5158c3111790e9e27084c8825323bc1e08d07064a13d40b5802d074e1614094833506c20ce42c488f709032b34576820088972ba41e7c73b0bc10eae2698885155e31ba191caaf06710c7e3ed850a85e7030c05f81c518de1ec43a98677008d07760e681dc859b19dc6684163907a341c0b182cd07d223ba168c96d0d8d0b3652b8163855219c44ad41559a0e0c940c388f30c6e058c15488ef07d205520b1c8f30832341c416888509a62c343d989bf0d1a384c1de81631786206436283ab0c9a288a0b1c4f50ba6044401e8a7a82ab133c27b40758de21be403a81551a0e080c47b415599d223da087c3ff11d103ce351839b187101d66838075040623da03ac6f1010a1b8c47c89ad0df21bd419186f501321b8c47c86f90de2341c56787e1083202144d685ab02aa0ccc40887fd101e23dc28280f3076e272c07583b3007a038c16880751a0e1b8c47c86f90de22b3c04286f501321f842d58155066620443fe880f0dee23dc28280f301d6272c01e8a2b076e0a840b1810f0cee080418f8d151485043e37882a901c628ac37c86e311f2233c1998419135a1b1c36182950ad20af41808311059a193c2ef810e859b1974092837d05e626b42ef810e82c723e404c8d070fc20ccc40887fd101e23dc07981631a0e23e456780990fc20edc4e580eb11de24cc166803d1456290c54a85950c6e173c59c89cb007a28fc0ba899b09ba2bac479407586720d844f5864f063e1974100807502c50c8e14185b10f1e0a2c47b86a311f2341c56783b7057a03ac19284f3107a1b0c33b80e301321f841008b3901620f3c07580b11a0e038c19283b70d460cec327831f0232272c25a881711de03c419143cf879e00f40828c6b022e05d44cd84dd01e22bac47943cf9672341c15e80eb064a13cc41e83b70d4602643f0833b139612d4225881711de0f3c0d3891514850f3e05880e3064a0464078832391e626e4428407580ea263a18fc64305990bce326863d14490b46560824b0d8d0b36071803d0c9e120451f8b39030e15a46f3416391de341c4078811139600f41d983b70ffa1064156820103c219dc2b584590d8e1e3414a81630c9a18f4512855f10f614020b1caa70aa2348436e40f39a0e0cec22180f305e601fc4778b3901d214441c984b518ee00f40588a3f022e193c0ba8aa7133613741d3857d067209cc12587b082ab23dc0aa85ab0dea026468387e10832021437b880507d2041447b88ef054a127428282a90c9a058c13982cd0e661fb4555887f161a23ca0b1c4a30942058c47941558b56141416880851a0e0c8c37a80990dc623e437c86f1159e1f844d680d701e61a8c4e580eb076600f451582a9105a2094433885b063e)) (q (ReplayFast.packedGroup 6 0x2114605860f02222c5401e8213185630cc49b8c410bfe2cec4a78955184210541fc8495093e145454d87950942128c3c68bac98430c1471586f51a66363c5f08c8f18da31e237ec111007a1bf44bd849f182f128460b46fd89321bf460bc4a3155622244f64a3f947e23f25d6c909111220fa5b7c33316dd0d461a88bad11fa0adc15c8b3897df38bc6414bad80fe23ec1a880811306234c5d6859b11e52eb61f7888511e52e964238ce49747128c1de8e3289f31e1c27c4b9187fe0e8228dc8ef0a3624ce41d84db14ad2476419891c86a30d4447c817f198a24ca185c75306be0fba02dc30b06520c0202bc05b00ae046a179c12305e524ce49988d308a223cc3128bac8b4f169c5a24933926606040bf860f0a5e184c29688f311f60dfc18280011672331c64a80a0926723bc499444987f211225c6c30b1a0a0c025c3c3c10a6915ee250874919310d464798d1306a22e1c2bd88fb15422ce4000820d00e61104182435191f622cc03988f30c4a10145c3857b11f60d443a98995041a16340c0817f168a13d40b580a116720004220830486a305fc1a8858d0c4a02040c0817f041a2d1427a80a1167212ac00087fd06950d4643988ab06a122d606280c101a623ec45982968af701cc45a44c3898615ea45ac8ef116a23ca5c3c8fd11e616dc47d4b6d898e0a5a507c4e9141d2d7e2d58ba3181916865848a6f14b6333a0cec19d0b4123fe3278643148d16860db868c8b3f31846b98c3c87e321cc453895e86af19d41ab85a10b3e34ea1abc8ff110a0d5c1f88871114e23ea1f8c67511fe2d7c1f888f70d3e36ac2864b5f80e6020c4ef48ff8dc623ea286c9df0c6210144bf8d8c864f23bc1e0850c835706ac19388fe96b31b8c53a88f89693385c68d8adc965f165409e89da8823287c24684110671185e1cd861707fa1b9420b8e02923b1a7c597411b8232247408d4b2f8a3a235c40e44bd91f6106445984bc963710643cc8643089e126a58bca63189604b2586c51d01ca01ea580c27d0b5619a2576c13d11e62d045c64aeb920a000c1664ae791e6221c20285ca95a723bc26d882f139a0fa45d24abd828a0282551c873115616ca54ac8f31682299253ccb7f1c5529965ab85f3199928fe44283ee945723f41ef8958942320ec70d46c9933a1b224ffc8f307fe2c024fec20908f52646067833313222e5a4e6c4db105e26fa1a6c8fd06be0aac1a649c98dd615024cbc1f111ed21b616c81108977229c25d899710d926e631b8193037526b627a84f116b525865d38d4f1919256647e8961069d23a63a98abc8bbb13d405a85dc916f23bc28d8534916b10dc4ef488d804e23ba440c23b1c0921fe1fc83a090f70c9457342d185a21b2a3abc8fd0a561d5a1ccc0cd154508ae115839911dd21ce45a88fa90cf10dc200878709420f04314847890cb031405e80c3182d218621c87990b01206e31b86250309079e0f3881a90b71a746f547158e2a23ba381c70311f1213635089c8900b1b7c62b47fd8b4e2fba20fc41f1c111d3605f8b1a8917122c477473b93fe23ba348c0d313f9196e3788b488903166c240410b816e042a079c09701e5194e2c98ca28c8307cc6f946038dca28421f8c3f111f117a62c6864085cf0b9c48c45db8c86194a2e9c6e11a5d16de3718b2e8b6b003c5c841418586050458545b391fa176c1a443ef91fa21cc4d683ee83df180c47e41cb83de072a065c205019516c64408b0c8b4b193464d42c1858229e21fdc6e507f50836372820c8b13003c4dc45878f1e196a166c2cd190115b62b6838a897712ec47e458583f6352a2bcc09b016e23f44538690803b007400c812c803f008400f812c8aef0324574456f894a371a2b5c843139915a64ea89ec8abf16543a9886106951546442883e8a9f22dc426450b8b2a22dc43283488a0323ec4598a6486e30dc448244f790fe3212031c21d0222018c0298b3889bf26c43d844cf956a0ce2266c82f0add13263a98a8109a623ca259c73304150dde3a6879506ed12464798ab309a62562240c8d3160d11ae15889e888cf0acc4f4444b8e6638ca218c8ef10660f042bb43cf8b6a16cc1d0410b91de0fa4419810a874f25cc446439d8336364a191c28d050e0492171c28d050e0b8a17dc67704ad0b36641826907390af6150828284171c9c395849c83d703140608847189d05b63998339081e12720aac59b110a21ca0a8c0e3057a2a8a03ac0750b2623ca03ac6f500ea0554393872b00fa0c7c0a886f70dea03ac5ec88f282a3054432781eb0499054618f8d0700ea0b3437a86f90dee1b8c0aa89ad0e4e1cac040807f11ee080c105871d02da054444288f282a323e4683808100fa01fc04188f704060bec469880b102a20b44798329040601f404180d7074e0c8c24d849d007a153c5e18305076e0ecc0a882bd16d617542184151865237cc23d80f70316054456a816306710e9e08c811509ea00f45e189cb0609082e159820a8647128c39984a10466270a17dcd070652035c41688730e5a37cc23d89e9064623cc1d38b0d10e620b41e48d07028a0f7c09e8beb0cee2a045c384d304660c146548733076e272c41283b30d8e126c01e82fb0a9e2b542f085a506710e9e0c580f70232045427a803d17860c1465489ca82db055437a86f90dee1b8c47c8075135a1c9c39582cd063e) (ReplayFast.packedGroup 6 0x5842878351030209043958b391a1226fa234c9f9054a1ce45958a0508d219c44ba44f78dfa190c26788f288e318a44bd42f98ce20b420b2cb8711dd05860b2822102fe008c55186fd06a206040bc845100fa190c5a28dad09ea058406080c50cfe1f340318df113f20be442184f708e21bd4079852a82c31bf4110807d02fe008c5518b4509ea190c20c85e31b5a01cc0b2850f030205e422887330e7223dc606849500c61e0439386811406043406c83c70c120ce40b0847694070c145ca88f289ef23f411d88f306961d4c4f6447189ee280a0b2c22102fe008c55186fd0a1e05e422887d900fa190c20c8b450bc61ee40b2807311ee1ccc39c80651b2a2d7c24a879d041e369c4ff8339023a11c43c78283047622fc46988fc82cb10643218164844308840bf80231546234c522852d0a5e14ac59188f2948b088446985db11e5280e4698b52936f10643cc81ec92f7147466f47bd818a03044f642218046088447e8351047623cc71b88f3018a03044f6478180c61f422ecc62513fd08862ec817f0046146c2d9815f11fa2a8c37e850f030205e422888f7105a088437e818102f2114434f86430f7a14b42978b7f1c561e023dec69f11ae20b40298c25104a2d6c5b7803d0f790886714807d047623cc71b86430e66189401f810f0e720e84110803d07f22d6c6548063104517660bf80230bb216cc0af88fd0dfa143c0c0817908a201cc03e823b11e638dc39c873311ee1894087849500c62d7c19c820f107b32cc55747bd8f3237c23c0c8f3099f10fc1cd8dd682cb2c6c3cc8165099d1cae6c4873316bd1c063f587f104662aac3ce8c1a8dfb163447946fb8cae03644fc46bf8e661ce406c86568d5713a43ed87ca8a1f143c20c88b309d2385c47946a18162191e19781108c3314bc5bf45f991de0f04299457d8e9629122bdc64314e1146e47e836f0b65143e06180bf00460d443ed882d0a1e0d4441680c3017e1544479450f91fa23cc69f89c311f208ec71b41cf905a073c0edc3f9195107360e681da89c70edc68544df824e15f447744b38796155c2a989b11341126618286a114f1098e64082631905125601e84f50aa62d6a217c671067110562ab85531341008e01188f288032a0c2d0850f1ad10f563218d9484d710042bd42218c8a211c1e58b6a84270f1c182420f840e356a0e9c36d06620e5a0e7c3a10d62128c25084de82e713d408d4107995238c2032c4a70f2a126a031c03d0666155c088402380c6008c309861500ca1afc65241038f6a261c3d8406580ca008c03186130c2a0434416881c80cb026c07940638046166c47e82c7058a2ce2029c69f105a2072025c67f096500fe29684ca8047008c3cc844914a2235c01f852d0a5e1acc5bf8c7e807f235c34f807f01021cb4416881c8047020403f80230e5a23f444288a71991008e4168022805b1cac393849a804711440bf8351004601cc01f8b0700fe020451f8999009618941d083f907fe00b440e88f11952131c5e184d30f720f543d883390d5e36ca016c07d030205e4228860f073631240008333167200b4029897b022200f424c404191f2041c1108c710081012e25084a31a7e20b403084a30942012c44789ec8097128c25089b100c6128c25089b111f219fc4f68753110a222447e8aab0476210c025834e80c71ccc26c87b30f6222245558843104626840d686ab06f501864568647108a33ca025c8730fa100fe03f808106a205fc46988c5119a23f44cc882d007e201c02584a10946074c03088f90476018c33f87d110e6301c4f6406383a6268439984d9035a1ecc3d8888915561aac1bd404b905a00fc403807f0102234c47e8999119a2314308861900fa01cc312835108a2018c10689010cae1e04080804b039e1bec3808305178636a43de87bf0d09018e416803f100e01fc04088d311fa2664308861900e618941a8845100c61e3c4ea8ad908e20fe41de84e30f75018e47c823b00fe02044cc807d0046114414185ab1b29018644980bb18fa1e7a025c893017610143da8a010b5a1ce408e89b10bf215ea01fc6190046208c64e8333108623dc46988fd119a2314308807d00e618941a8818102f2114460b83a107460fe420288f9005a08ec4bd88cf093200f40318111022a09ac150805316720004030851b18e2095a016c07d030205e4228849b093e16ac01e806280470d440c0817908a2081c032802305fa00fc41e8823066609dc64b807f00e601f459c8a6f0682014c0168611118a233442388430df900b61f5892100d6002c5418a5b071215b45a8892905fa081c41183331a0e335c6698b07103a23bc57a8d5f1612044408c802d0a5e297c5a6811f11c2156416689b707c2106c02584890a56316447e8d33133223dc60f81f10426302c6198b15127630ac2ff8c411676253c4aa8d8f17c2323c6368c788097081c715839b082a280a01fc065040e0d440c0817908a205cc17e8277192e01cc03e8b3900a600fc30c8611118a23346ad8d6f0666210c37e403f80a6012c1a082fd007e0b0c51f403f840e334c08188ef160e047c07f803f085e316410782070a5e20b440e420f94de0fac490806b00162a0c52d83890ada2d44494820719a635a45a688e116122bd44778a5f1aa626dc1f0841b059a341c3128cd7105a356c2b583c3041e23dc60f881d0666))) (q (q (ReplayFast.packedGroup 6 0x165413c85ab03da0bfc19d81e509d605140a381ed05fe0cec1038a4517b600e409e8b571682249c47985f3125e0d1c3548ce915060e0c490806b169e2d945bd8a1d0716182c20d8b090dfa0d141a188fb092e10646368c970b2a27fc52f80cb181629bc2d0869d19522a3c52d8609183e1e243c08c13184e250c55f8af508b6183461e88db167a238c63c8c6312a631d46488be1085605bc31287fc82df2e0c52d8a6f14be2c242f98b5707da32345d385fb1c4210642ca8cdd19e2259c1268d070b2a18dc0b780f50a2a197448c8d99102616f461d424d830e13bc12641e583ca23bc27784c083cb0c1429581e514cd116e6198c350e4a13bc6608d8483db0d1c10386a904f216ac37e8a45068a04f41a188fb092e33a420c88f30b2a00040088a2911de08dc654809909de36640a48ad511fe301431b845b068e09e42d58345068623ec24b84190cfe07b42b2850510be23e4139824b0f962b34653445b8e660ce452884bf08b60e3225fc515080a16f42e088f9097e2a044068ba114cb078c6914a5188ea047424e4a4591e6051c2ca80c90dd623bc514c0010d462afa50ec13d11f6165412b8ca889d723cc40c84cb1951095e32484eb1179013e023804f04ad280e33b81e28d5323cc44286a911f527fe17f802903e9267e4598ca092f71f541bd4939914e38f249bc4190e6d22fe4428958916f19ac18248778d2e23ea436c1fb060121960f980e300b520f601d85608167292405982fe88eb2ab423a47fb91de026c04b883b077222da3f1c6370c4606223ecc873114e16ca3e9c843105220923c0cc1f0f011f3612486e306951ed671a829304f91ebe60881108f170aec28d4789983e23dc348893b1a6e2c523c0cbb918562b9230cc8d70f321a7c0298c7f0a5a18623a3c8ab1bd11cae5b380888e4f0324055468b905a19ac34547078d3a38aa380c6eb00f51bf63c78a188df7149c42388248dc31e1c33a89c51b66280419c437186e20b321bccbef19010c760ca831d06f11afe1478a1c8d2324dc60f8c2a8d1f292c44046839742078c67188fa8cf70fec5f1466787d61f8a32bc625080a224c34846398476162a315c6710fb2040a1eecb8315da0f72310c6df1735185e5888b248c172bb41f0460991e62d046dc813d14c917d647e823b069d07e60fc88e48bd304f457745bf914e1b8c43c456584f216ac334454387823002289c67b0cce32d2287cb6516f513de3f687f3121113964198d1e89771a7c71844ad89ca15921d6c649075911e601188fa88d3020403f8998880318e430e420f8406083a1eacaa913fe0ce216ccc5b162d0b5e202847880971ccc025423385ae21b2110c4f505b21f2a0f5c8470fa5079e4d887cc83031a7c55d4179905e150a08cc9b1067219c465340ab8156047c08d40f1815e267c078811882d70ecc4f64161897623f2025c625172100b613082d08047058447c850f06a21144039807d07f6190c20c8023005a22cc0258733181a1e740b5889311e505ae0bc816b1a2623e20b5c065060a1a04336868f091a1d1c08e86570c42369c0b5417988321ccc606879d0c86019408283c70d7e043419c860b0c4218ac43285f51212210c413882482d72c143da404b916a23e2016c64311f21ce4341889311e5008e37e807d02fe008c0b088f90dce1b8c1a48e2d08d20d4428986e10c8601cc1fd850f030205e4228839b11ee00b447b816111f21b9c011817f1c5a01f432186fd0a1e06040bc8451095a2d1427a804b0dfa058447c802302fe12b40f3845102f206041a8850f00fa058447c83fb0dc2269c011817f0dce144c71688f70dfa12b45a2816b0f3a13d436f81eb04421fc4321841900ca27e45e38701160a10020f5c8f906a219cc2d588f702fe144c03f818119b221dc525878911e505ae27a8419181a37c439b8733046607a40b582210609079e6d6848880971ce401e8647079a376a016c04b03d62f5c399802c8097012c01e8b5b0dc2190c1fd806307aa079c39384830c121bec5aa404b8dc21ce40258bc101761f6427787d1060a1fec4e5446989ea057c5a24401918a18ac3c54221865e31aa0b5c16b0f5d058647b807d00e605840c0817908a208843cc8df1007a10042f486a088032ce400084f6844311a437e817f00462a8c3218161030205e422888bf04422dcc5958b39054a00f459b8afd0d41088637e817f00462a8c23488bf00fe2a0c1c1892100d6002c52d8a6f071215b45a8892904422d5c5b2870708a2100451483e10836190c0b0850f030205e46058b150e560d444168c0b0dfa05fc0118aa30c86088420c85e30a1e11440608cc10ce2241449c86170ce209843da87b10b7e23ca30bc2d10d3a307c6158c411286325c32188f3152a18942ed8c1319ea185c1cd8c271a0e31641bf8c3d1a6631b456b472b8e7200f44798a09160e1e043508a4a8bd317a4479446988a2190c20c80650dfa05fc0118aa30442178c28783510c16234c46288cd11fa08ec47989ff069617c42f58a3b0ea62c1423482070f02030441e4469918a233446b817f0046234c47986fd1546088432184190bc623f411d834b0ea617ac22880650be22c1439586cf1476182c4ff81610a1e06040bc8469007a0b4433b867105820ce459c83cb0d4120f63f589c28f031ccc19c8b5f10791cae37e822102fe008c5518b4509ea) (ReplayFast.packedGroup 6 0xb423f4c7e906712c1661e88968c0f23e43718606960719d46fa4afd8ea620fa2dec2030b790bee081875305f5274e4e98daa8cbf08dc35584170cbd2bee37e815c95db1dec5714ae58226083a571c69f0d5126be47e835f1b1507de0fb89ae8cb7221432d4ad9815e044a50ecdc514392a5e6098a9683eb0d040fa4537825e047429b4a71899e0ce2095c12b14e12b5e097811d0a6508361068be2957f131c19c4abd816a0cbc3d744fb91de136c27d4aad918a2efa54dc20308cd1f7e368882910861f7c1bd4a97910626120b2c8ef09b6059216bc12b023a0b5a54ac4db1c0d29e60958de4915b10fc4564a71823a11da532c8f903b20d7c12f4a4f817e030c0698422948b11e45c14a2984760a2c6d84a1d9aca2b8c44c4a1786d60d94483421183b20842303c60711f121fe296881c808b189443f4033824600cc02249e1850e0a341918907064204524ddc50f16862d9a16bc62505ad17662ec88f2915b0c145bf86811375016e158805a90df2114456886e8343047436341838c9e190c0c1419f95f6043a053c19f014e06824ebc799089e190c61746339076230c44787790c6522be4658845115d019e0338a4e936f32046418269117f34d43ad8d7285db1d4c45f413182620bb22e3c5cb0b8e27841d042e1864a0b824c4c787197917062f189890b821782436c31310d9024e04988f6934725bc4464985913225be60f8c2692cf23cc47c8405110e0ef41db81bc8a530edc29444f384060ca4279495b8ae634d20c2c6370c4606124a2c2b106010596477883b02c910be36786c50d960ef421743eb87d62c9459389450ccd254e03e81af0305250e4798c930be524f63a98885069d1c463ed89b1091a100c388448b8916275c19c89b11a4924de3388984924f00ec0d7805892472a0c52d88409243081c34f82828f271e4c3b8c7710edd1f0636d8ab90f81065e41d81968e2323e4449871092330e8c70848ff8f3237da128c24b04a21b1a29dc53b11dd0c9e318832691c723cc20288931a31236e5b08b768a5314a447c438387062c9459389451b5d227e2f288f88cab1e2c6aa8a5f15e5179633a8893195a05321d7c927075d15562f288f282d71a8c0b544b38aaa12ca1c4c655071122666218b3a912f310c59e488d9886250a348cbb90d21220e5dc8c2c90bf2c543484857962a30b21f0cb7907c120e65b28b7c80d701ac5a747fd80d62d42005c06b001508ae11588968f8308ac44c478b84562d321f5c3eb10ad1c0e1f5892087070e0c42b469b851e1c0a289c83b0d35133e289830483cb163426740d18b2e0792059c0d101651e262d5893680b707cc02d4113908e044a275c4eb11f110b621688fa8f03211c5b7415582aa23f23b1c9b711f51cae1518b5e8e4b223c41c45a985722af2260c6f116b10abe2d48b98818f031c157431d8136130214cc2990639018646680608ba71a742e940f3813603ca085c0a30215180e2c886028daf142462846a98f322dfc3b7469b89b626c433a88930f6d19e634d86ef1c550cb63c388ef08620f04196465d8dee2e521d7c9290e560eba32ac38312410e6615d83988a1f2d5c2f9850e84d717bc135461f8a562a5a13ec27d054a23ea306c6e311f5182e31a8a3a8bcb17940c242af81620aba304c787076e38422b9c5731bb90576477815d0862150c19c45d58dc6220c33a8dbe8b9b25bc47743a9840632da089c3a90666044c49e8b6e8b83193c27a8e3e8b7b27a444645a191e623bc31184d50b9a070429e456d898e0c12290c82d12b51416146827e872f1e3c3b1827e86e70dcc1cb44eb91263472260c0b70a562cb225fc8931245116e3c588fc885b10643cc8734884722142a88339133a2eba200c58d0c3e10021f6c3bd026a11b20aec3c102b90f666548a1687a312246df40138026003411e83d8865b18942028cec84af0aec1aa424d987e307c46d41ed865a0e5a0f2c52113c5020e04181e50dee23ea0f2c8f313ce020a0b7c67703aa3342041c083195105266688ca881071aa41a3820703da0a0c3c78595068a13ac09e88f3028a05bc59c89c715ea11e45c1807319d22a0c47d82570b4210b458480990686020c0f28a5f070624845378a5b071215b41ee8081092e10645a08b57046e05242778d99113e2b541e88ba1049a2b344d1827287a3081c141878f124e17cc4978383124201ac5a78b6516f6022420d8bb90d22305462e8943013229bc52d83890ada2d2c0008c6d11f6325c60f8adf07a22cf46318c7918ea254c6488be108560fb431e864d040e0a0c3c78c6d11f617cc6838c971656302c2d88aaf0dae24142ea8423100e2c0c62c43ed91f21b8c5e78679100e2992139caaf0aa1093647c86e30cf107b62ca813d068e1aa41038ce911f60d0c1a2816f0106051459c807311e602640008081092e10642d58237029213bc6cc864d0c7a227c126813d11e60d141a1834711f6125c354820719d210646cc8595046e2e840f686770cfe1f043998a1f14a209cc1038acd1346040a139c78711f1093613988fb0832081c1e4867f03c61ccc50f867714a20fb44d4824c87db1e1c47c42738a0a348c32a884304e60e2e50f8a25155d09364d18cd083db2e8447d841914ce306c42f88f909a62a020f2c8f311de271c00088ef07d223cc3188bc5060905be1a388fb0d52081c4798145028e)) (q (ReplayFast.packedGroup 6 0x190c0f781e701fe17920f7c0631166282447b81e70f0e0b5c19c867f004e34fc155848d004607d420281ef13de2ccc37387530aca286c3e641f583ce190c3fa88d703ea166440241f583ce190c3fa8dd7020a08320f3c8fb086e079c321858d1166282403188f90476189401181f50b1a190c3fa88d71bae1dec0828ae283eb23dc6d586fd03de29e419c882d0c5507be1af8027055618942c68643004622cc5048063047600f41978dab0dfa0ab453c833903de18942c686431166234c2d3865d0c3a13bc42d8105073614ac56341ef8b1628ac1a582df01c208140bb831d02220cdc42d41e791f2163407fc437004e08ec312813d004603fc0d38027016a0dbc321803d0fea11c46eb88ef020a152c07287af16fe08cc16d87d911d20d5207fc17105da20b407f8a1911ed05c61558b14804f10dc01340459b46257a013c8f7008a10143c388fb05ae190c013858d00c612344598a09067219bc0b888fd07f62ab403085d31a7e36b438b841903ea32a410689b30d9e327a0b8c8870dc61c62013c8f702e2079c47d8045004e23bc2db897111f905c602288f711f616dc47e817112e2079e312804511f616dc47e813d0f0e0b5c2208901041a2714241847d098e34fc19c848d0cfe1cf460d86e707e105c602288fb0f0e0b5c47789df123a23bc419810b086201142db88fd0f0e10147148867041a0cb44f7810d046a1b9c6934143807a13d42a98116825713742da41138d12250a051c56d133a168204bc77b0df9012e56c8a4a808b012c47d80a311ee012c2cc88fb11f2190c02288f911f6025c02540459166105c50489b315ba13d4022843f11ee10f41fc8625054632ac0958a1f0cfe13ec0f381af0225011647d88b30c86105c56e84f5087e0cdc21e8599067e189427d80c9028638a42d480451496120c18e8d95101a201c30e40a391fa221445386f703dd025e47b809701461f6c2cc88f7012e105421e84490285028e21e83f90b32189427d882d12e218ac022812b02e1025e05180970b321d5c11d862500460fe419f844906fe38a437e89af0a2a081463442cf98d21452165c783147505c6686838e81ff1e3c1478a7901fd018e45989ce809723ec031804b0b19018e47e859b110a229c664404b91f208ec03188f70e2223ec0b882cb086e080c16282c719c2274c41681430c562e9402584b285970b2c21b8143905a18ac11d86430c4a00f40118e2914321bf453c814309f61894064882d047604f40d3829301fe063c49e836d06ce27820a1c8b302850b2e2a58557084a1eea0b8c23b0c8610dc416862b0c4a008c71486fd14f203fc71b854f028728246bb40ff8c5614941ff883e80c723ec3098505056220b40318597195215e2031c8f90e22141447b82b1059e0b2c47d86430286216c4598d5b063a273c50481f1116600fc41684fb0476008c06486fd0ada0ce44d8867f13fe2a4411083c300c605c407f461391fa166c44288a7199115e630a86131039141647d88f90af218b447c88f70e2223ec282843711f208ec38888fb0c8618940a1882d00462c9c71488b3007e1bf453c89cf141232a419c831d1522286c06c8cc50a56234c591462d91fa17c64698a3e8af316542cd8cc48a0b190c31285048a6f03140254505886e33d4011850511fa234c2bc839b0c391416101843708d62c9c714850914f2057218ec23b11f622cc3128437164e38a401186fd0c0229e42d5872b00c235e420c867f13661cdc56085f104961b2c4ba88311555050e47d86430d7e23e447d87110a6e190c312803d04760c7429684c70a0a255c0ff8205028610dc4f183f111a638a401180c9034e359c50c86fd0526074c1b389d514f2063c31645058a5a08ec01e8437027a187471480230192069c1f888d30c0209ec37e82931ace0a8471a8a79031e0d9c316431d91f223ec388853706be08ec321803d195223744ab81ff040a050c21b83f11c52008c06481a7143214141498287031e074c18e48dd995223e41af823b11f61c4429b8643007a10dc467813d1c52008c06481a707e2180413d829305420a340c7831c8d7f23f446985790736278a32cc341149518b619c89e10cfe196218ec62d11f6018431280c911f216c446984810c3a15ac5ce839b06fa1a1c18e8d7104ce19dc5a3462d9ace0d9c4f0855301d6155c31683048a6f190c31288ef021610c4419851d195214dc40e88d311fa2bec47e835f0476252415b82b911ee1afc0f884371c52237235fc23b086e1afc59388dc95f722cc504833911ee27fe654823b164e008c37e854291bb008c57d47118b1a1dec22288fb0c86235c3fa869f1bae041435445a182662fb22b6c1331a8d151601e8545024e0ad214bc0bf018620fa149c13d031907d621b839b11f622cc2c686430c4a008c1498247048a092414b80d9078607d418242978e2222d42b6824906760f1c25582971af22a842d0456d976a0c14477856d1b590a4e14988fa8f6b0ac45c6471183e21ed22b6caa113fd11ce3368710852707c420286251986008c0958a1911ba344414985ab08e62cd423e80d9183619fc340856d06711d5e47e88d30ead1fa650f87e8964f07c423c8d9e831b069c011818c962f21cc49e47f58b2e14b46eb446b840611aa388c7110f6d1fbe67b8cf90fde1fd4512447b840611ea58ac23b06be2eea588c67703b2) (ReplayFast.packedGroup 6 0x14cc3ea87d70b99019e0338c05156a35e21f2c0e301ca207206dc3f90825005e55a88fb116610644da8d79136219fc081824b1355003600688f711f238a44d288cb118620b403988fb0cf201a40c985e9116610640648a210f320f94602859515ba26cc27786cf089a174455a875f16fe287c06d86710d990036039800d027a23bc586813d034e23bc3f18164801b23e400b800d001e03842b288f6833320bc4e388fb08321e6403485cf16e2060c0d785d10de61bbc5bf83e901b606622e8c8fb08321e6425e844d0b21005e47b88f91c5214e400a80170aca23bc26d883301ca295a2b2ce2911de271c47d8679089a136c41988b308321e643b3868f0ec616440c18c050b2a18dc24c823707ea0ce42b28ad71631164647d88b3141e2b7229cc8ef09b623ec33c8833116601a41ef85cf09320cfc37985910dd614e45b845cd8c7a193448445bf91de20cc26188c306e91056640826908290ea63ae83a88b4f193c47d841918360ec42d38a4d1446213a2dbc20913d114e60d7864f11de23ec20c87990a7116d66a2837118cd16a65c988ee8ab3156c2f045398b4e2e0429c8519089911ce3ae8cfb08e6298470c41b9837217821d4c3a90ab114ce0a58a330a65169e61b8c088b1732fc36a858a88271bcc20945a1889a37e22cfc887188e16fa28bc3c51752145a29bc8110f91126633c83e9093104fe09f8536893320ec0cc84cb0772126219bc33711d516666058d6118c231d42238be1085625741e283a50712227467f8cef175238746418269117e23aa2cbc8eb0841162e4ae854e8a2f33bc28b45799572185a2acc38907490e0e1c18ab9038d105654b8c13087a309c4aa895d078a0e941c4889d19fe32fc5f08a39082a320c63a875b0b3d0b664a68a3912aa0b622a7c3c50a2f33fc28b83a48a77259424544c391de1c5426a84c30b9911f6200847c8a4f33fc1f38517913a0e22289c3d50749139666d844e89c7253451c84bf92aa2f844ae8cbf0917100467f847d874a22741ea442199161082239c91119f9115e2fd896288ab17ec678445196ba258a227cb5d19e1111e63d8c90887b31e44a8441598f23242005c00b125d100e0058928880334c44b443fb9a62246a1eacd310f090f166998968875334cc48d43899a661e1218dc3a3078909fe3c7876104fd0c5e28f847c85f7385420a42db8f3e0bea16bc43915d9045615a8114854f00346bd427d92da259a0e9c63911f906d60da81d2846b164c32d42318c622a52115c98911f1034632280d0842301bc2ac41f7847207da098c31502610796037822a81ff287447b406f87d61e2a036c4e511dd018e459806280d301bc03480ff0eee111416b88fb0dbe235c20286250b1a00fc1fd823500da37ec20081550f2e1e4460e40ff80d223ec01f83fb03ca01a403988f703e203fa0f2c82d1952138c33d406991f601a40368069040e23ec18e88f904762b3a036c03f087e300a034c06d11f60c7447c897100d1071e1c48b24832f211c293882082f308644d440ff852200fc47d831d0c8623ec07f8b0104fa1a04223406980e623ec037831d01fe106432188f704760a3c0368dab1c16113c2a78df700d105564138843104501a6034831d04760a3c01f858d1b562ec446b820f0ad60ccc422843d0cf20b6c297845707362dfc11887910ee104de5008ab282030c6c1084071803630f2036c06f11de147421e815500de23dc477851d185220bc26d88fb00da2334038406d903a05e4080819711de20bc18e851d0c46136c09b83170b6e224c036848b0b2e32942448472832f1e7c25f87b90a2e039a036c06d1b5501c6477882f063a147431184db026e0c5c2db88930a7606442e987fb0cea144c0cb8ca50e92100c15387d70ba2071c3bf8a0b09d629d4036c07100d9055647d831d11f238a447b41179c5e21f2037c8fb00de23dc38b8117113d01be2bc88fb11f223dc10183a90c86055447d88f911ee0ea43218419040615e42c6811711aa275c3cc844f1bee162c32d81e511de1a9c03783d482ab009c0aa845508a10ea6101828f0752220446a458b8c4614746ce8073145d15e647d889f11ae045c47b4451851e08ec517828308a20a9208bc8fb1c520c7208ac117022a13d43278adc8adb2284594456591de0efc4e844558f32153a11ac45504690bee17d87b28aaf006469a455380360dc22a7c44f1be114de0a7853287ab163447e823b0c4a10fc66f87f503ca14bc00083df099e0bb41ea4525828a031a282cb570be6236a022c04511f9137e39983a08967134c6da435587460d52245c13709150b6e46382da891f1ae455740bb912602ec4d889c0890719cc386447d90660e4c700447190e6257a224c599195110f646b8052884b10dc0618536882f25bc44b409f8586027a20acb97066623c21aac3a10952025219bc01b1a69024e50f85c0803702f405f8c448033006400d8092865b24e447e431d91fa166c2f8415591fa22a40aa431791de136c44981370b2a122a16fcc0b1ac222e444b406380c6123c11b42db8ef21c9216ccbe11a66212216bc8d70c4e20ac3ba424d9086209c4bd42358d662e7a119c4df1aad01b6687806d1b5508c6459841714761702106c36706a9068661e824d198208c416c889a826704cc0d041f5984626fc70941ef862e0cf20f3c3f90f7503fe21b858d11f6))))) (q (q (q (ReplayFast.packedGroup 6 0xabe26882ae8acb1a2c182451994de2a0c1fb87c08957215c4c2409197c230f404842af8a320aba0e5c081167212ac0e5426f967209bc0e5447d8ba611f433d45539952207a2a7c2c11671151e1018600852323441484539819207c401c808114fd006600c855288fb168c6d642e78f321a7c17386ef18fd0b9e3cc869f18fe1bcc56d426591de18a421b8db302b901c623e807105cd04b66058c1f11ee3204641826904ca1d6c09644f98d3a13e229accbf19fe38744764331805600ca0acc8b3076e0ef433d84ef02b1098e6408c8304c60b34133805906622e72299c2b110c9149e114833c898701ac20143fd845a0ff222ccc0b18261162260c1c914cd12f610184b884b319dc1d1870b04b112e603e82a30c01126660a8883134611f45c78d60881f103c2c0447d882e11f2245c4a50d2511f621e84bf048e15f451c44599ac2296c2b94453921610a2226c08d0e65104e03e8a28881b36044ed80eb0a8d0f4e53783d287fb00ac08043d395060f4a1fbca6f124504b60968d7312b50fd66f189a3045e2b821f9c95517c20f96673858a87c7359416c40919aba02421edc33902da103c21d8bbd0a990f6666d89130daa33ea1e9ca5b07b50efe66e84550daa115c24543b997c20dee5d4835a86eb2ea467786d50a75061648287f703090d6e66d845506b611f41b9c6d519fd0d6e36a8450863712841d0431780fe0204687430383f6367a173c43d18b2091c25f8c61147230f400c83708523325c25f428992ca0b9a123cc6d087a31d422384be833323f44558198848b23f44558c5e83331b8c1f9419385420dca039cb930cda2b4a002c00511fa2214039891511ee23ec45384c110e100260d2800880db23bc318806c832318c408741898dee1bd46548ada830f04e403d4185975233bc29d417391fa1bc4468816082972f4447e412b88a2336c1e284550a4d04a665f8d070a9d03661b0840d15aa263c0b940cb8c9e37da048ccbf19fe22744a78ba912aa336c22b8ceb0b5d023e3cc8c2e811b1e6436f8740800f18f400340858c9a1e6c457406995aa26c202dc57907d50036683889c800b01a400681a7027a2dc40648069000a00340d3813d01ca016c47788330d3e0f9446588fb0f32038406e819100e612ac2e787e307e216fc5ef810b0d3e23ec36f87991066174c5f185a1077226e452e405b80d2038406e800d027a23dc03984ab143202442e74017983e321a006c069001a032447b805b11f600142e98069001a064c0648a21116610643cc86df0332005c2c8405b80b6032c1228dd080b701a400681930192288447d88b30832001447b89fb00e6358c06586fd180a16546c885ab0cd219fc6bc8a33144619d436040178c9e291a006c8fb000a003447789c70492091412386eb00e606444598419002e23ec47789c70492091420c859507be0cec1e98be2802f2d240c284f513ce23bc41985d317c60fa419d83b90a6a04ac255400d91de271c41988fb000a174c0c888f7001a038c02d80170f321b7c69487730dd21a7c226866917c60fa442683c900e604a406c83170ba226e4602401780d2003407188f7000a23bc0c8805b056220cc47d88b3083238a404280730406277413d86fd0512237c18185ab05420d6c3298237002e023c0a38145000a19a41e480e311ee23bc0c8805b138e20cc47d85d31166106431b808d17ba2fac33b845917c612245ef83fd07ee12e440a880f103222442d284c2811f2dc43e6834b0b4e205469e401791f619a433f80e3138e20cc4598419030e30146048add1af2288c0a585eb0f8a1efc1df8a1506f60f6440a8bdf06ea21bc46c400d91de271c41988fb000a174c4598419002e00343cc86df0dd21a7c1f183e9103a01cc2d088c311961cfc2618189046d003647b806900e6286414888f700e628640028a1b001a023c5ee42918122173a0c4c5950309005e47789c7106623ec00285d31166106403480e5002e1b7c374869f0c0a2f8c42685a1091a01cc06c8237137216542e7401780d203844a0800511ee01cc50c800d01220622006c8fb00e6286414886fd11de271c4198191116610642ca814707be364450d8237130616ac33481e30cee1164244869a800b00144b88069000a03246b1800d11ee01a447c8e29105a001451088fb0192064c20c88b301b606642ca80170c9e291a147ccff0eb9005e47d84190f32005a006c8f9047600144b88069000a03240068d628333114c2268179980a011e2778adc801b001447d8c5311ee22cc20c88f9051e01a40a380c911f201cc50d80cb1ba22b14006898302f10036034814711f20d7c06480731436032c6e88ac5130607540e688e50436011c4c78114800b01a4002813d124a069c00688f711f238a45b880e500a5036e47d86ef0979019e1af8d96800b01cc00688f711f238a434f88ef10660f940cc88fb083222cc2ca823700d2051c0a288ef106623dc47c8e290d3e271c00687990cf22b2c226806711f2003447d88f71c5223bc4e3800506760b5a002c8f906be003447d88f71c521e6434f88ef138e19e411d8833159610644598595046e051c0a289830a72075448f80db126212641f485a1041230146bc887703c62b0400240678c56019c47788330c5638a43cc869f138e19e4226823b0c66136c20c863709321bcc1fa831b051e1e4c19c82db0d1e) (q (ReplayFast.packedGroup 6 0x2ce433b82c080a70ab40638b38809323cc02a8165009200d46c18a5b15062e0c6838c5911f2302c537870314be03240d3838300f62d043fe8b6700fe020418b83af169602240478cd710be17fc36a805311ea0bec64b8b0901560fdc1668113152e0252024c03511f208ec5c18c0b16ae29bc38188f30be6002c2ae805502ca341c62c812b14be03245418a5b07061ff44dd808910be17fc0c088f300aa059419788f3006a015420c80c90092060c45988f10f8e2b720c0cce70daa314c0298c1f1612325c1fb8d551b6e2a5c0c08317103601820c0ccd718da12ea0b2c93311dd012606488f911e608ec4ac835f02560d641768419105a10ec265881d052e18ac654873307f201241d0412b835e254c03e80c91516059202ac03500aa069c072882d11f223cc11d818b189a18dc21d8317025600d4072895300aa313421d88f900fe020404788f3062e20b4315811918b200d45c18c0b14de1c0c07289531506296c1c187fd0806157402a81a716822d9c044885f0bfe2d2c0c58a5f11f2313403f8081011e1b54673831719ae10ec31b8d0711e62c2439383f702262a5c0c0869f192e307c63684ba830322cc416862b0daa335c6838abb0ad60ccc4c88845059a025464b877b0f32389c4ea876f13da0ce4444888f1aae1aac5558545041504ae477810b09b6033c0e785f90f1e1e343c18abb0ad6211460b83a107460ffc16d87d70afe26c208cc54b0a922e9439c409599ce31b416c408f9332146a02ac0351706302c5ab8a6f0e0623cc2f9800b0aba03946838c5911f2296c11d895315060e0c3fe89bb0112217c2ff8c5316120fdc02a86551b6e304c54b85b5023223e462c80351706302c5ab8a6f0e0623cc2f9800b0aba296c072895315060e0c3fe89bb0112217c2ff8c5316120fdc32a8db7152e16d46098055116608ec20c882d1a0e297c04a88b315062d5c5c18c5911f229bc31b85311036062c57a83170c9e226c66b8add1ac213a4630808f088e0fca04ac06108760c5c66b862b012a0fdc5418a5b0be62d5c5c18a6f11762d043e040959ac23184223840907ca2f8464b877b0d3e389c04289d50ad627b419c8889111e025411b411991de2bcc1738c97019e025c18b8cd712aa307c1f28c2717c206846308446819f0f0454f868b013f0fe41f440958b7235c2030cc5918162e0c537870314b62a0c1c187fd137602244798b0907ee19546db8a97182622cc36a8ce716ae17cc005855d10be17fc20c882d1a0e025c0c18b4115ba146427784e911763584630844700c210e421987e1192e32a433589e513e62bd44828d7d0b31018636a8ce7105a341c60589d5155e307c6228905067234d4338890b0a2e325c42988ac80ab23cc47c8c53161208ec4ac82ed06be015462c8c0b006a2e0c537870314b603944a98a8307061ff44dd808911e623e45a08b4b1b6e2a5c609823b12b20d641af82ed065e2d5c2f9800b0aba217c2ff8419105a341c28c88bb1ac2318436a88b3052e18ac399804900c2111c11d895906be335c21d83a107fe046463680031c4e31d464b8be102563204166824f013e153a030c93f030606c456e84ef0f861f1c0818abb030219ac3f085a680ab23bc0858d190a3e0fe445b8bb2809322cc31b881b031610ec32781b113f2126c56e81430b561f1c19189211575001e20c882d13aa2abc0328b2113861fb42ef87f3038622c45558007121100d647d88f30bb623cc01a852f0a5a166c4428b1e806b23e411d88f30c4a00d4477810b07821474419881d0d3a32a458783f900460a02022c05506aa012201ac8f30bb6186421b830b11f223cc0678035105a065c1b788f8806b009c02280cf0c3210dc41685e511f208ec151803b036600d4254807d012a33a402a820f0786292a022c60f052627e40ca823b0c3211e450c8287012e1c940d38061086e20b40cb82a5036a38343008abb02aa08141998c17155601141be815f144d0f0e0578780806b06cc296862507420e8c1fc839b189200043c080af1206012401a436f86de0cbc11d81a708f215dc2fa819307862862185c8f30bb623cc2c685d9105a23e411d830b0a5e14b447c823b11e622b4459858d168a06bc67484f515c90c2e21b86430832019423c8097155e1c944598061136626c46bc8a3b0c5619fc421830b12b21f421e1c28718e10a0604b846e806b292c1d083f9060a000417f8281006a1e3c1e184748bcb14bc351881c85f3242c4b041698dba0be40b444479b42111a2dacc6d087904ae4a78ba912aa04aa2d3ce0d14320a941918142866f16d419b8e1c89a331d42238be10daa339c21e895512ba302c268854d136e23aa1f9cc9707e5153636a8ce7197e33fc4a78ba912aa115c2d3422b91f2183411544f1811232bc20a885f07e912ee20a8e1f05b110566058a97082a0b6210fc4bb108e13c43b28aa716d5023e20c843b105a1dec34f827704e21e64047897d0b46153419c8333007a19c410f86d30d95030605f80c1156a1ce42d58133078e32cc33586590609028e05f80c101461ce22e8c203119e16fe394847a8b5f296c5418a6f16960e0a2d3ca6d19b60e7a2d1c79913d5168648286d906f1166648585168b1723dc2bec479012d15e616282c705fa2ce42844535887a166228bcbe1129e10ac4ae8516873f339c36a839e89a331d42238dc30a69) (ReplayFast.packedGroup 6 0x19d401a8d070e96227c02e867511261e1c20284410cae123438c8d13091101765c180c91b6e254c6098ddf11060b7c4d18d6100ba08ec4ac835f04a6095469c8a19058213742c48b3880bb339c36a8c6d1706325c51c851718ea318c5a083d2806b0ef409a84748043008401a805d013e23e447d88f30902050435680cc81a3311c1c687e0819b035c0d181ab047628d403f80810e5a02bc2e8409f91e623e401a802100ba08ec1c085c3105a027c3158141019e03340d58cb1146a068c03f8081156e1cb41b388fb0ba20464612409f960e034422486fa80bb027c02e86ad11f5017601a820311f208ec46788fb006a0084067809f11f208ec479837f00ba22140d5812b105a109423c809704e504ae51a8af100fe020439684f3015e2fc4477812b02c902be1ac820c80bb0ca411d88f3096e0ac4235836d06ce23bc0858ca9034e038c2798309031a2bc402e805f007a046c25a80af060a00046e5418d8afa099204fc0350042033c47c85c304760e04479882d0c5606343bd8e27013e109447d8027067203cc26382d6831b08ec2e180cf036a23cc47d823b0406233c07180cf0b86063404b819708f2068a0c6c0e3034e06ac1c0882d0c562abc04f8425004e063441f8339136203cc0ca818f127a38dc263810306ce19ac5ce8305007237020dac8f3105a18ac477809102ca18c426d8579069638dc1c28297020e0fa2067c43b086e28d204fca3515e201fc040863717ee275457e4095877a281c4ec86c8804323cc0108c5311f5024647780cf02c9008604f88fb0d5a027c47988fb06fe22ac2c9888510f21bd40c48c59181623cc53787031612016c3fe89bb11f208ec01a820319d20fdc52d8a830caa141404f88fb06fe164c455888510f21bd40c08b831b6e2a5c60980750652038c41685b10be62d5c005893510be17fc4678c97083231b42358b3119ae002467386d5149e18ac60f8733184e0244010811f022a00f40da843b0fc2025426541b588322c6424f85ab0f3a193c6598bcd01b22abc4e1419b8b561d3a0c4c8ef07d20592004c0e3040608ec15d8ad1060e0c4450b825706b200244834141864e23ba051c9ed162e2daa04fc03511f2027c47d88f318a600d447c85c3105a23ec11d88f30832050457a863109b6028c3bd869f08721f9c2a180cf153e1ccc11881c30f6624f42dc8873046d028e47988f9006a03342e180a31662271c0cb8a9f03b606220a0c8f3006a23e42e1882d11f610640a0877b0d3e10e4713862b010a22cc50f8d9905ae0edc362847509421ccc4f68d57111e0b2460b414191e6296c62c8c0b0be629bc3818b5700162c2402d87fd137624d452f86671aaa141442f85ff16c200d406688fb11f2170c66b82030476325c67488cf1506228c4528c13152e16d44aa80a317062cc444d8d6118c2111c5f0814119ce1b5465f845106e60ea41cf8cdb05f22d041e9409f8b8623cc47784db02ca08ec067857906961d4c1c2809f1a31065e11d8203119e1e3c2bc82bd06960d642df4189878218c441689e5019e2a7c36287e10fa620941ff89d908ea21144f6888f182d06061cd85da8283256415d839906ba0d241838a16814723e411d88f3006a080c67485c3105a189421b858d0bb610943218479103220442a380970b56028c6ca82ed153a2aca01ac03511f5041e1fc8dc8818f32a41fc8a9e81232bac6ec8a39012102a619c83ff0a29012666282b904760c5c04b833f07f2019c52582ce806b23cc02480a9009223cc1bf818918b200d45c18c0b14de1c0c4798049018e041c584805b0ffa100c2ae80e512a62a0c52d83f70caa2384044885f0bfe1ab464b837f034e23e40a08d0714be1c9c5a0811318262a5c0c080e5034e062c0ca8c4d010201fc47c823b1542260c4c08a7714960db446781250236057a0c0ccd7149e2bac6ec888518b2302c5db86f5183e0fa46138af5187a15cc0c0418991de042c0c4870707d102a6054837f1952132a0c0cc611a6a111c4858be10a99041e291837f020d05060b8823b110a20b40728c4d034e0cbc03f808100aa062c0c9899906fe1ab4535810706ba0d64574810511de04ae2d4866b07d1041611d812501da233c0a08a4a818f00d44798049110a2e0c6838c59181629bc3818b570be608d45db800b192e1bd437b855d07220fa458488ef15ea0e540728a5f0cce1ff44dd89531aaa02246ef8db710be304c54b85ff1ac216d4630844717c210ac0638ce70daa257408280c7006a012447c823b11e622145db86f50dee03944a98095010201fc4c1812b040e1a8c4068ca91a460d041e489a9167104ae20c88ab0b2610ec62c8c0b170629bc3818885176e1bd437b839107d20e543fe89bb011223bc52f8b0915ea199c6aa8db7152e2d5c6ef8c131ac2318422385f30016157442f85ff0b6a08d464b8be1085616c46838abb0ad60ccc422812b007a0e742e08bc10ada17ac1c5412b99ce10ec20c8a5f1706325c62c8c0b178e0de46368c75175233bc144890f11d62d041e9410599ae32fc67f8a6d073e336c17c8b4107a5031e01a804911f208ec4798885176e1bd437b80e512a6025421d841907d223bc2c985b1105a014c02a87bd0a5632a457b856b0e66041455d8b19178e1f1c42287950ada242204ac0e511e6164c41680971036060c18f88bd03360eaa02ac34119a2))) (q (q (ReplayFast.packedGroup 6 0x17662c8a96809320b4449805c803f2f5412c8a9e803b22cc3388bc110a613bc45640078092001c4778833078223cc318810b11ee04d447c823b003a331418b895f056e2c3404b89c910e606ec19f83ab195237bc54f81c90cc21cec2b38684803b23cc003804911ee04d447c8c6d11f631645c18c0b14de1c0c57983eb0ffa100c2ae88ef183e341c66b814102ca046458480e50ef60a244a98c9719ce2a0c36a8a5b00de2384044885f195e17fc20a841f003a007c5318c5b04ed012600388f7009208ec0738317012e046604888f281cf2e0c6058a6f0e06001c57983eb0ffa100c2ae88f30a1e022442f88f7026a31642ff804904762d5c4778c1f1a0e335c0a0816509b62c2407289531506296c048806f0ef636dc64b8c13152e309c2da81a112aa31842238be107ca256417683851a320fe40c44049800e23cc477850d11f1011e14681950631001e01088f300921d9c064814d008e001c18b8540800f011c4798021009220b43bd876d0ed6281c0038061905a18ac3b3814d0476032446588c30eda1dec03d8aef04da18dc4ea89ed13620ce44c38c071112040c16d8873074611bc6b886b7049a06b414d40478192254c479802100921d9c0a6823b105a1dec3b6876b140e001c06488f701ce257c18b88730306206c10f88fb008e0182073c8f300420124416877b0eda1dac50388cb1186001c3158a1f11f622cc20c8d99115a0edc23a86c50e66128460b84e9052a2daa024c0e70092046418b893f034d04660248d83192e001c36a882d19ce341c01088f319ae18ac47d818f18b231b408c8d8314b62a0c60f88f71706302c53787031612073c52f838307ee2d043fe8b67075e044c278427786e237641f14119974a1ccc42380c900f62bbc21d863702320e846b783ff07f20ce46548aaf079613b43c6878305ee18fc2d689a0809301244798c5311f5012647980e70476001c41688f70192254c47d88b3083209dc18b80970306206c56e8061009213a427785d3075509de06489531816341c0038ce70daa2d5c47985f314be2c2460f8b83039e36dc6098c2711ee29bc381800b0aba016c3fe8b6110722ddc42f888307ea09dc47d8c9719ae31b425d427796ae226416f8c591bbe143457a40e791e6227c47d400791e60a0400380c90512314c47d400791e600841438767029a23dc064828912a6039c21c877b0ed6230c713882d04760bb447d8765065e001c040807f04ee09c44cc8aa3085a1d8c1e4821d007a0a5c1ed400791e6206c0c189d5000e17b45594293876e11d2143c1cf1612032452f8c971816307c5c18a6f0e06016c3fe88e1011232bc201855d10be254c52d83f711ee008447980e7105a0a0411d82ed16821a244a183f511f60a245ab85f30832146445d82870d461a7440988071a5618ac45984cb041a1eec3f0883f07f2171c55786370d5e062c3d685bb18110a2628d84690a810a1e6058c1319ae307c56f82df0b6a255463688fb19ae341c605805d18b231842238c7517c21b5414b8451078a0e941c4889d19fe113c66d82f9175234d400d890480bb1e1c33a8bff13ea34e45c582d1076e098402e4281913e23ea139c7870c1a2d8c4fa848c81a30e8421a80d083eb0e9c0fa426591f21e1c30341bd8c6e23e420287870c1a221c30481bc84af05c447c84050f0e183428688ef15de18dc13e851484ab069c47c84050f0e1834443850d090e23bc3998d6d15dd094e2c988a912f229ca127c03d02d908ae6808a6c841b12841ff89b50c9e060c6e9818a84172bd417241db91f210141154021804223da0e7ca6f0e062c2402d8b411695065e5a0868881cf0aac662889f11f5027e2d78a3680bb19d444984d309b20f4419c4021804223cc02e84410c4a1e1c04f88ef078212bc47783c1021620cc27c8304813f065c02e802111e6027c47d81cf04760fc447d85d3088218943c384050e9a10945b680e6839f1e1c2028c51036b174c22086250f0e10143a68425157e039a04fc1b50406027a0dac44111f6122426385d30dca0e6c6528bbf1bc2210c42288fb0c4a1e1c20284370e9a10944f189011ae20ce423f84850cfe12c20cbc02111e60174220862511f619d44498787080a20b42e983ed02062c0c3728dd480bb0084479805d0a1a23ba02ec8fb004223cc0cb805d080a174c2cf84350c122bba0d5c675105a05243c388930cea20b44fb8dbf026d065e01088f300ba23ec0c7889f062e24fc0d3418f8cea224c3c38405105a174c31587ad0f56134c52983bd076e0f444f6418d91e61434477413591e61434477412b81ca254a02ec8f300420174443860d1591027e06b830d1a0a2512023c8b30832032430184050b9e060c304804717c5017602e80210f0e23cc202869f13ee10e447d86df113e10fc01a862117d208ec1af848d0e461c844ac86aa80bb0084479805d013e23ec44f86030b8600d633a88930f0e101441680350f5a2804269848d19521c645ff83b70911027e1018675112610ec47d889f0476170c3008a190b56094c1a78433086a10644398c1b105a1a046dd405d91e6017462988fa80bb017447d843b11e6008444987870ba6027c3f0809109a6163c064855480bb017447d409f807e2c3a02ecc0b16ae29bc38188f30be6002c584805b0ffa26ec49a802113be23bc52f8af50cce3554282885f0f0e) (ReplayFast.packedGroup 6 0x28c47788f3003e143447c823b11f602bc1af810b06fe32a441983c10c62218c434807b0876020403f816313061ccc1d08e3307fe075458883391b961cbc09f40af86fe07a2051c8f70192007c010800711a223cc43180a3015e03ac47d837f10d2045a057c1a300f6069c5778aa104aa095c040807f032a090c6e58a4b130626040ea88cf1352078c057836d024a241c5ce811b062a0c8410a84f5067a0bbc3e540a391ee03244798021000e21a447d837f014603ac38381090169045e3838391016904261bf88131c560e42051cc6d11e60084003886911f6007c4688cb906fe06ac62c81db19ae296c5418c971a0e2e0c6058a6f0e062c240e78a5f00f6069c577838307ee020403f872716821ff46ec8aeb075e2d9c089808918262a5c42f8883134628e45f08109032a069c1978193014504262a6810598ea318461e8c1f184d02d63528304814708ec05a8999023602bc082401f8042001c00f886b063d027e4778c23107615c200fc0a30042205447b80070042234404f80a3003e12f40c688f881cf281c19c409f803e028c010800711e6035c495863711f623dc435886910ba234446484bd037501b636286c30d9e19ac6e7404199b6244c1ec822a803f23cc010800710d2279c051886310d616c43ff8817102a234446488fb003e23ec20c80070042234405188150ffe218c435886910ba23cc06b819f022e23dc11d8203119e01b41de84a3008223cc010800710ba21ac43180a301ae067c40a809e808311d43c3878f19662f242d58b7514ce2c642c0864f079200f40998b5b0ac219dc084811f008101b6016846a803f23bc08581e900da18c41e0850d02c623e4399823b06be06b431e801f0f1e087c71983a116220ffc3d040a391e6028c07388fb014623bc41983c111e618c4010800710c621ac20c814f0aea15620a7c8f3000e0084051886913ce07a4477850d11f20d7c468823b021632a447d841910660f0431888c90b62218c43581ad0c7a007c3c781630e66087c1d08e3307fe075458883390d9e04fc0a7802f0bc21374036858709ea039462a421f8876286447b416384a2058c342401f8a1a23e46548833078218c45ea86c5003e02a41d586d91c5e072434241ad8a1a23e420c83c10c62178c36782d10d8a2c440d6878f0e6638cc21d8bf483d323bc508866b0311028e051807d127e06ba0d0c82d034106ee2d888f904fa0994202878715ce102c53e85eb11b220a45094131864204c20d6c24b03d21a1208bc41911f210143c380d113e22cfc24987a30bc1034647c8787080a10ec4bf881b04fa11b2051c0c911e6001c010886913ce034447d80a31026132c65440a391e60084003885d10d6218c0cf831f0832076c11d835f105a21a44f388c90b6223dc04f81ad0f1e25b43c180a300fe06ec25180c10c9e18f40c585ad0c6e0e84719825b16221b3c36c8116837706ec19c419f941a193c0cf41bb8ce22a14168409f8042001c435831f105a232447985b110ba10ec04f8183085e1d1a0d6ca07067226c43388a910cfa12cc3db41a193e61b143d481198d9e1a32068c0d100fa24fc0d740d1819223cc010800710d223ec4f381ab18b2296c541882d19ae234464b8d071706302c2f98a6f0e062d5c005855d10d60c7c0d08021000e21ac47d831f11e621a44f3882d10c6217406886371036062c21d864f0e8e28242dd8521137e31bc47b866b0e72015410940d191e60084003886913ce076c11d80d10f1e04640d6882d1952306402a88f6835b04ac010800710d623ec18f8c4511e60464636886913ce06ac62c841914b62a0c46881db047620b466b8c971192341c5c18c0b0be629bc3818b570016157442e80a311ee01fc01680c10c9e192431e8b09039e1fbc5a08383065e14646db8b6100d62d9c42a8c1f07c222ec6098a9715d624ec6578d611a6a268c2da8a3918c20be4475895517c2336c22b890f08aa0f646ac40d18042001c435831f11e621a44f3882d10ba06b44798021000e21a447d89e7119216c4431886b10ba10ec0c18a430e8e282436780d11026132c65441ad93aa2abc19c8ab30ce205220d0cce7081a1c1c36a820d0aa22c240e78c4514be0e0c6db8b61183e1ff4609883916ee24ec65789a30956309c2da8c3d12aa31844ae844717c232fc67f8a6d073e336c17c8d3511362bd415783e9176a32a43f083b282570ffc18d402d93860ce4338802c82331e3c0ed823b105a23242d8886b10ba10ec60c809e81a320b46a38b208147025c47b409f92fe117c23180d10b9619ac004c6cf05a1001e0048007004223cc40b816480c3202c0514009800e002423588f68013001c01088f311f6227c04f845b001210e47138060813f002447d88f3087e106433c88b30872389c3bd882d0d3e18ac50f8d99060a0edc23a86c50942129c399883f1aae06b4444888f0592173456e4009800e002447988fb113e12f447b4009800e23dc1018009056227a2004ccd7000e23dc1018c1f0042205452d8a83192e035c5c188f3181629bc3818b3107061ff4201855d0232033411d88fb18da2d045ab850f119e012404f85f30112002462c8db710be339c54b85ff0daa314c2da8b0912aa14644ae88bb15be31842238c7517c232fc67f83a9073e336c17c8557066d0466479889f11f5039e0b2812a81530f0431885430151)) (q (ReplayFast.packedGroup 6 0x23dc47d8a5b1506001c47e888502961bdc0f480750df231b45c18c0b16ae29bc38185f30016157464b8cd7161202f41c18a5f07ee025c3fe865502a2143c2828db719ce01dc42f86d5093103ce0758bd881c3221447781e90c6227341fc84331b91011600388fb11fa0dfc02280e10d3a32a41c886a481c3001c47e88fb06fe011407580dd822e35bc291852a815f001c47e81e9110a069c577893f0c6e10ec068407191fa22140a586f517b1011647b8b83181629bc3818b0900b61ff4201855d00e2069c47d8d07000e23f42d88c97110a335c2c9814b17a628fc37b8c59119207a465c8a5f15de24fc39383f70c6e2d0421d8aeb1aaa043c5b381130112304c54b885f1106268c2da8955015e031c63680c10089034e65c81a901ca0592068c82d13aa36cc59083391952134c4df40af815e36cc4098b2080e323ec00388fd110a052c37a86f700e203ac5ec407191ee325c66b800711fa23ec5e98c591706302c2f98a6f0e062d5c005855d1612016c3fe850f110a052c37b81e914be03244a983f71aaa141442f85ff1b6e2a5c2da89551826220c37c88ab0b26341c05e8097087631b406380cd0182339c60f86d5184e01c2066c3ff094228243a283a0818f20b435781488183311419788fd110a052c37c809700fe10ec37b81e90192254c20c8bd318b220b464b8cd7005a307c0608c270c9e30f442a8c6115d6111c63a83b8817b325c66b800711fa2f4c62c8b83181617cc537870316ae002c2ae8b0900b61ff4287888502961bdc0f48a5f0192254c1fb8d550a0a217c2ff8db7152e16d44aa8c131156164c05e83ff0942282432781831ad6062a05ec00717a631645ab8cd71816311460f8c27187a31842238be106b60be469a807787ee17cc5c188bb16821b6a030ccbb077d01761de8aaf0d161f82022c82d11fa221460580210c5628e4370805c8043335c47e8ce70daa0a4200fc88511f2053420287871a721bb42698ca90a522ffa003c00711e60084022806111a6331447c801f11f6034c0da4061803e01840228007004223cc15588fb108e139c4d081c31326211c01386450ac50186022801f11e6001c010806101a6234c662807711f101864798021000e007c02282ab004e03cc47d889f04760fc403088f711a6257c21882330199028e2c685ed09d215ea03bc1b511f50186263858d0cbd011647988fb113e08ec00f8007004201dc479801f008a0aec01088fb113e08ec06180bf00c213a203bc0c3017e234c1a5875313d901160038437105a001c01088cd118a007c47988fb113e08ec26c80c3017e18943ed84c713da1ec444482ed0cd6009c079830507f21ac40aa8d70803f001c01088d3000e011400f85c311f20ac42de88f6809702f40628cca808b23dc00f820300421ffc00388f30c4a10dc21284790a1236cc3158338803f23dc003847911e6028c003802111a6007c11d804b069a009c212807712be0d9c1b68873198a0ae447d88cd118a235c3128097143236cc19c867f06ee031c02280d10c8a262c24589f881a30ddc33f802710e6233446283230c2203240d389f9023612943498220808b0a8c0d9803b008a303a063c6251b6623bc08580c702b903360ad815f0192046a03bc0070c360082025c8f711e60084003801f014610dc47d823b119a231446b804b11e6008400380a3086e08ec17688cd118a264c3128425015e11e404b404b905a18ac31284250e660ce41d08aaf07460fe43c78783012e20b431584fb004e03cc02587390c7616b408182db0cd628b2025c1b3125a01dc025820e815f20b46d98ab30672270c40389bf0fd61fc426981e71ae1028e003802111f623cc05180070c360082051c8c5119a23e420287870c4a345c24689010e660ddc2b78b330cfe19bc349870f0da21a6200fc007003e0d4401088f311a6028c662835f04760aac15c85f510e623dc04b858d0c22009c07988fb0c36235c31282a51c1a1804525833f015e23ec30888cd118a16346d6841906ee0c1471c866512e9028e01080070c22186c00f88f311a623e43c389010c4a101468b80a30ea6222c47c878711e6001c31284051a2e240459a858d0042233446288d3084a1ccc6b8866f12ea201c47d89ef0dce25640ac40a391f21e1c202858d0146287c19c816702ae1c4c2f1824908e1028e47c8787080a121c59989a711f5007e00f882d0042001c30d861111e6163446986250ea6224c47c823b0bea21cc315858b015d007e47980070042186c00f823b11f6008c05140af9b6635e2051c8cd118a1064051809711ed028e212801f105a18946d98ab30672270c70684fd0fd61fc42d58b1c803f189447c84050f0e2e2c48084eb1a2e140a003c0a30042001c435885d11e6033406488f30042001c42e886b003e028c057886301a205c411d807b15de2a84040807f167218dc0ce8983151206fc3e588f71496078a068c0a3017e23cc0108007003e21a406881bd15dd033647786310782135441985750d1902d6072853c815f030c05f84d9105a31bc0fa40a38042028c47980af102e0592057c8f70146007c01088f3000e076c46880cc814723dc05180b501ca23cc003802111f602bc4318869026a038406e88f906be090c4778833078218c4085837f1952042404b843b167207540b1844a821323bc41986310e7602a205ac0070042) (ReplayFast.packedGroup 6 0x335c14b8c6d0225022e47d88fd11e60dfc04580eb00e1022e47e88f3110a001c2ca8203026a0fbc40b881511f20dfc15480e5105a022c18f8ab10df21bd431584cb0e661f84182813f076e010c04b84748243251c5468a488117080c1548329128e2ba4696813902762a3406f812117f608f40f080cf0ba2233c33b808b06d2329c17482e0827f22a419484190dea14ac3f0833b13960ecc54d803d13da17bc2e0413591e6059447e8885000e165440b83ef11f504ce5848a5b0a3104b633886988017128c58c400791f623cc003831d0015045e47e88d30bb614b4297861e81e700f455e40f199060b34575871f1bda0bca005c00b11e5033e11c8200806b29bc1f58b4b16c2324c381806b16ce02246058c131106130c2ae885f1346105c2da8c1f11fa2a0c1e98a5b18c6111c5f0842b006a0dd43a58c5918da1f7406e4035981629bc485890d18b21754622401998ea335c06780351a6a00645d440cd983e23dc6058375019a32046418269117e0be2076ccdb06e633ac1fd83a508e60f52070c6a309690376630844718ea2f8421580cd06ea04b417c4035888e00d2069cbe108560336677853a8017001c47e88fb0d5a002a057c4391c4e1dec34f80a880f70ccc2a2400b800e23ec47e80bd11ee2e0c5378b0901ca254c52d83f7150602bc0d3818b0c6e01ec21d800711fa23ec1bf807f0102227c0058c9718da02cc0c48a5f0e4e2a6c02981251a0e033460f80c0819b23f445388508183302c537870300b61ff4201855d14b60fdc541865511c2022442f8c131106268c47e8c270b2623f44648ce7016604ac1bf85b1110a302c57c8c59152e16d406084d9033a1f6c34689a10bfa17dc4048843155628941498a3c818331145758c3d018102ce37a8706815f23dc00388fd11f6164c44288ab10e231b46058b8314de1c0c584805b01ca254c52d83f7150619546db8c13048a31645ab80af016622e2057c0e5000e23f437b86f503122cc444f800b008e20b45c18c0b14de1c0c584805b0ffa100c2ae850f0112217c2ff895314b60fdc54186551b6e2a5c2da841900ea1be42c98c9704a608346228c3d18c2111c63a8be1085602bc21d805319ce0dd40c28c830006128c38d849b093a193c01e8262815f001c47e82530b26206c0c186fd015d03066308a3918ea2f842158374816717cc5c18a6f11762d043e040af9b360eaa00fc2ad0165005e41681a11795002e00388fd00161ab447d400b800e23f447d80bd11ee2e0c6058a6f0e06002c0698a8314b60e0c3fe84030aba2c241fb865511c2022442f80e500f6020421d81a70316001c47e801711f6227c00f87d90daa293c673837f110a335c3de873303d2063c0578c590bfe0304101847b065203c407b8c6d06c608f415a81131966086c03a88e510e20f3c54040c1981629bc00580d314b62c241fb8a83000e23f400b88fb06fe07a452f812518262e0c38183830ffa100c2ae865511c2022442f818f18b217fc54b8a4f01ca069c0c5863700f610ec0958c450daa339c64b8cd71a0e091c3fc8c60817b0dfc07581170dea02f4295409f86fe03ac060401791ee005c0a0800711fa002c47d837f113e007c44280dd01ae20b407580e1013e0332070c0dd001628d2066c081047a2ce400080cd0401037600b800711fa23ec1bf80eb018103360b783048183037434e8ca9017b0e44352403597c20d6a00bc8f7192e335c47d801f0016034c072807b034e062c00388fd06fe10ec01a8c591706302c53787031506296c1c187fd0806157458483f70caa2384044885f0bfe07a452f8125152e16d44aa8c13002e341c31b812b110a04cc06880c718da030204fc341161613745614017910a069c072807b15e221ec31b8017064a03dc07683010b062e2200bc8ef01c20f0426a809e8017001c47e88fb0b2622ac44288710dee1bd407988f701ca2e0c60585f314de1c0c5ab800b0aba2c2402d87fd0a1e022442f800711fa164c442882d11f60fbc12288ab0296316403a86f712a617fc0f48a8307ee297c52d84190caa36dc60981350b6a030c00b8c9719ae001c47e8b83181617cc537870316ae002c2ae8b0900b61ff4287808910be164c47d824518b217fc442814b0dee07a452f80e512a62a0c52d83f70caa36dc09a85b512aa304c03a86f9115602f404b80c70876033463680c0802f00841068447188a005a061c0bf018617b40dc89c281cb03940648164826b1c0c584805b0ffa143c0448c0b1826220c5ab8a9705be316444d835715e9007e00388fd149e007a099c007149e23f2092c1c71aaa2e0c4a1841f15e6297c0cb4113834e325c5c18a5f0e4e2d040898aeb152e138a084c8fd114e22142c9841910e21be414185ab09362c64326863d078e16b46de852a819f335c631844718ea2f841ad80779752387c17c404584f2180437c814c803f23dc00388fd003e23ec1bf804505fa0bd403b80eb022e1bd42958391188e35fa03bc00711fa034c1bf80e114b62a0c64b888519ae2e0c6058a6f0e062c245788a35034e0e0c52f80cf02a20fdc31b87270ffa00d45a08ce70caa04ac5758c5916ce0ebc08986d5114e31b40448c13152e217c44189a30b6a28e425f807502c21c1c438881702d6311a00fc04505fa0bd400388fd003e01dc25e88f680ef001c47e88fb110a052c37b86f501e6)))) (q (q (q (ReplayFast.packedGroup 6 0x341c62c8c0b0876010c0408aaf120a0dd45d48ce7077e2b3448782ff11d60d041e9803715e900c602285ab019a339c62c8c0b11e6296c5378b0907ee1c0c02d8a830caa36dc60985f314be2d5c5a086db117635846308c750ffa26ec0448a97088e100c2ae885f0bfe16d40038595001201d464b8be1085623f418f888502961bdc37a88ab105a341c19780210c9e2a2c42a83ab01e237644e38ba9183e2bd417283be804322f453d84ef0f8e0e742a9401b98163114043401991fa23cc0038595003223bc0f4863107f2225200cc8fb003223f405e88f2803323f44798885105a16c4003859511f628fc4648019040e255c0a586f90dea1bdc00d843b072e221421a87e109a60084230845d0d8a1b3c2e44021863e221403683bd0921006e47e88f311f622140188019000e052c37c8595063e081c416801b17fa06bc03e878f15160254025802c803700c464b8cd718b22e0c6058a6f0e062c2402d87fd0806157400c8205000e07fc52489bb0112217c2ff88f316822d2c6db8a970b6a255460988fd001223ec442814b0df2165418f85f316ae297c0648d07015204cc04b88bb02ea2ce46b0804d18c2046c223811f17c22bac6ec837b010e242a00cc00911e6001c2ca88fb147e2e0c6058a6f0e062c2402d87fd0806157452f80c90062325c47e8885105a335c6838c5911f212e454183f714b63554470808910be17fc00c8947024a2d040558a970b6a255400d843b0ca22a2c5528c6d15d628e45f0802106f60cbc2bb8c7501f2318457a8458803700c45c18a6f1612297c47c84b907ee296c5418019024a03240038947015623ec62c8c0b14de1c0c584805b0ffa100c2ae8a5f07ee3554470808910be17fc54b85b518262d0447e88f306fe2a0c00480070b2a28fc64b8885105a16c4683814b063e1be4575801b1966031c63685ab01ce00b451c80c5004203cc0b6401b91e623f44428cd712aa0dfc52d8a6f01a218c457a857300d1006662c8b83181629bc3818b0900b61ff4201855d14be00c447c84b907ee3554470808910be17fc47d80c911fa23cc442882d000e16545ab8db7029622ac20c86f5018603ac21d84350fc2134c63689bf01ea23f44798009110a052c64b8cd71816316454b85b512aa1bd4609837f1a0e006c60f8c27187a2ed46308af51bbe006207ac7e9143e35d2075cc591706302c53787031612016c3fe84030aba23e425c83f71aaa2384044885f0bfe23cc6db8a970b6a23f44428009000e165441688ab0832030c0a586f918262d5c1bf8a3f192e16c468380a90dfa32cc0638c6d02ea16ac0738905005a28e40628ad5004205b427a803d0c8d039e3c1878f09460422054ccd712aa23cc47e888506fe2abc06889050c622bd46ef80699ac231842238be106f631b463a4035835e28c2018c8f3000e165403a88fa8013002401a803111f5017620c88f30c620f0447c80070b2a00040ea87e103c638cc11b8733006e1e3c659825f0eaa1e2201bc83311e618c41e0851507f20eaa018c8ef107623cc0b286310782001c0a281470412165440c8811102e02442d2878d0f06142421d8b39000206241fc8477071e239c51d8a050e65002601a8007028a051c00482b10b6d002647d8035000e23cc09e8c53006a001c0a281470412035c194882d11f604f420c88f30b2a0024162872d0af22ce401c88b30c562f742e08115143e03d40bc805c801300d40038145028e082406b882d11f604f401888f90972106411d88cf11e616542798311060e00dc17f81cd116618ac11b873300f200243c687830a1232cc21d81750b562c64017849b025e1254126856d0b990026003859511e604f406b8419028a051c10481cd116620b43158079077a02a4003813d116605140a38209065220b44798595174219dc004810300ba1f0c03440a980ba132c27788190a6e280c3614079846e287c19c8c0901b1002633b841909a605bc2648a8106a6125c447836b06ca069451384f50bba2f0c2f0864d1032002201bc4f3060e0c4419484190476233c06b808100722f7407d8561022a06941ac8496806323ec4798007006a051c21f8031006e1cb419d867917b100de01a8007027a05140a3820911f600c407388f3087e23e4416877b152602a419d803700f22a3c2b240a984860bfc000868301522f62073c8f3087e001c2ca84190c9221842f3869f01d62a4c2678732806323ec4798007006a04f40a38329105a00c415d872d003a00e44598092806323e401a88fb000e23cc0a281470412035c194882d0ef61a7c4fe8135124e00c40d7803b107a049c07d80f716d2090c17f81cd066a0d846ab81130c56039a09ac007065220b409e88f30b2a10e47138799083222cc3158093046e093a089c43b088a1aea054c67710a5024e47980070b2a10e471384190125022e50f8d98806b00d447d88f3000e165403ac8fd11a228fa01ac8f3006a0c7447d403591f604d452f88fd01161b546738c5914de1c0c5a084c318162e0c2ae806b040623e425c8a5b15060e0c5b3808910be17fc5a588f301ca20b464b8885000e16541f788a7017a02cc40a881710e22c2437c807507ee1a244a18c1302262d5c12985f3099604cc295813f0fc222ec02183b31912025c0548af50069044e10189470276044c233808100722f7432880f50ac1044e47e807519ce) (ReplayFast.packedGroup 6 0x2c2402d83dd152e304c2f98b57026622ec6b08c61088e1064261855d10be17fc2da81471a0e165466b882d081200d41978037143608ec0648145028e05d40408271167220b43cc84390d3e1dec20c832f13322a1c0f081dd05e6215433b81d7066a08741b0803d11fe04dc5e38b190c9a040c447888904e900de01683df1332000454381dd0cee075c429830502061324130849700f100d647984391c4e10642f98b57000e16541f288b3046e241401a8452805b20b447984391c4e10fc34f877b000e165419d8039151e167423a868b15221b1418280930e66287c45888a11552138444787a71bfe3192010c8fb000e005c09e814511f223cc1a18347068a020c45586ad06fe286c01088ef021607a402e83df16720cec2848601060a14ac5ea85ab0981008600488fb0d5a001c00b88f311f20d1c50d80c918da297c5c1813d14de1c0c5a0806b0a1e02246058c591612016c1ee8a97182617cc5ab81331176358463084470986157442f85ff0b6a325c5f0842b119e020c6838595105a221418f802119ce1b544ae8c1f09a2335c023802d001223ec3568c97170623cc0038017027a29bc3818b4100d6143c0448c0b18b22c2402d83dd152e304c2f98b57026622ec6b08c610986157442f85ff028a23e41a38a1b019231b40108d07183e134466b86d5088e16d45f0842b19ce25742ca831f14be22ac1a2834314b62a0c21d8175167207540e680d9188a34d447582f919de33fc536839f19ba243c711890515ea18c45d1402d8a12180414f8037054223ac17c8cef19fe29b41cf8cdd121e32046418aeb04ce1d6c48381690261008641680c9000e005c47d86ad143622ac0418345068e0d0c20c814511f223cc1978021159a0f7c59c8039151e2f74284860104f60a7c08a86c305420b8c07780fb0cee0b4a010c007002e04f42ca831f11e62214004882d11f61ab41bf88f9068e286c0648c6d14be2e0c5378703168201ac287808918163164584805b07ba2a5c60985f316ae04cc45d8d6118c2111c261855d10be17fc2da8c9717c210ac46785b1010610646838cd700420cbc2ca831f105a03240a283471436020c1a2843b02ea2ce402a82f310aa000454381e1039a0c1419a8677076e0d84363802d0dba088c01740218a12180413d829f006e16ac150828d0f4a23ac17c845119b6115405980410042243c31e864d008500b64168885063e00b2018ca4b0971005e47e800911f623cc04f8016803302cc0c44017802e23ec47e88f306fe23f40598188802f297c0648b83181629bc3818b0900b61ff4201855d003223f40048d0718b223e447980070b2a1b54416888511f601d451f8c970062251c09c813b01562d045258b670972022454183f710be296c09285ff18262a5c2da804519ce229c43886f9002e1e3c6398c6d009613643ed87b7183e1ad461380c1186a30f43188af501b9012e6838aeb1bb228e40698105175101161568120806b23cc60588bb07a6006c57a86310255005e62c8b83181629bc3818b0900b61ff4201855d000e00c45a08b670112217c2ff88f90b2a23cc00488fb00ea04e409d8a4b09720fdc52d8a5f1506049454b85b5182623f41bf80c9128e02ac51f88c9192e221441680190daa16c4683814b063e1bd45758dd9002e020400f8ce718da28e460f8d4901a5005e54580170756204c2654031800e1654479800911f601d464b8a3f11fa221452f80c91706302c53787031612016c3fe84030aba341c62c8b57137617cc0a580890df21bd437b885f0bfe00c44ab81ff16820c7c5a58db718262a5c2da80350f1e09fc5fe8175167204cc02688bb0236358408f8123024e31841668dd9088e2f84215804514b62a0c5848a6f07a60be41df890f183e109a01ac0070b2a23f447988fb00620c7c103888502961bdc37a8a3f119200642d88017006a002447988fd0b6220b447d80070b2a28fc4648031040e01d418f8019110a052c37a86f7002e18bc0218b8314de1c0c584805b0ffa26ec0448c0b18b22d045a58db7152e304c2f98a5f16ae18c457a86670db622ec6b08c61088e100c2ae885f0bfe16d464b8be10856341c1e98c6d05f20182022caf507d208c2021c9050b42351a00bc82d021e005c1de83b706720c1433884d302320b4201bcb4111e617cc003859518160f4c00d819115e900c662c8b83181629bc3818b0900b61ff4201855d1376022442f85ff11e617cc5ab80070b2a002447d8075192e1b5452f8d0711f212e454183f714b619546db8c13152e16d45a086db11763584630844717c210ac6368c75006e316460588f31706001c2ca800911f601d447c84b914b629bc58483f70e06016c54186551b6e304c2f98a5f16ae2d0436d88bb1ac231840188c6d18ea23f4442814b0df21bf40ba87fd1376022454b84470806157442f85ff0b6a325c5f0842b063e1bdc37a88ab019200646838acd065e215459c80f11bb20d043508ba9060a00f41df80e1183e082a01bcce7019900c65c18a6f0e062c2402d87fd137602246058c5911e6001c2ca800911f601d447c84b914b60fdc54186551b6e2a5c60985f314be2d5c5a086db1176358463084470806157442f85ff0b6a325c5f0842b11fa0c7c36a80c91a0e31b463a8031000e1654479800900ea23e425c88fd110a052c37a86f90be62d5c64b80191706)) (q (ReplayFast.packedGroup 6 0xdfc47b81a701ca02cc00c83e90462049c08d84f5098a0c143dd807b01c102ae0008a11091e108a03ac0750155031645386e300ea2972061c77b1c4e15a2060ccd70daa114465f807d80fa00341c483a4817f18c41bf87e112960c1205ec8fd027a08ec18b827a816f128420740af97520252056c1fd17e502ae44984cc809301242f44073912618c403984cd086601d2054c89f11f5025666b86d50129024667789650daa024204ac45109ca024603c800d0a25020e66b86d5012901de35e847480eb18c41dd404399aa02a4223804280b7111c5f08cbf001a01c463a895512ba01d41d2808319f601dc52a404d911e0132025c82d0121005620c8861094a10e4324806500b610fc549804b002a230c27b84ac815331b403840a3887210a47138370813706c41b582a103d9025e28d82c306c5010e4aa8042812b2574094404392ba010a049c4a314a1023e57582cd017e0bcc047864f0952126a048c5e50d3e21fc16b408f84d20dc41138330811b33bc4b2807d07ce0e2436a800c80ab23ec477863100aa0bb455183ff07f22e4c56981c903be1cd2021c07d17c20e9465f800d071100561e580428023004400a8834811733fc1fd400d99fe0032043cc151105020e6838d5080fb341c1e240799a0e100203acd07122d01c6446843c80df17fc21e406d80de2382034cd5511c1019e04788fc80c7019c47e404d9186013200bc01711e5018645980a280b7232c02d405d87062c2442086550d122ae40f2405b9096192a02ac2ed132901363be882b10e9012e4178a93087e300c3b440498c6e1ddc4798405132a383c68b841c808b035c43640439806168c2888a70808323f4455801d0a5600e201dc8ef09b623f444286310b26263447e888502961bd437b8ad2803f0484380400f83e2004c145801f001e03540408029054e180410b8100802701fc009403991fa164c71d40378c921be42958283079a0a9201ac071079a0eb2018c32f015a032c42a401d91de18c400e402d83a2033a013c6f90de2110a010cb090249007628f8bc480372d5c2f98baa802f0ffc57f4001800223da004c8eb05f203b2003c8ef14be2c2452d8a8315ea2e0c5378b410ae5000600388f3000214344774007800e002400b88f3027a23ec000844108f9005e00088fb11fa1b8c4798bf90013000447d88f30012001c5978bd28013000447980070b2a002409e88fd110e23ec37188a710e100265c18a6f0e062c2402d87fd13760224003801d07ba302c60988830806157442f89a316ae00246838a5f004223ec00b800111f60084003801d003623cc016401799ce00043a58c97000e2d0447985f3170610142ca8c0b0daa224c41688e3137a227c57a8027002e377c1e98d6105be318c6a0851718da31d2016c145080a1654449882d137a227c01382ad0476074c59c8a1910e60dac20c80388043000447d88b311e610143c380070b2a106421c823713e211340468410803b23cc0008bd311f5006e4798001031e23ea004c3290192001c00d8147028a082400e88f3001200840004027810609cc47d4021902a012447d401b800223cc0038595048a23ea004c3290192000447980070b2a00240a381450412006c00ec30d1289006e47d8001031e23ca004c8fd110e066447d4001800200244798007090223f409e8c5311f5005e50d84b88013000447988fb11f2005c00480070b2a05fc0be8177028e051450d8031086e18042d58643083237c46fb80270c8e22cc2ee4017800223cc18e88fa8013000447988fb0d3e1dec21f88d7030202dc21f88d7088a060404d86a8800300040038017165e23ea000c00100fa005c47c800711e606bc5458145028e00c447d82a3000e286c01d813d11e6165403188f3087204ac713882d0d3e1dec19c816909fe0072000c00911e6001c00b88fb1436006c64b8001006e14240484001800e286c477883311e618c409e8419028a1654048850908762ce400088b30c56062411b8106803723bc41988f30c620f04003813d08321654057855b0aea22cc2f04009819200845c188f3000e005c09e8a6f0e062d04035850f0112302c62c8b0900b60f7454b88f9182617cc5ab813311763584630844711f61064261855d10be17fc0048d070476286c00d802d0069006e64b88cf0036011c45980370c0209ec14f8c6d054231d4178803919ce145c6408c1f0a69006e62c8c61088e16d464b8be1085604f42ca8cd718da31d445982370daa11441e283a50712227467f844f19b62ea417c8c8119061d6c00d4039943608ec06482ab065e2b3458983df064600e408a403791f6005c47c8007027a00845c188f314de1c0c5a0806b0a1e02246058c591612016c1ee8a97182617cc5ab81331176358463084470986157442f85ff028a00246838b39055a31b46738c750daa145c6408c1f0a6900b647d8017000e04f445988f30872389c21f877b143610640a281470b2a20b401b8041000e051c0a2813d0832286c47984391c4e00dc47c823b065e2b340164041846e19e400e8a1f008222cc47984391c4e1064045404198122a2c1d5402d805a0f7a01bc8f904760d7c459808104da2ce44c181d5055a078c12f89ab0d561a5a01ac8f30872389c47d8007002e04f421f80090d3e1dec50d88f90476297c0648021170629bc3818b4100d6143c0448c0b18b2) (ReplayFast.packedGroup 6 0x1f3c1c38743009217843ea860a801f316466a844718ea028c215808d1c4e030c1b8801b0b2d000e6368b8314b62a0c537870307061ff457a806d0112100c20d800d11f6003c4618031161223bc52f841f0d2208d466b84190f3205cc4598439015200043b08767000e0bac04388f7183e08bc6a68b0500e200d4673802118b233542238c750812020c21480a31902000c116802b006620b43ad89b1095201dc0814035800223dc29c81f10a020f2411d80c9053210e4120832f013628ac1ef8359012e2cc42c88229044a060a018c4190f3210fc45980850872031c43080b70d020f5c0f54021831e23ea007c0a9001a23ec0108c59000210fc47b822f1706296c5418a6f0e060e0c3fe8af500da0224201841b08721e6406d80c7161223bc52f841f0d220324636823519ae10640b98007010e307c6a68b0500e233542238c750812003c47580c31682006a007c6d519ae1e6421c80011b8603040078ce708420cbc018808e80431e6421f88b308721b7c3108893100a0bac26584d30e1220043d640198f3210fc21c8621100a2034265400f88a2139403e400d81520004006828b0e6223da006c0a9000223dc0f8804311f622cc145800d0b560a0c11f8038801b010c47d8041008623ec47e837f000223dc0f880a9051622cc4288039047e31cc01a8b0907ee28644678b2b1792230446484190e9e31b4117800d03b22f4c62c859314de1c0c5418a5b07061ff42018c971706297c1fe80690042022420d8691183e03fc03780190192011c000800f04de0cbc0298253068202c40ba830518d6046c513849d024e0df439987df15550066673804f013200bc1b88a3917c210ac0488ba918ea33546a6800704ba32a400c807b04a60ce44d886970cfe2b04096404f99ce010c47e88fb116600e4428800111ee31b41178bd318b20dfc64b8bb5060a001c26584ef1a9a20243e48cd50e3a111c63a8c8317c22ea42158090808323bc4e38040805f128c1e38b18801b23ec0218bd318b223f41bf8a6f0e062a0c52d83830ffa100c45980a900020a2c64b85f31706335c36a8851007200ec46488c1047e23dc11781f1165631b463985ab006a027c5848af5000e297c20f821100da2ddc20d80870d2235940378955005e00340548c9711f6010c5e98c59116623f44288001051600e411f88f7045e31b40f88c73165616ac1bf8035013e001c01d8a5f15ea2a0c5378b8314b62c2420f85f30e060e0c3fe806d04222ddc0438d6519ae100c20d869100de25540648419065e00c40478a3917c202545d48c7519aa307c6a6400d99ce257403c83a507aa003465f8be11472320c482871d0d5500be20c84a3156a00bc58c8c1f0c7a04bc6a6824d19aa0de463a8447085202ba021c8fb01520004145823b015a010c0ec835f11ee07c45958a19002616ac4c1804f083222cc000823b165616ac3a7837f0b260a2c05681f10026260c50c835f03b22214028800103960d04292801d060901460288001051608ec50c843b165616ac2518ab514a200bc58c864d078e04bc08e8305049a38cc269863512e60b2c2e4405180ce0f2433f81e31532287c59c8341060a00740648aa11b0e0282027c05b017a0c5c629814507be2a640ba817b03c6086c10c80590cd2044402780510171019e20c88b3000219a439b86ab0d2e299202dc35f047600040e98a2b05ba0042021c001015208ec14580ad14de1c0c5418a5b07061ff420188fb0832325c5c18cd70daa016c318882f09b623dc11781f11656286400985ab0876307c04f806716120fdc0c7862b025631644bb802100d2022420d86911b8a03fc0218c9719ae23ec0c78c590152000447b8c6d04760a2c05681f100262cac2d58a190876016c04f806716120fdc5378a8314b60e0c38187fd105e18ac318812b12ee01a42018b830112106c0108691183e03fc037895501ca0f044678bc909b610640658001053208ec05940cb99ce020c5f08a391902320c3ac8751019626c44f683710f621d4c116802b006619dc2548e3280872bcc02a8ce7008635345a085728197136c00084a3156a2944326863d0d721e3441b405580aa0002059c32f0482266451583df167216cc2c1835918e22cc416a8a1701fa149a04fc4db105e18c420c88b306fe2e145f2809f0e9e1f6c3998bb507d22c64086839280ab09044cc83df00a9027e2c98885131a29a202dc6d519ae0004054823b051602b453787031506296c1c187fd080623ec64b8b8311de2bd414c840700da022420d818f18b223dc11781f117922cac50c8013119e16ac21d805b00ce001c52f80c900421a440438d65183e3534065804280b702a4000828b047623dc50c843b165616ac636822f11f6063c62c882d0c56296c5418a6f0e060e0c3fe8af500da100c5c180890836101c47786d519ae106464b809f06fe02cc5278b09000e1ccc52f80c91632126c010803d0c9e1a440438d651682307c6a68cd500b622142c985e90bae18dc095868d0846134c109405b8036016c67382410d422ce2065cce7065e09044cc8a2b07be16cc1ac8c7116620b5450b822903dd019e423864918a62cbc0338d94818f0eb41e68bd88187032421c8e27027a1dec0d38001051608ec0c585410c6e0c5c09580c3105a26c44c3810305b61af448c407b80020ffc2508a9f017e1ae437a8b2c8033))) (q (q (ReplayFast.packedGroup 5 0xb1c162800d1b95008600788f711f623cc21f80030002036c32088ef003a2ed200bc6350099003e00c88f311f6000c0008585060607ec145823b0876020403f82830e5a16ac010863109b623dc45984190c8220bc04f80550016003c3a9855f0696005c1ef8175136207440f181f90f96086c4d6400b95ae002a011c631025602aa010c0190002000c181808100fe1cb4477804511ee0ca2008c8f3004200440b988fa804323dc010800108260062010c8fb002223cc0b9800301c623cc011801108721ddc4b58001000607ec0108074804723ec008800100061ddc0fd88ef01ae008421c879911e6008c47d841904d6024c05d4023887223ec3cc800310061ffc3104021800600043da40118032000400181fb002623cc20288fb004618c401088fd114e1b8c1bf8be7004a0f0428a87050d0e1a1418283c906760acc0148010804b23cc011802111fa2f9c012402983ee03a2012c88714b2101447d84d7013a1ccc05f402180460064000800303f6004c1458d9f0476008421d808105061cb42d588f70052009400c80230042000400181fb1b3e004c040872d051608ec14185ab11e618c4202889310b2142c0398b930dfe0ec2014c8f30002000c26d863103f6101447d88a7110e03142e281b7038207140a9832b078202d4180402580c605ec5c64023803223cc47d88ef11ee063c00180d7000207ec009828b171a0acc01480810202009410b85468043000c0008313003207ec0098d9f01021cb447b84f2803323ec44f88f2802b000c000853915350046001800105662e32007c8f309b634644e687b307fe1a52001c00311e5003621f803f1806235c58d806103021ccc377867c8007000c00688d7009623ea006c8fb00060c7447d80030002008c006828b0476286447b400d800623e4220800311f6003447c8489098e000401186e7134e003c4cb8d10801f10dc47c84051202003c399400d800200340f888f6801b23ec00180230019003e47c88930905003647c84050dae06d2001c00d11f605cc05480030002104c47b4003801a23ec21f8003138e300c31884191166005441784db01b60fa45da87e5003a12d41da8333019200f429f81270229000e477800311f61064006879902e602a411a800f11ee032421c800104761d9c29c8501079200441ef83170a82060c2c8400f94b623ec00684390f3210fc06d80c716122a0c5378b8315ea23bc52f841f0e060e0c3fe806d011202a40b98003183e3714201841b0d22000447b822f18da08d4145800703e214e45a08d4d07fa016c582807119ce003c20c8173087e22cc0428439080a1b7c45a8893100a006417584ef0b1e) (ReplayFast.packedGroup 4 0x2241d788fd06fe0004636828b192e07cc2c985f3045e229c0088c5919ae1b544288039063e205c01d86f9004e1bd4265831314be2cac6398151060a16ac01b809f19ce00bc584805d15ea001c4828c93010e1a446b28c1f148228e40068d4d12aa2f8400d8cd512ba32fc004400d8daa335c64b88f700320004636822f14de2a0c52d83830e062d04035800f075e24ec0088c5916ce022407f806f12aa000c0f98013001a339c4ae81a701c6002c47e88f3110a23ec29c87271c2a0b3451c8be1197e022c1d283d5051e33ec52a8ba918ea33546a68007126e008c21d818708c900360d3800311ee0ca4071800103e60064016812101be2ba400f800d15e2266c02f81510c82015c052830f014d003e00588fd003223cc47d800300022e0c5228027065900360018001005a0afc06f400b8016000400188f70a65002e00588f70002104c00c400b801e23ec479800300420aec3cc8439001a23bc31884db105e002c4778631087223ec3cc843f116600744e3830516fe300c3408663133e19f4355850709bd0036007800311ee23cc01082bb06520004042801700320a6400680e311f6106421c879911660b1c16281f3051608ec29c8b3907be0a140c1829d054229ec56e897d093601940a18843094a350a006c8f3001e008400180e311f6)) (q (ReplayFast.packedGroup 1 0x5cc009841906fe001c00a8c7711de0cec0408bb50336151a003ca6f0e062d040358003003223dc47d800b11e605cc25e8a8314b60e0c5b381171706) (ReplayFast.packedGroup 0 0x8f3000a000c47b832901c600040f988fb001623f4453801911e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a40000600000800000a000000004000000084000000810800000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a40000600000800000a000000004000000084000000810800000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a40000600000800000a000000004000000084000000810800000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [47, 52, 59, 86, 91, 122, 157, 159, 183, 205, 206, 226, 229, 231, 235] 0x8a40000600000800000a000000004000000084000000810800000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 23 ≠ false
    have hv : Q7.OrbitH7.ext p d 23 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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

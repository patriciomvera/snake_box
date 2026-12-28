import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e6f52a6)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1b616c2981b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba3546689d)) (.fork (leaf 0x11e23445883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ae324638c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1be2844f81f) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2f45d83b)) (.fork (leaf 0xea1a432825) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x117197) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1d439865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622a452889) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e639c718a3)) (.fork (leaf 0x16224447889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3746688d)) (.fork (leaf 0xf61dc3a873) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1822844e821) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd219c32849) (leaf 0x122894))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xee19c1b827)) (.fork (leaf 0x1da2c45682d) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 58 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x18bf102ae)) (leaf 0x1822c457891)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023846f8a1)) (.fork (leaf 0x15a2744680d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xde1a433863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x13e2744d81b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1dc2b837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xea15422815) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b45582b) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xce19431823) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16a2744a893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x12b826))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x85)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d61b43582b) (leaf 0x124898))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da3945686d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xa213c2684b)) (.fork (leaf 0x1622bc5382f) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 62 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1857032aa)) (leaf 0x1622bc568a9)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2444688b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b232463889)) (.fork (leaf 0x1da1b43284d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca19422825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c728a9)) (.fork (leaf 0x1722844c889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21dc39837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x19222424809)) (.fork (leaf 0x1762bc568ab) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2d4598a5)) (.fork (leaf 0x1021842e859) (leaf 0xb4561234))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1da394628a5)) (.fork (leaf 0x16625449883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xea1cc29833) (leaf 0x12a824))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1662ac51883) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023045f8a1)) (.fork (leaf 0xf21a432829) (leaf 0x123896))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17a2844e81d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be3746d85b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x106605262))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf61cc1d833)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 60 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2bd)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc217c2781f) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d6394718a3)) (.fork (leaf 0x15e2444788b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d636c6584b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822844f891) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x121812))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x17627c4d893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021e434859) (leaf 0x130830))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822e45a839)) (.fork (leaf 0xe619c31823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c638a7)) (.fork (leaf 0x13e2644b893) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x6704e)) (.fork (leaf 0x15e2a4538a3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61ec3584b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x17e2844f89b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23746d89d)) (.fork (leaf 0x18624c41803) (leaf 0x133836))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x20238440861)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x181efc2a8)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15626c45883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xe21b42682d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be27c4b88f) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca1b432825) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b22644b889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c63897)) (.fork (leaf 0x1ea1d432855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x18620c21803)) (.fork (leaf 0x1d22c454889) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2e45a8b3)) (.fork (leaf 0x1be17c2781f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16228448889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61d439863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1101a1) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xf21a433849) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17a2744d81d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1622b41882d)) (.fork (leaf 0x1da2b44682d) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 59 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2b5)) (leaf 0x1e22c457831)) (.fork (leaf 0x10915d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ce394718c3)) (.fork (leaf 0x10f18d) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce1a433827) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1b62744d88b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021e43b869) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc5588b) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xe619431843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2744c895) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b2354698c5)) (.fork (leaf 0x1e61cc31853) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x5602c)) (.fork (leaf 0x1ca2b452825) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23bc758af)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x12622c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xee1cc2b853)) (.fork (leaf 0x1de2c45782f) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(start h 2 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1887092ac)) (leaf 0x1622bc56831)) (.fork (leaf 0xc21742a84d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x116a2b)) (.fork (leaf 0x19a2b44688b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc3582f) (leaf 0x12789e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23a473869)) (.fork (leaf 0x13e2744d893) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ae34c4b857)) (.fork (leaf 0xee1cc33857) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xda1341680d)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1e635469893)) (.fork (leaf 0xf61dc39853) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023fc7c881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x18e31461883)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be36c6985b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10760740c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xda19426845)) (.fork (leaf 0x1622bc558a7) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 61 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 90 [89, 82, 122] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e62d4598a3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d639c718c3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19a32c4684d)) (.fork (leaf 0x1021c437869) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1422744c821) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2b4558a5) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1722d44c839)) (.fork (leaf 0xd219431825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1de39c638a7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x10f1c5)) (.fork (leaf 0xe21b43582d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be2844f88f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19224444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x2023c440871)) (.fork (leaf 0x17e2bc5382f) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1548f8)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19623445883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b43284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e638c69873)) (.fork (leaf 0x17e27c4d897) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x17e2ec5983b)) (.fork (leaf 0xea1b432845) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422644b889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be3646b897)) (.fork (leaf 0xea1cc32855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12620c09803)) (.fork (leaf 0x1d22a452889) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1111b3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16224446889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3344684d)) (.fork (leaf 0xee1d439853) (leaf 0x1298a2))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x10ea1b)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d21a433865) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422744d88d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1ec3585b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15a2944682d) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 59 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(bitC h 24 1 2 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x18ff1862e)) (leaf 0x1e22c457891)) (.fork (leaf 0xfa1742681d) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d639c728e3)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xde1a433827) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1b62744d893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762bc558a3) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xd619431843) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2d44a893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x87)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1161ed)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x2022043c841) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb215c2a853)) (.fork (leaf 0x1de2fc588af) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(prev h 63 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x15687c)) (leaf 0x1622bc56891)) (.fork (leaf 0xba16c2681d) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x107131) (leaf 0x10d1df)) (.fork (leaf 0x19a2744688b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1a232462889)) (.fork (leaf 0x1da1b42682d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b22e44c889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ae34c63857)) (.fork (leaf 0xfe1dc39857) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0x1021842c851) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1da39452865)) (.fork (leaf 0x16626c49883) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b635469853)) (.fork (leaf 0x1e61d439833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d21a432849) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6585b)) (.fork (leaf 0x104a07) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x20230440841)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x63e)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xfe17c2d857) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e6394718a3)) (.fork (leaf 0x15e27c4788b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19a32c6288d)) (.fork (leaf 0x108a0f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844e899) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d638c6586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e42c839) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf616c1d81b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1722d454839)) (.fork (leaf 0xe61ac31823) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x72064)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe21b435865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17e2844f897) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13224444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xea1cc32863)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(finish h)⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1558fa)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xc21742d84d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19231c62889)) (.fork (leaf 0xfa1b43282d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca1d432845) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722644a889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3646b897)) (.fork (leaf 0x10c175) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1322240c809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1722d459895)) (.fork (leaf 0x1021842f85d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3a472865)) (.fork (leaf 0x340580a012223846010) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61ec3a873) (leaf 0xeadce252))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15629c51883) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x118a2f)) (.fork (leaf 0x1d21c434865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1101d9)) (.fork (leaf 0xf61cc3583b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 90 [89, 92, 74] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2b9)) (leaf 0x1822c456891)) (.fork (leaf 0xc217c2b84f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e63ac728e3)) (.fork (leaf 0x11718d) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d636c658c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f899) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xde19c31827) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1762744d81b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e43a859) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762bc5582b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe61ac33863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61cc29833) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x5b036)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12581a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18622c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1b23542c855)) (.fork (leaf 0x15e2ac5388f) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(start h 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x15787e)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xfa1742a84d) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023846f8dd)) (.fork (leaf 0x19a2744888d) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17627c4e89b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be35c63857)) (.fork (leaf 0xee1cc2b837) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xde13c1780f)) (.fork (leaf 0x1762b45588b) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xe619c32863) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16a2644a893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1cc31833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61b435863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2744681d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e62ec598a3)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d639c71863)) (.fork (leaf 0x12223c46889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3346284d)) (.fork (leaf 0x1021c437831) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1c22844e891) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe21a433865) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1ec3585b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x15a29416825)) (.fork (leaf 0x1da2c45688d) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x1ca19431825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x10d197) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c698c7)) (.fork (leaf 0xf21d439865) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x640a813024043084)) (.fork (leaf 0x1622a453889) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1151c5)) (.fork (leaf 0xda1ac3282d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19226444809) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x154878)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xf616c2581b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13623445883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ce324638c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x12681c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1ca1d434865) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13225c4a889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1d439855) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x11620c05803)) (.fork (leaf 0x1722a452889) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3643c85b0b416628849032)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14224446889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da3746684d)) (.fork (leaf 0xee1d439863) (leaf 0x129822))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844e821) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd219c32829) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1422744d895) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1b235464859)) (.fork (leaf 0xfe1ec3983b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x620bc1682b)) (.fork (leaf 0x1da2b45288d) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 59 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x18c7112ae)) (leaf 0x1822c457831)) (.fork (leaf 0xfa1742a81d) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2744680d) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4e899) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xde1a433847) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c54869)) (.fork (leaf 0x1762744d893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be35c4b857)) (.fork (leaf 0xee19c2b837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62b45588b) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xe61ac32863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2744a893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e635c69893)) (.fork (leaf 0xf61cc31853) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2022043e841) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2c45788f) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 62 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x185703604)) (leaf 0x1822c4578ad)) (.fork (leaf 0xfa1742d84d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x102131) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x15a2744688b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d232463889)) (.fork (leaf 0xfa1b42682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be27c4781f) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22844c889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be35c69857)) (.fork (leaf 0xf21dc2b837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2b45588b) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2d459895)) (.fork (leaf 0x1021842e851) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da39462865)) (.fork (leaf 0x16625c49883) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635469893)) (.fork (leaf 0x1e61d439853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1c62cc51883) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023045e8b1)) (.fork (leaf 0x1d21e434865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2844e81d) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba36c698cb)) (.fork (leaf 0x102a03) (leaf 0x106605408))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 60 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x2bf)) (leaf 0x1762d459893)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e6394718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba334658c5)) (.fork (leaf 0x10116f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1c22844f891) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce19c31827) (leaf 0x121892))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b627c4d893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e434839) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe61ac31843) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d239c53867)) (.fork (leaf 0x1ae2644b893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x6a054)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ca35462845)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x14227c4b88f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18628c41803) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2bc5582f) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(start h 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x15587a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19626c45883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1101c7)) (.fork (leaf 0xfa1b43284d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1be2fc4f897) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1762cc4d83b)) (.fork (leaf 0xea19422825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422644a889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c63857)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x12222408809)) (.fork (leaf 0x1d22e454889) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1722d4598a5)) (.fork (leaf 0x10aa13) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1a228448889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61d439853) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x2023f4768bd)) (.fork (leaf 0x16629451883) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xe21a432829) (leaf 0xd259d338))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1422744a88d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xf61cc3585b) (leaf 0x105603262))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 60 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 90 [89, 92, 82] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2b7)) (leaf 0x1822c4568a9)) (.fork (leaf 0xc217c2d857) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ce394718a3)) (.fork (leaf 0x11218d) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d63346588b)) (.fork (leaf 0xde19c2782f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4e821) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xee1bc33863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43a869) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xe619431823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1e61cc31833) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xae15429843) (leaf 0x5a034)) (.fork (leaf 0x1ca2d452825) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d61ec35863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23bc738af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14622c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2bc558a7) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(start h 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x188f0a2ac)) (leaf 0x1822c4578a9)) (.fork (leaf 0xc21742681d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1181df)) (.fork (leaf 0x15a2744888d) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3384f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e2744d88b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be35c63897)) (.fork (leaf 0xee1cc33837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1722d452895)) (.fork (leaf 0xd619c32863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13a2644a893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023fc78881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x19631461883)) (.fork (leaf 0xda1ac3182b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17a2744681d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x132834))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xea1942a845)) (.fork (leaf 0x1de2c4578ab) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 61 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e62d459893)) (.fork (leaf 0xbe16c2781f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d639c718a3)) (.fork (leaf 0x11018f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3346288d)) (.fork (leaf 0x1021c437851) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x112a23)) (.fork (leaf 0x1822844e891) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17627c4d81b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1ec3983b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xda19416825)) (.fork (leaf 0x15a2ac5288d) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f22e45a839)) (.fork (leaf 0x1ca1a432863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c53867)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2402803004003004)) (.fork (leaf 0x15229c52889) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1111c5)) (.fork (leaf 0xda1ac3284d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4781f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15226444809) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x2023e440879)) (.fork (leaf 0x1de2fc5788f) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1816fb2a8)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1b616c2581b) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15623c45883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21b43282d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e634c59873)) (.fork (leaf 0x1be27c4d897) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xea1b432825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1722644b889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be3646b857)) (.fork (leaf 0x1ea1d439865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x14620c11803)) (.fork (leaf 0x1722c454889) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1141b3)) (.fork (leaf 0xfe17c2781f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da39471865)) (.fork (leaf 0x1a224446889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x110a1f)) (.fork (leaf 0x10e1a1) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe21a433849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1ec3583b) (leaf 0x131832))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1da2f45682d) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 59 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 24 1 3 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2b3)) (leaf 0x1622bc48831)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1e639c728e3)) (.fork (leaf 0x10e18d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d636c668cb)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ea3945a875)) (.fork (leaf 0x1822844f89d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1762744d88b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x106a0b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xd619431823) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1d239c71867)) (.fork (leaf 0x16a2744c895) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61ec39853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x4f01e)) (.fork (leaf 0x16a2b452825) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x20220430841) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2c45782f) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(start h 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1568fc)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xfa1742d81d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1101df)) (.fork (leaf 0x13a2344580d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b232462889)) (.fork (leaf 0xe21bc3584f) (leaf 0x12781e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1dc39837) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2b45582b) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x16a2cc52895)) (.fork (leaf 0x1021842c821) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ca31452865)) (.fork (leaf 0x1a62cc49883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61dc39863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023fc7e881)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d21a432829) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17a2744a81d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021f43a85d) (leaf 0x107607262))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1762d459833)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e63ac738e3)) (.fork (leaf 0x15e27c4780f) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3346588d)) (.fork (leaf 0x1021c43786d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c22844e899) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1422741081d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f22e45a899)) (.fork (leaf 0xda1a432863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xe21b43584d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x114a27)) (.fork (leaf 0x1be2844f897) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15224444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xf61cc35863)) (.fork (leaf 0x1de2bc5582f) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x184f022aa)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xba16c2a84d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13a2444688b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a232463889)) (.fork (leaf 0xda1942682d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1be27c4b81f) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ca1d432825) (leaf 0xc4581300))) (.fork (.fork (leaf 0x10613d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21dc39857) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x15222414809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea2e45a8b3)) (.fork (leaf 0x1021842f851) (leaf 0x11a804))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea3b472865)) (.fork (leaf 0x12e25449883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b6354698c3)) (.fork (leaf 0xea1cc31833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16629c51883) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x2023045f8b9)) (.fork (leaf 0xf21a432849) (leaf 0x123816))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ba2f45089d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf61cc2d83b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 60 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 90 [89, 92, 122] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2bb)) (leaf 0x1622b448831)) (.fork (leaf 0xc217c2b81f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d6394718c3)) (.fork (leaf 0x13e2444788b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1c22844f899) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b62744d81b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e43a839) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822e45a899)) (.fork (leaf 0xe619c31843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3a473867)) (.fork (leaf 0x16a2744a815) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12c828))) (.fork (.fork (leaf 0xae15429813) (leaf 0x5d03a)) (.fork (leaf 0x1131a5) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12589a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4d897) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x14624c41803) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1b235c2c857)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(start h 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1578fe)) (leaf 0x1622bc54831)) (.fork (leaf 0xba1542681d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac3384f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1822f45d89d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23a473869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1dc33837) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xba1540e815)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xce19431843) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2644a893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61dc39863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x19a324628c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x124818))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3946686d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021fc3783f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc5388f) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e62ec59893)) (.fork (leaf 0xbe15c2781f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e639c718c3)) (.fork (leaf 0x14224447889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19a3144684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023e47a8b9)) (.fork (leaf 0x14227448821) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a433865) (leaf 0x122814))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622b44682d) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1101b9)) (.fork (leaf 0xda1a432825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x110197) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c69897)) (.fork (leaf 0xf21d439855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722a453889) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1181c5)) (.fork (leaf 0xfa1b43584d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17e2844f81f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1c23746a89d)) (.fork (leaf 0x1922a444809) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 27 1 1 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4d6801813520090b3e491896511be2372165c79516de22a4460869d11210b2635286e2858f2dbc10d826e858b1e5456240db8182036c09242c39006307c40242c18dc6303c37042bf96d21f3460f87ca847b381c11e8e0884e709cc5b7426f84de2dba15ec8c111210aee4b281208573249c55e42b786b22dc213cc27916dd0ad65b488a90f3e2da430f8ad70f990ace188830b023d0ac65ba8495093a01742608122851f0c6c14742af825620e43ac8754855b1ddc40142ab82561d643cd8754855309e45e88272854f0f6c1eb8122854b28fc5208120854711742bd42a188da166c2b74295935a0a5214dc9f513da2e0214bc385070e047a14ac9b102490a4e5538806851f0c5408f428d8eee29043aa428b901a3074403428996da167404d822c850f2ca458b857684cf16742b742658ade09861c0837f023d09665b98971020625d2127c37706ea047a124c35f06ca048a121d025206905d60ba8e6a845f05d4734422b82ea399a114c1751cc9089e0ba8e62827304e46bd4213827235e20ffc1391aed07be09c8d7483db04e46b9413f827e35b20f0c13f1ad5076e09f8d68838704fc6b341bf827e35920a1c1431a9d06f60a18d4c8377050c6a541b9828635220dbc1431a8d06d60058d3e8367057c67441ad82be339a0d2c15f19c906860af8ce2833f051c663414d829a32da0ccc14d1969053e0a78ca882cf053c65341419932059c0a08c8a8327059c643418b96c223d20c4cb610c49061e1718b74830b2c5c336886a83070df408f41818eea202a0bfc8110ebe1f4a0bec007115a21c446b417b825219944a9865882f339f473f817785ee2dc20bace5f000239820b6cd510ece354a0b0ca43148a04820a9c1c50fa9008e19880230671052e65f8cc1029319bc5b5409f813e2db20a1cd430256351209fcd610ef2358a09ecd51177a354a09dcd7d1afe067c3cb8b68827335bc0978d70815334bc6968bb71a05002e0058d291a2d002e0b680a902be33ac0ac8cdd02a633340a68cbd027a04ec09f8143029204e4005903320623132005c00b18b504e609c8c688293052463941438286320209fc13f192104ee09d8ca0827b052c65740a982be05640a3814d029e33fc6808cef19d2336466d8cd1199232dc6548161028204f46448c8b190a31e40548c7682c3326464a816082db057c0ac81471a263454681816b19f633a466d8cc7197e2e84660416b9a0633b45d78cee82cf059c63a812718ed059e09e8c7882c31c0c5b3415f99be04b46704159828e054c665414782b2057c0a38141027a326c64e8c951912322c6428c79014e31da0afc14f195505660a68cb882a7054c0a7814b1959054e0a68cba829f328c0018ca4829b32c40948cb2829704ec0a38c9e827704fc09d8c8e827f050c09f8c7e828705240a18c70829305240a59031205e312a0a5c00b18b1052609c8c66828f04ec0a08c8c827704fc09d8c7c827f050c09f8c6e8287050c0a3902f205a31220a3c00b18ad050e09c8c64828304ec09e8c7a827704fc09d8c6c827f04fc0a0902d2056311a0a0c00b18a904fe09c8c62827b04ec635813d027e40a48138c42827f002c628413d8272317a09dc13b027a40ac8148c44827b002c629413b98c204e65b18c5c80172d7c627400980122ffc005413780122ff4005413580122fec005413380122fe4005413180122fc4005400780122f540054005800a2e44003412f800a2e3c003412d800a2e340034003800a2e2c003400180022e24001412b80022e1c001412980022e14001412780022e0c001412596ca2d845be412396c62d7c5bd412196c22d945bc411f96be2d8c5bb411d96a6002a08dcb4b001504665a0800a822f2be400541159442002a089ca1f0015044648f8006821f2474003410d9236001a083c919000d040e48b800681ff245400340fd9226001a07dc911000d03e6487800681e3243400340ef91b6000a076c8d9000503ae3c5800681d31e2400340e58f0e001a06ec785000d036e3c1800681b31e0400340d78efe001a06ac77d000d034e3bd800681a31d4c00140cf8ea2000a065c74f0005031e34a800681871a4c00340c18d22001a05fc689000d02f634180068177195c00140b98caa000a05bc653000502d632880028167192400340b18c8e001a057c645000d02b632180068157190400340a98c06000a053c6010005029600385ff0009028e00385fd0009028600385fb0009027600385f90009026600385f70009025e00385f50009024e00185f30001024600185f10001023600185ef0001022e00185ed0001022600185eb0001021e00185e9000102162ef800881071774004407d8b5a002203bc5a9001101d629e800880e714ec004407188a60022036c44f001101ae183800480d30c14002406786060012032c3010009018e159800880c30ac4004405f8316001202ec1850009016e0c1800480b30604002405782fe001202ac17b000901460bc8004809f02dc002404b81620012024c0af000900be0558004805b02a4002402b814a0012014c0770001009e0388000804b01b4002402380ce0012010c0250001007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x197c32c4439902210e218fcb6f118211ca000c001063d0546095846102ae054221dcb69102a10ea218c1290d3210c22a7c36d0b0a0b945e88578886b049c21a45498252026c03c42cf80020b3a2a3c12905cd05fe0bf8b6887070e0c133428d82560a322a1c6bf106605ea2a0c6e518121baa29fc9e1182a27a213acb6f069e2f1c13a44ff96d621a46058866826f104c09b84ff0b7a176229ec57917a215ca17fca4105fd14ee4328b6a8a73218c5b54007800e235a29bc7d516d10eae1d58b728a67000446e453182662bea297c005124114b609b85d88a4f223c5b7452392ee2dca28cc97316e50b3600082cc8a2b25d45b9450d80061932098c1311445125624a8b748a1304ac0a843a987522dca1d6c3ad16e50ece1d98b7288b304c422c4507825201e2018c12700610c260028308893b12745ba449389262dd224cc49916e9125e24b8b74831b04bc0c64505826614fa0e9c1d316d107360e68b6880df000c03741c983922da20e7c1cf16d107460e88b688a0304ac3aa423184622db2119c23316d908d611a8b6c86a70d4c5b844f18f9a2da2277c137169d0d6e1ad8b7086a30d445b8400980122d52276c89516dd13864308b6a89bf09d45b7427784ee2dba154c2a916dd1376094865889b71c845b344d38e2e2d9a266c71916cd132644b8b6e898f22445b741bb801217820a7c1bb029e34dc6968d2f0e562d9a262cced0d7a33ba0a7c14f1a2d0e36790838d1e45130e5b7888f1846224a260cb6b0cda2c5c3b388608397072c5b444b5914619b437344b393be30c44f244b19b6220646d9418190220602256c28b01aa205409244ab95de12965608c33157111462288c96829f053c690440388063fe2251c4031fed052e0a58cc28887110c66944a195ce2b0224dc5290a362dfa248cfd515e23f5a247cecf06ce3b42246cf2113663c8a077c9e101de0f3a244c827041a0494243c0050245121672281bd1c85120e70b8df31bf511f64df8b8088f727e44f9830f066111d6460888c88e71ae444644718a4e2dc2233c339172a0cd2232c2df0755115e5888b0d170111565ba8b1716322dcc16f849488a726bc4d58b8086af2dd416f858509290656292819509e50a7e3cd87a3024106f64628b6f053e2db20dacb6f05020d3a0d6c2250446047a0cfcaef055905ae1ab8b7082bf1ecc3da812082b32dd423184fb0929051e093860c82871ebc3d38120827f254c4a78120827b0f641ea8b7e8273278c61b89de801704f40de8139027e05346af8143035a067c005814702b2057c69f8d4102d606d46778d2f0d8633020daccc719b606d46778d2f19a21bbc5b341b599d2335c6738cfd1a1e345c692419f833e33dc0da80a91a1506b60da80a9035a343c693800b1a8106f609d8d88827b36746cd81bd1b1604f46c641bd829a356c0f08213034b04ec6c3414d837a06940a78d27029a06b468841a59a7a053c6908d16829f05346868d0b02d60504679414d8282067c67c4141834a114c22a814d029e11440a0445582963312229c44319a911465b38c950c6e324a227ce51000e394a226ce8b000a3a32225ce9912623a6a224cf5b06023d72223cb751f9614447e644039fea100c7f94445a02a04dc80b41b3a03a002480f41ad833e33f40d9844302b233620cfc1ad088a052c0cf44458886335a09dcd7d02762dbc3db8d7e845b08b45b64443999e027c66844418c261b8a21fc12d02450c7e176831f0599038e01080e28877186c3ea44398eea2022189c00106260b5416644379f5613347d644358d36184c306443192b2198c32c442f8ef2027c116442b8d321a6c090442992de2dca213c85f16d508fe1078b7e81ab200c06a880684732db411a822d012a048c11f823916fd108e04a8122882f381c704887b16d510467908f230686271c5b9418386f2060a11bc23716d9102655d8c251585100e2c38b7481b31f3c5b440d381a6036440243ff8e4a0492034c33900462dd424e849500d2017409143f78982130c09143f5818a032408f43f388ea11cc08f43f196e20c041ad43ef84920cca138c27104f62f4c44c43cf92e22dca1e2c58508c615ea1ddcad715b22dd416f83308773270c4e48124876f28f455c43b196ea130c0ad8498875f2dd4261815b09350e9e5b9825912e2061c0c543a583220aa21d0c7c1039e2f140e442e586da0b92123ce07048e382215dc96705750c162e6830511522dba1cfc92302410e5e4b2839687333fec2d28ffc872f248c4f043958d3e27aa1c9c6a512ce27821c7c80b180a20221c6c9bb136e04921c4ca9515362e021c2ca3b147204821aac35516e10df66db8dcc86bb1c9c39482fc86b325e45b9434f84e22dba1a6c4d316fd0d2e295835686933f7c0998fe0868b2f3413842c796de0a6416343439e420f74791432d9f563eb45508aa302490cae22e8b7486530db42ba43278f2a2afa192cef31e110c867b481311ed50c0e7ff830286332f9c2bb430788c615c2182c5cd16de1a743c882bc826b04d48044303826a401a171c2e316e50c062208b7085ff1e3c3bb82ae85fb2cc45958b8085f7230446582c716d90be638e8c050e3d0bde1758a7d153a2cc45c042f196d21f3c06c87cc85d729fc6208a8285cf1a6432c42e58b0a15ca171c3af17b60ec2170c81310150b5e409881717010b467d584c51f59)) (q (ReplayFast.packedGroup 6 0x3fe08680ff0a3119ce458861f058119be56b82c48cd714445ba46638e4e22bc37546418242050c3b886408c5b2dac458862c85df0bbc1664421884228145b9465f807200c2047c0d7100901ee047807a81fb03f453e458f8b1e196e2be857a8cb3166c2bd463d96de0a6431e46579022049232acfb51f6e0b447cd8f9e8ca7238429946519e02059e78a8f2a82832dac29c8c170a7502a60a080a902cd193e76c864d9d5e3b0a01dcb69032200ea0c2c8b103090b8e5b9808107b60b8a0fecdb103fa36ca325cf2107da3c8a01dcb69024617bc01d81d287a7168c17a83c717de0f4a320c1610c8103a63ba8a8501d2202a324cf8f1f3d0ee60d28212864736c44138db2817f3c841dc8f22817b02fc05e8514863b0c8c18e811e8433085c10c811e897f36c440f8db2897b12fc25e46479c0e21d47044645813e0f1a321c5010241190609087570a01141e78c8f2e80f701ec283463f9cda061c737463d835209ba31dcacb15aa2e0231ccaf3001112f625e8b7e8c632b5c3ca8aef157918be6f28dfa8c5b1d7c27046278cc2137226fcb6f04de2f1426f46258c3a1c9437445178a2e13ca311ca010c3e186633688b10dc51626594858916e5185e39186670dcd18462b7859d16d9183e2818041066118361188bbf046517ee10d85fa8c172b24561460991421e4444c41d396d207345dd81d285bb2dcc16e83d70765181e30a81468c0b1ea43d281208c070a2c40b881305f918061998bd9066d17fe33487230dcd17f6450879f1131031e5b9866b0a76031c28a45fb819a169a11bcb6d046a2ea411b45f985a60b322fbc52704362db22fac0390bd917ce16a811f02ae11ac10f85f182de14222f7c1f503f2048a2f6c2df0a1e0cc22f5c46b0b6316142bd45a785320a040c8827a8b1316245ba459f8d6213722c9c92f13bd16364fc842116e5162e7978f3106863c5477b8f008b0f3e2c7ce42299efa3d44114457f9e4e3cea2b5cefd1e2d158677e8f108abf3b54775455d9d563afa227ceab1d89112e227844a8ab3383471144859c1a38a2226cde11bed11266f08dfc83db07b46e6413b827636a2113cd911b51070e6c88da28333070c0cc85a71efd070e2248f8c83330664114859f1ea506660bc85931e7905e60bc858d1e5105e60bc858b1e2505e60bc85871dfd05e60bc857f1dd905e60bc84851dad05e60bc844d1d8105e60bc81990386089c73a417982f23ab20ccc559033215ac71d45598aa6158471245538aa6157c70745538aa615746fc45538aa615646f1455383da154c6e741ed837e07b46dc41bf827606fc6d2413b836e04ec6c945358602284a03cc129018a01fc10c80788913207c102848885cf258c3308129107619dc1734447967623ea222cb47142d100e5a389cc842b14d410a4141828216c20b3c1411a3a059c2238d34836f05040db84451a3d0d261a484028b5316a420145ad869216b22f4c5a90b59179e7d48fba8bcb3e9c7dd45e39f523ee22f0cfa71f71177e7c28f988bbb3e147cb45db9e8e08ba2eccf1f1e69175e78e8f348bab3c7c79945d39e3a3cca2e8cef31e15172677a8f0a8b8f3b2c77045c59d9a3b822e0cecd1dc516f60ff8eb682eb38bc0ba45b99c6205d22dbce051c3516d66ec8dee8017002c6e245b38016370a2d8cd1d036d05062d8814119e916c66788d08836740340d94213a01606ca0f0d00d202106968059010829b05346d64193829a36aa005c14d001636ba0a7c1931b2905362d881a5042607840a7814d1ab916c60c98d988b5f064c6cb41b3a01e06ca09ad0010269100e7f884028b5b3fbc20144a39fda128a2d5cfeb09450d267e483488b533f1c1a444519f861142221cfbf088511262d38f7a845f3d64117422b9eae08aa190cf55064211247b1432186423dc22d3c59f0b4e3d3c2248f5e8b4f0c847b6459f9e72164e792858d9e1e162e77d85879dd215fe76984859d7a11360bc8ea883ff39ec0ff41ef9cf207ba0edce7703b5112e73981c282f3089c225844d1ce205e4740444d889a3a3a225c44b1d3905d67208174837338fc0dc41a19c7a0682227ce390331089e2b58227089e38dc2428e46889f113c72a456b9c421586705855f9bea15766ef85599b96154e6da81ed9b4206fe09d8d8e836f34cc0b3413b888e04ec0f681bf1aaa34c40db413b82763602223cd1b088b33c4682414b990a052a121cc83029506ce12181b3088a406a0d9c1b32045090e1218447088a4062223c1b320410d261a48fdd088e3f4a1a4c3491fcd11462288fdb088e3f42228c3491fc9110e2218fd9088e3f3a221c3491fc508be11784491ecd08be1908f74845708ac2248f6484570c847b94229845211247b0422986423dba0ffc1ff045205e47444229889a3a5a0ffc44b1d4907be0f781ff02f23a1a0ffc44d1d2907be2258ea283b7076c0f781791d0907be2268e9283b7112c75041c38386076c0bc8e8283b7113474841c388963a7a0bac1750386121472741c3889e39720dcc22f0372121472641b9889e396a0d0c22b0342121472541a1889e39620ccc229033212147244199889e395a0c9c19303fe053c6ac81da832704ec6c2416782ce07bc0e181b91aad059e09d8d8282970684221814b0332059c0c9845084cb166413245518b3a099223ecf211e46104423e447396de06740da44618252) (q (ReplayFast.packedGroup 6 0x3c342b047e595de195c3ca880e85872bbc16146378c6e2d9a21ac08b08691f8e2098b7e8fc3117c5b347df8cd21c8c37447dd92ba28344ef4435853e10d22dbc5b71be637fa3eac7930b0a14f23e9c011002e060c1768433078d1dfe35886b502c1177e5b38d17098a02a22eec9270efd09c613885268487090c2ef422f845e177a0edc22f0bb906860d081da8327064c6df46ff829a37022efc6ff0bbd1f4637f8f9483ff0c847938f4083df07bc31f81ff1d711f3e0f78eb48e0307bc759432186421c02115cf4504551e8606f87a082a718840a9447d86862dcc05f8825104211f2350c6a116cd1af635e8b668f9b22dc5b546bb8d762d9a3e5c08b010e24bc3b0471b95de28dc33746fb8d3a1bea063c0c716d51b5621983010f8e2d9a34dc0e10d5d13265b788c1099117ee2e785fa8c2320d441b86108b3f20cc332859e88bf24ac34d42ef88de0bba21bc635086d0de626b871a86ab0d545b7434b8daa2dca189c0c906950bce22f837905e60c4a0c5c1870315089e2d782268f8f27dc34f89e48f7f24bc49681208f7701cc5bf47b98eb213823dbcf4304551eb651e8a370ae1035657780d48f4b014c01847a181c2047a3cec61f0c420cc234dc6350d351e6607e81248f2f173c2ba44ef964613ba32cc21b0cb11e4e234846b023d1e3e2d885eb08d2047a3c6c2430bb91e2e0df81ed06fa07f46cf478986da3bda3c3c9f713c91e1679587838e023cfc19043c387863c32306c60d16d91e063738c010dd1195e40a86568eff24c419c86c316e11df63688b668edb1dc44f089f70ed915fe2bf82288ee325543b8477b82721dc61b68b728edf24b40af476d86da2dca38bc717073f24a41cf46c18ae22fa42bb46bf8d821afc1c2476b8f6628ec55c476993ee27aa2c4c58916d51d9e78285d5048617742f085e9026a1a4c18185ab08a23ed47d18f930dfe08ac7a18f2f1e363c041b68ee51ddd1d963aa8121125a277a3b1c1970336047a3b0caef02862ae2033c06702451c566fd8e108d5f1abc38a475d93d230444ef4679962e19e23adc161125a14ca3abc247047a2dfa3aac95b12be04821bac92d12b62782177c37505a60c2c17747538362003418d80370e991d4601b83308e9f0db42ce83c486ab09dc5d6826e82d72dc40b58bdd06a90be617c8b668d5b2544356474d823e0fd4018474b92a21d264fb89e0886f1e4c21a42bd857a2dba1a6cfab1f5a10dc1a647479c0e1b6c704470796d20a040e64465866a2f5c19942a5854a1c1a1f7c4fb07dd082e2c689f708ca2dca103c20704162dfa0aec15d0ece2da238dc4d502462a8438d474588362dfa3a1c58d13c91d067a18fa304561cfe37f8f928e730ce419a86210b1a1b8a1e5c3cd17ba0f2a399cb7307662e7c1d64731950e3074540472f84920cd2230cb73017a1182396c8a30cda1b8a38ecb690a061c72390c835162e2c2238fc00307ce048a38ec04103950fbe18783ee8e37000c092471996ea0b7c03447178d561c564fd89e08e27249c33747118f220af2387c2bb16111c3649185328e0f2cd4584415d82ba2dd210ec21d16d913d627a8516841b086c13342059b6236cc102820d02450ffe39183fe80b3072c02c81cc8d2b27ec4f1406b80d6048a304c8c10c110c1e2c2830687532dcc1d48be507550af635c82bc8bb704bc092410d96e6043428c45a996de1aac26144c98d3a1322248c4910b51090e34a85da8453090c34a822888871244221419982da090c34a814b0c7e06647d043218d2a0c822d7c16d0b5d112e31f844a83b718fc0ed455382da052c2a98e2883df18fc0f745bd8c7e16f20c9c16d0325053e0b6814e8277052c0b6813a829b05b40a64703829605b42a98e2283db05b40a581ec837f05b40a581be836f05b40a581b6815305b40a580a88b6b002c2da45e9892217a21a4c491069116b624885ac88a3124422845df8486177a2eec2430bb908ae34a822a845f1a547a4822e8e03090c7c046ff84863e0a351c6a30d4e048237dc8a30dad1bd60d181a7023d11d623a8b6e8ddf2dcc09086d311ca0f3a34dc69b0f5e181a36fc1af0362047a36ec4831bb6379236dc87910ea049222cc6c308b22dfa36ccb69050206740e546d791821eac44c46d58a3230a428a46d392ae2564090406587c20194091467993ee19e21f4c0370c010f861f083e916fd0efe1b2803d066d0ef61de83bf04591b46697872b1a591b3e5b98ef906861942365cb6f03521b2614c82768d8f052c0b681bf09620df2362c9f70d522782361c36106c62dfa356c9f313c11a66020850f03a91a465b8848f1db919562488fa50caa179c2d684510b6704d42d583030d25002e0b685b30d32367c34b869100151a660c9800a8d2f07f46c542439eee28f47bc416d96ea35446a9824302da2daa121c15d16d1052e34b814b0c42090a34bcb69048601140a546959e9a10847a54693a02606ca348c14f02991a3e28f84f28697066c01a4033808e00cc01842e396e20bd41a542dd85c60b74091468d8242050c0a3468b860228341e841478d6e18d40a3468991be1a1e481853281fb03f4542468580a62dc2341c2f508660f42266c6b30d6e048201ac035006102ce05580b3099902c639280b10dd11a06392861d0c4a19fe60386e48cfb1c9c3948b808cf72dcc0c386798cda0f3a086cc0906b1) (ReplayFast.packedGroup 6 0x37cc7de8fe91e4608746e380a3013a0cb47cd82e50f2617d4207841f0b1a3cdc681897b0da21e2c77c8107064a38b42e981b90e023b1c76e8ef11e0a3c6479787b7045e17842f481350d260c0c2d584511f6a3e8c3e887830d9e3bbc76c8ec31d5e06847138e1f10662daa02dc73115422dd444882df0b0a1e4c19487f7112a033c02d840f083a10642c689e5060204c41b780390dc62da44588b6a826311941b2836316d621a45b785c316ce08e450682570221016e5ba8a950bea0cc401183b316d20a9c56a805b046e2dac0de8b6702a618e4098411184b60a44018813d06820f42067c41f0ea100ce01b83ba80572bbc3fc8b7515de2ae43ad85851b1a053c0a68b6d043a371c6ea85b515de03f406580071d4e37cc7de8fe901f23b4408887ab0f5e1fbc6d98b6f1c3e367c6d38dbb1ba237ac2db8dff02ea1b742de8e2b03721c042e286a70b3a0db43cb85df0fb6041c71381a11d5e1a4477885c91e6e03e476880fb1e4603c47fe80a3013a0cb47cd8ebb1f123b0c76c8b6b0ece3be409f884c800f2bbc07e80cb01e203ec4938867064e2da4003850f16e9001e44b8b6f01e22db45b58b7510d62da407d82df0b0a1cc4550849302ae056c24e8a951536225c5b7892715de03f40658779043a03c400284ab081204443f582cf12862b4c2e7855716e2033c5b3802b0c72026c11881310cfa21c4003402b8f96249c28b85570ac6225c5b785cf0812250c4a284ab0f62161416f8b690f260acc01c8251124e102456984ab0f62225c5b7814900561af406486e916ce18e433e402b806621f4091870d009600ac1e54251910e0ea41d6803308320f6412848878a2e2272193cad7064d001e4578006819f1f2c44380cf0176278244ec2a70759225e3d584aa82b32dd416f81588eb71d6c5b5489593ee25ea449c55908950fbe091803d07dd1d6e58380f11076224c40289030eb522465ba82df11210dbe310804516d101e604d836f00f1224e0788b071076022c443883516de173407d8b6d043a2dd43a7810c9123161424e488f823e0fd41308548911b0114371405f80ae017c11b488b85be0ce22bfc5610afd221e3b0810f95de1efc06580fc81f303e408787308263043c54d83890cfa27c45048130876b0a9c1b683b491072dcc33684288fef2bbc5508ac10ffe0b7c24947db822236cc1be81c31b3e1fdc3f780fc8fb3381c1208e088e2b09146ed8e091bca1c52088c7db0fb203f207dc0fb02221cc231cca0f0c7121963558864910304843aa85328d6313145b38d170da206fa0dbc1b7098b13145b341079bce37ec41b40f181e2041c398421d843a1ac45b742cf8f5e1eac1678b6f043a0ca62ce832890ff16741b687d490fb249c25587af0ec2033c05d89fb13c10b3e167880490f727cc09f853e90ef1c0476348758b0a118c1838bcf0af11c364ad870c90e7047c437c09b078d21b65fa857490d72bbc07e80cb16ea2db42ce890301f60874435821d100a2c1c41d892b0ec21734436486b90d6219c1b685850f2e2d9c26689270ec202ec4fd89e090cf2dcc43387cb027d21ae231886a90db1d3c433486b90d62dbc61388330c0a0af45b3486b843a1734106838306da219a434c83110660482214cb73085230dc28c41b7836e02a43688d1890cf2dcc4f9835890cb22a426345018f6614020cfca83185e2a12059cb670c66067c14581210cee02ca431c18705be19e2430c6e90dce1e0402287cd03951f8e20687e28bb70f9c4e185da90bf2dbc45184c290b32dbc41a84c290af06847088e268adb15b42b3834e8c8b2014313859d0c8909465b482510b76170c10381cc90ab2dd422e8356909b27dc42646798cf22dca428c1570929213e1d5804b07652136336897a82e32dcc336884882a305c40a843218dfe0c840b6863f029605e47a041a18dfe0682225c6ff089506e637f81b88b731bfc2dc41758dfe05d2425cb750b0a117424e484996e62c5c1e748478d3e27ec4f545db8bb6048a422c7ab1182201a3dccb6b0cda1ee2137cb6f053209ba2c1c5830a5918f65b785cd0c790dc61b8895516e512ee0b984ba805f0f4401783c686d3103c1b4840a8d233b2434846d996d2010436c48438d3a228c44c48418c9602fc00183f68a23144451e849489d715d427585728db718d430346cb8db62daa31ecb6f0d962eb431e482f9b6220bc6d948379c26376c226480d9f563eb4551837888e32034405863708e20d42416c49502bb05745b5482b906a1822409cb7502b213ec02ec05d0939054e0ae88ad1026054a412c287100a2c22400c92f1001208649389f30a7d0aae3bc82aa901320ec0bd4805907220ec0904745884a1d12356c9270d59200635b87dc8fff14445ba473b8fbe30042ff47358e6a1cec19646ff9c6a1f34719414d8dfe05343fd8da6829b05346df47fb9b6236cc5e58d9e8d4f3b9c772837112aa2dca1bccfab06f23eb2303c6a70c0d1ad65b58835162e19b40ae88a309c1033e05c80cf02411ac641b8b6a83f71ac435a812083ef07ec0fb8b7e8ff32b0c6108ab88feb103c16f80228f732dac58b88b110721ee23f9c1ad0f2614221a2cd8d044e2da46dd8dbd03fa367c0e1427396de0d1413947f196e627e428a4749827e1d223f4c36d0ee21d245b9451791ca04fc29944f989f2145a3f3c143100512367958f2d091a)))) (q (q (ReplayFast.packedGroup 6 0x138c26c84e709d2139403181b509be0d3c042806116d61f34141866d01ce01dc4fb8071008a0b045b340638d42018c0bc8b6f09c6136427484e513ee020c03a827d04ee0a445b64083810a020c1aa8277016a15dc5b587cd12aa16242c2866d0dce1b8c27f825901b6138203ac07502ae138c26c84e709ca1b042be8581049a0cd401c855116d901d64fb86a102f22dbc27184d909ce139403b80750f9a0a0c1408b6b0cda1b8c1b7807080eb139426c84e300ee08444fb86a102f2139c27482770d822dac2c485850b0219b4264807503be093419a8467007e00e443080e316d913162d58302849b0c845b8421189c6136427384e508020ff42b883390afa16041908b7080c708740bc8b6f09d21394031827d04ee0a445b6406380c6055c10e84e309b2139c27286c10afa131419a80390aa22db20b2c7e30671039e5b784df069e021403081c10506039c038c331066a01c43dd40e784e22db2031c4e5043a13640bc8b6b0cda139c27489f701ce27dc272821d09c61b042c084d900ee05e45b5866d16de139c35080630f9a09f414086e306de0cd41908b7080c71a844fb84e5043a138c360858509b201dc0bc8b6b049a19b427384e904ee0594272821d09c61b042c084d900ee139c274855707fa0ce419880450c320744031832116e10596264807500c6077c262833508ce00fc01c886101c62db2073c1b5069e1f34073821d09d213941a784df00c2138c360858109b201dc1908b7081cf0cd402282c116cd038e5b386a10706154412c80130a1205941ff80e3103e084407344c98d3207440ea86210c311316272821d09c61b042c0832116e101de2be849f00ee15da190c5210d8509c62be85910aed094e2be858116fd09362c484948453251c50687c682f31aac2648b6b162e08a450088a30d5a19b441a84e309b2139c2728951124e27ac27f84e1060205e43d5852704a60a041b4825082f3132435a8b6b114608a433689270f56280426c84e915de05e456b8a37158908a61148b6b0cda228c2648835162e1ad427184d909ce27dc4a884ff09c209c43a58ab70a4e09345b6832105021312190c95113ee19b44518b1709b2139436c8320898b1f1437143218e9e0942138c5570dc609441b7840f066108a65b584c90d6a2c5c33688351146138427184d909ce13a427289f702f21e7c3e284950c32183c079855504e105e60e5871d1119044608884c50f1505b63538111098a0c820a5c6a7098a044437f82290c7e052c0b681791e750e661cc86548d8f044426286c683331a9c08884c50dfe06622afc6a70abd154e26281110aa5174635385d0864b1a9c192413b898a04ea381c4c502221c0a0f6c4c5022207b20dfc4c5037d02a626280a886fb04441be400b8222002c6eb8dee826b0e6409a430387320c0a39cc6a71ddd1cc60888dd48e1b04446e845c98d4e3bc2264cb6d0992255427184e516d61844451820d12a61aac4a7815f0a4d13265b684e509c62dac2e487ab09921a4c49788690df62d9a2bcc579179e15c236ec3ff0dd908de12c82368d9f230431a87e684a3096412846bd843a086c26145c989c613943d585c90d262db4264c0bb16d6087445184c88d2727dc35589e08d231084198468782ae14222e4c09101261efa27fc53b09fe162441644c986f608342648b668b6b059428445b38eea035c54180dd084d158e355889881af035c0758a828aaf10543074517873216b42d944eb8c66209c42244d3946e12aa242c4850341120e3bc880288f72da4020842996d2055c10ac50f0395084610a8210837710f40dd43a98a1e0cba1ccc39916d90d660888dd50b690d067008482860f08dc167c6e718061baa12dc24516d9094642d84b50dc6036e05680da846f138406d853a82a7055c2f8413196e6251c4fb85148223371c10e8dc8821f37cc6ff86dc819716141b9857081770dec2ce80b48173172c1b98306816b21b42b7402b807e0d94232402185be1e4c0108330800f03ec5b6821d01e21d6c003802b016a10a40198b7480b71cfc7d1402b80b6043c015405b81962bbc07e403388c602da015c00701e21d6c07d8b6d043a02e4003875b16da08745ba846301761d6c00380f116da087457780fd16ea118c3bc80fb00562dac42980330d0e04845b8859d05ca016c1ac40bb816e2dca05cc4290b3a0db4275858516e902de2ce82e481470dbc198405b96ce049c23184fb057a051c2e6836f0d82154423d848b035e1422019c3830b9a0af45b3400781f603c4003888316d500ae3d78143027e1a1a003c00715de03f43bc875b16da0874002802b1262043c09480b701722dc42ce836d00661eac3ca87b10fd61fb45ba8b6f16d216143ea850f0bea00e41948b6709a6107420c84650b862834180836506c6044411c40338eb603ec015810f06da2db42ce8b71017202d405d8129125e24b4498800715de03f43bc80f101f23b4410e8ffd000a2b043ff805b01763aec05c80b502523a9c6f9821d1b8e24147868b671a2e177c2d7814d1baa16d4051859d16ce1ffc5ba82e50f2604c420f803282630b2c5ba858506520b7c2ce836d16e205dc5b3800516d61e5c2dd85c3109a22c439c836506c20d8c11c8291027a1a2c3a183b281472da46c683451ba237ac2db8dff0dba16e42de85c716ea13142ce80bb1dce3aec05a81291d4e) (ReplayFast.packedGroup 6 0x21ba35aced90e711a9e0208706867b0cf419746a1805a013c1e54031862200c234cc6a50e91044e7908f2302260fac1f182068d230d7c184421f843e3eb2344c37d1bcd14462888abc8cef0df4226466f854e108a32dcf211e46192c2ed46558886128c18146539d623b0a2edc9c90bb5120e24182308c9f3b6439c8f0089b70bf458440bd96ce1c8c05e84da8c5b2dc4174835f056d18866d88db3040a04b406945178e7e3fa428b45259e1a3c1c292442387a20f3417484228b3f389c0d0457186fa379c6fd455f87a200bc0354555807e0d9419a45259e3217642c5878d0f6e178439f85179f463ed4228851689d32db42ce823889cf047c166c2ed0599138e1fe8330891b0b0439c433786722e6419b40e981d21e6210fc4d509ae048a041cf031e2a12340418f2a83a314ec29c87cd03a1054e10f815289b308345b644c186f61054066840a88eb1afc4f0447193e6249c4f5446196462c745c041fb83f6096a178c6770b3d096e4608475184e131a06cca37166a1c82063c55d0abd030e20a833080c3381c12d8e0880030004238400991860022000c9f700022da403088b116d50186061800116d2138c26c8b6b0cda2c5c17884c116ea12540638b6716e218840008b6901860bc427184d9098212542aa80c309d2139427384d9146e14941788b6b162e19b40008b6915de11843ca866f0dae0182063c9510e962da43168795155e161406c80c70ae118860008b6901861ee44ac86d30c4210da230c00116d2030c17884e309b2130424a8b7516d62c5c336862d0f2a2abc310858501b211842b842f181862dac41d800116d21ee431f82f116e118fe3df874a85e32d9c06184e909ca139c26c8a370a4a2dac41d8835043a2c5c336800116d21ee43ca8aef0c4210dc369880500c2187c17886890db901865b78061019a10541a781090661018639d80610a8212b40928c0508711886061800116d21ee43df45418c361c942a0406180c21b8a2c7c9030ca515c612c812480c301843ce42f196d2187c56b82f0895b060409286330959099e1bd82668aaf21c45c0453796de14be434885e89ff2da4408875f0a6d0e2e3ba8aa3033d0afe1bd87e881872db427f8b6f04361394271838301862dd44fb80bb13c1030e27284e316da13fc5b7821b16ea09c41c189f700022da426c84e709d22adc557892716e214845b5866d116205fc06c82bf0b3a1b0414385810a2a096409280c30dda01b43108355052201c215fcb6906ae0e2c0ae879d057d03665b488150c3603621c5c38b073a15e227fcb6d00022da427184e50f3e22a428f838316ea13fc05d86928a3f087410d852689ff2dac0008b69125e24b443485fd11822d9a27ccaa10a5d11c634f8b66860f02b437342c19d762dc4753848f0c9d08464fb86e282f3096c09141138c96048c079cf2107ce3c8a073cf211e46192c38f80be81cb0fb409140d3903e209c092408f8f7e28344f540779c0e384203ac3ff0dcd00060008b7480e7034c21380e5011d01b62a0836f00c70b3c34886e680c3103c12c400182f22dbc000821b16d90006272817900c22dac031800109d206d427484e5069e1f343368b1712a227dc5b682c70e9e2d9c12c869f0a7e1f1c3738ab701a901860bc8b6f00e613a427284e309ce136400089f700c625443508b71032a279418086ad00ee1d2c497892d155e2adc55a817915de01841b68be916d62c5c336882504b214545958b31022601b406a8b6680c31394274817900c60004350874b156a24b449784e309ce13644fb895116e214840ca86ad00ee2adc4f2858f16d62c5c336880516122db42d280e30e9e15ec12c858100e2011403086e880e7086c5b6406d96e21b9c3c086e90f9a22d4457836f04ee2e0419a81cd037a20a41b3833f08e229b4298406181aa2d9a000c17916de000410d8b6c80030dec031817909c6136427384e909ca00040da8b6b0cda01845b68a0109ca2dac3368b1709d20d3c3e6874f16ce117c16081650c3a254434f806c80c301845b6406d84b20c1a030cb6f069e0a0c3e684df00c202140da813716ce01b40388073008a0ce421082c080032db457784e509d2139c271817916de018c0798a3716d619b458b80751402163c2ce80e30e9e15ec2c087e102ca039c5848aef00c603cc0bc8b6f14022c5c33687e102ca139c2718a3701ce0d2c2ce84e909ca2cd45b88a0116ce13e4290800116fe1e841f1812b07961bbc04f843081cf2c0407386d282cb20e441d86ee80eb2db40bc8b6f00ea139427484e709b2138c09b80e302ca2dc2073c12b0eee039c3d0416589f21484190816481c7038c5b741378b22196a079c51f16e1038e13e829104ed018e0bc8b6f00c6086c5b64063826e255403180f3124e28040bc84e309d213945b68b6b0cda038c079813712aa018c49386ae81c706d41a782c70f9a2d9c108869f01c6279c16786c106da03542c4825881ab1be41ff86fd01a9132679083e31e45093654c8a9f170107460ae81d0826f05e409b8b6c84231aa430a86e2826f2dbc27184e5041903ce0bc8b6f01e6086c5b640f389ca02ec5b640e794fa05dc16640e38f4e1d2206dc15d093101b63f18b7f067201b42054075850601d2018c03900620d1c19a408386863bda031c17916de018c10d8b6c80ef03cc30740758b0204da031c17916de)) (q (ReplayFast.packedGroup 6 0x1362039c07307fd02b656480ac81ab19b4564816d01aa19f458e825882db19b416786e9115e02b649d8b81163a0f3a041c7e1089501d67d58fad065a135c26a843e808b00c44f989270a7e2d9a018cb69008a00c45b8841500820cf438e403196d600c40418075106a02b43d585270d722d9a056cb6b1146020a022c03101062da40568b6b162e20d433688a30a7613845b8866d11460c3435589f70dc60944022840f0bda2dd208bc763069d030e01f83a8810b381c704824102f1020e70f8df316da376c5b4811716ea143c5b8830d0186340c0db83450e1a37946fd8b6f0b9e086c0c788371c4e068416087391e1a123c75d8ea71b1a053c0a687311bd2043c71581b90e023b1c76e85c91e0e3c642c583590b6e05d42de85c70ba217642268b670da2345c1bd859d16d619b42aa843300622c5c7cd8fbd13ee10142ac844b018e020c115822f02a60da426f840b1dee096404281f1052210342098561069a17840b687d11f463ed42288349026a0ee418184a308863ec47cf8f8f1f1105b66c68b6902da07fc079862082a7143c18680c30d3e27dc2e7837b0aaa10cc1fe80df01c20cf419b878f06de0cfc28a86e907a200bc0a9411796ce3e245b68ea71b1a053c0a683590e62376c6f485b71c3e05d42de8ebb16e2123c2e38031146e2dd408b8d03036e0d14386810f1c5606e43808ec71dba17242e88df31bca37ec4fb8b6b0cda0e645b4850f162e3e6c7de87c70d3e14fc5078a09126224bc496855500da20145848b2b0852063c4fb853f126216745b886d50cda3cdc786844d106e389c0d082c10e723c1c78c85d90b161e343db873f1f46179c7da8451069204d41dc83030946110c7d88f9f1f1e1e0c04180c7089615647038e090c8e101412080e70f121942214cfab1f5a2a8454c8aa307fe2e0445a86e6880b381c70487ef0d42090419b812308460e441f3439980621b544fb8b6b0cda2da45ba850f162e2db42ce85650ace15341cc8555092a12740ad855f08460ba4153812307da14521ccc9310a7e2d9a0c7cd031b1a2da45b38d170da204420a9c7250bb504760c78152822b077c1164031806204545b4811d16d619b4451837b16da16745ba83138a1e1aac4fb851f080a02d208ec7ab0061046e10d85cf0169045608a803116d202b40208aef16e22dd4287833d13f21afc0188b6b00ea0454497892d10d2046c451852682371ae45b341158f5600c203acb7116d22db4056804115de1eac5ba850f00ea0cf455c89f908e902b65b58b69114619b434986ab13ee1b9c371892f125a279402280ad031221a43148445022a1eac44c4115822a047437e853480632db40188b6f0436173c05d8b74806300c45ba8b6d16e2045e5b48b6f0082143c19e89f90dfe01d65b482810082143c2ce893108ce1b5419f83470da60c4c3c985c508521d32018cea71c3e36340a7814d0e62376c6f48d03036e0d14386810f1c5606e438089f716d62dd479b803106b216dc0ba85bd16da37cc5778fbd093224c44978b711d76123c76385c71dba17242e8839916d22dac0188b7515de12644988b711f123a9c6c6814f029a0d643988ddb1bd216dc70f81750b7a3aec24785c71a0606dc1a2870d021e38ac0dc87011d8e3b742e485d10a1e3fa46f98fbd1a0606dc1a2870d13ee19b479b8f9b1b1a2da45b38d170f8e1b4434f806d141e282408881071c4e068416087390a4a3eac7d6811715462a8408d807487332b041c286a507322d9a2e2c19703361f6c3b145ab80720cd2018cb6d16de086c2ce803106f6173c05a8b74864737cc708883706461d1a018cb690f622dbc5ba85ab00820a042148b7116de010428787b100620cf44fc86ff0f7604a43c9874c8b5716ac34f8b668b573a9c70f8d8d029e05343988ddb1bd2340c0db83450e1a043c71581b90e0227dc5b58b751e6e0d642db81750b7a2db46f98fbd13c22dc475d8931091e3b1c2e28edd0b9217445b3839996d22dc428785551a0606dc1a2870d0cda387c7f48f9b1e1a3634368839906de1ba43ef87251a2e0cb40888107089a389c0d082c10e723c1c78c85d90b161edc11785e10bd204d40f081b3060616ac2288fb51f461f443c180830fee031a1ccc6d116e2340c0db83450e1a37946fd8b690a1e387c7f48f0d1b1a0cd43f78e111c4e068416087391e0e3c642ec858b0f6e08bc68b8111089a0e623fbc44b0ab209167038e090e8e091412084868733156422580c701061e0c3e883991f1e3e223f7ce071c120914120824887cf0f9c28a46bf93c21afc55c47ed8fa23e8a3f5c433061a130208bcfab1f5a2a7c08b8b80880b10141fd80c306621fa61b786e284f709f413d47e78f26032a3f0c6770ab11b1610d8328893327dc55c89e10d8a1a941c2449389322fd424940c79d4e2dc475d848f018d1d36020893108ce2dc41a380310e9a1f6e13082cc86470c8c1be4307860e1b8a3ddc92d028501c601c807080db19b439388af00d908565b4828104291ee65b783f503691e664f9892713c11e5e7908f230f170f8c1f58b7e842b2da4020821483e307c46cf416182c21d9e0a184a48eb738ac0dc475187da176a061c04101851c8602c8248804b0094033471f9b761c3219ec33d066100c606480308e3b143c5ba4707832e05420c1c18310e51bfe29f8b668dbb12246d946d38702) (q (ReplayFast.packedGroup 6 0x2db411081e703d60a22259ca0d0d7212ca276c7bf13d5139644980c689c716540dd44d996da166c0b9822c89af2284434852689ab089c258871e82d701341b2816a8973149c60984ec896f228c3558526895f28f455c44a7836e129a1f3cedd07cd02b600080ac8957251456144a7844e1c7a252c6a716d1128e2888ab883670c442d54171940205c209ac135036512764518562892f12047d54493843a20d42b744858b122c5c2bc41a19be6068223dc1b903dd059e460816688eb1f3c763422b9e5a08aa137c6050c85084e334826e834b0694109447196de20d445185a88897167436940778106031a002c00500ed111640d881d1701110e05481c2887f3b741cd442b86f610aa21acb6f03221b22215c5990add10a627280ac88333c6c79742099b6208246d94323941a1ae44f240059be62db41918005106d104e355892f125a14da206c6dd1b610aa63b182a881a736c40698db28817005c00987f2880b022c04386ce80db021c03644018022003c3a941ef8b7207ba0bac17503dd0ff62dc85bc83c305d42de4135826a07820d2c13503490f9e2e485d087731724783439b8b923c120c9c1930e6105360a68730837338b40dc43999b7a1c321cac5a516d9063e0c78b7483a308644474141828207421c3c7bf0d190df6402864086b308742fb416582ca2dba12dc25b16dd0d363d486da86931ae44154345810e10d208ec46b02390cf6464863883f707ec225431f89262dd2126c24d1f590c4e3b9819f01ba1402181c7030895087e10f8faa852f0e1c14b4235845a00b411a4009966e002214bc2970f260472056c303062602b45b58a3b14721a8c3d5825b16cd0c4e05686ab06250c767088484820f37cc0834313860602b43d58aef15722dac42f883310621efa181c30316ea28dc5b6821b000e0c4c2e780ba862708a45b3430386062dac05687ab15de2ae441988310f7d0c0e5b580ad0df62d9a0d0c55303410bf605a8b74859f28344f242c1880e138a15ec42f135109de7038e09082e155a0c7c5850af2063c24a426f9362148a128c37d089107fe20c85dc83f7376c381418f82ae093a0b3c6351005054e4938a0d072904f650684cd13c902b65b580ad000e2d9c1738b17146e2cd45848839011f27dc34f808e815b2d9c5b7800704520dec5b6859d02362dd2022c1670455001e00380ad008a0dec0a98b6b027a18442e78b670f56309c15e413d827a2d9a0bcc7cd03a504f65b58007008a02b409e8179031e19b44608b7506f6249c0a9859916d62bbc5b681ff162e2af42528ad315922bfc3bf86d704b6226c10d85b1069607ec5b841ff96da0dec5ba859902360c7a0fdc37b0b321a0c4df89c70c722e020f8c3450e19063e3d5804482f302b40bc85cf063d05e63d5804482db3b6c39c415388ba2dd209ecb6916ea2dac0038045015a0dec2cc866d114604f45b68153106a0c4a0b2c69d04b5054e5b586fb16cd04f63d5804481b7173c3f540d583361542056c04516d61a4c497892d10d21bec5b3407d96d20a040cb847a80e70ffc21586e880e31d8c0a887b8800b0df40028715040901160038b6b16d212bc25b8b6d008a01c40398b7080e32dac0388b70808b011449389f30a7e2d9a039c59906f62d9c5b7821b0b9e0a1c32c851b0a5210cc34186d3078e027c1cd8b6f0b9e0dec106821b0cda280422f834b16ea05941f1854704a61bbc071812b015901c625b859906f62d9c2578b6f0436173c14386590a3614a4219830d0d061b4c2e2807d0cda038c3f1840b02a62dd2022cb6716de2db410d8007096e129c2578b6b16d227dc0388b6716e2001c34f89f716d619b45b78b6d0436129c257859916d216ec29f89e50daa24c4039854b008901ce294851b096e12e425384af16de2da4345802f01aa2dd4022850f0b120ec42aa807280e3036c1c0837f0ec6038c29f8b710a52129c257893116ea01140a8850f0afa1604038826081b72dc434f89f7041a28dc29f87cb125a1b5440286450c7e050c146871d01b5035609e829107220f5c1ea833706ca08e2056c31d0b8901ce1f38122808b01145ba406d811a1a62022c49d1776125a003c00716cd00c651e8896800f2db4018800700da01145b5837b124e2bbc3b587ab112e28f451b8a39041a07ea036c007008a2dac0368a391476173c3d581fb16cd01b600388970061001e5b78045000e28f451b837b0b9e08345b6400795de2da40188045000e2dbc2e78281019a2db413987b1124e2ae2003c03116d628043368007114601b40398a3914761a8c37186150a5d01ce0038897006101b6022806d147a28dc1bd85cf041a2db2036c007112e00c2003c045000e28f45b78a370b9e0dec1068b6c800f001c34f8b66800f00c44938aef15862dd4003804516ce2dbc036821b16d901b65b58b6f0ffe2b4c2388a090b9e283c5b48191124e19b4500806d0b3a2db2036cb6d053209bc13b869b0802101c06f87cd00da1b8c3c780ac800f0114577803116ce2dbc5b580d50f62117c4938b6f16ea05b451b8ac316da1ffc5698ac916d62dbc4238a090b9e2c5c34f866d14020dec2ce821b000e1a6c20380df00da1e3c17e81651611001e34f82fb069e1f34167835d0df22c24003807282db2dd41bd8b6d0b3a046a06ac69f124e28042558847076e2af451b8a0f14122b4c06a836d0b9e) (ReplayFast.packedGroup 6 0x3aec763468f836e070a346c6ab10bd19be002859e8c73217c5b5460f928e1da22fccda70e3d0d1649783448bcf1efc1c284068b6b1c445b742e1917e0b8218dc31b019d166610d8434890718342414575966a252c584456f85220a745bf45698b3211742a7443d861e10f22a2c8150a19150e6ff8e148a6b06844f2895f0f7d0f3649381a0809f22fc4648b80805b00b402783cc8a0336c46d9882310522e02169c77515d62074407428f818a0fd414782d30c1d10ae4fb866d0dd90dc621585010b322dcc2b789f706e22792299c02b0cdd14264a889f713c914062cc831889cf08345f4831888430bb42fc41f3809a07e40f940cd819a2dd2136c59b063106864f18c3913c100a66ed81a080432dcc16f8bf5004200a401383aa84c71dd43f240cd8a0209b413180cd0052108441a8b6a884302d42ce8b6c819b0334280846908d61e845b38b7108421e4c093826d04c61aec273892d10d22daa273cbf5057e15d42ce8b6c884311ac35d883d107e15a4583863f0f7e108429f84e716e514065b386fb16d5139e5fa84630b1a082c0138793056600842fa87ff0d162da2243c7d9090e1d1a066c0cd16cd101e3d58aef15710336066860716d5033635d826d019a101c498876d041a2db2203c407019912d656b868c85471614151443d89f61a3a210c9270d5d03360668b7304da098c1618b6c880b0b7c19c85c90bcd0f263ff84fb15810cfe20f80410bd90b0e2c2836d0b3a15ea12ec33908420972031c63900c509a61b787c30395097619a836f08ce1b9211dc4fb000213ca066cb67019a181c5b540cd84da2db40668263017503365b680cd04da27dc13186bb0a021f1c29f892f125a08ec131826d0a021f1c4fb86bb0dfa12d45b5423b96d6228c1d6886911321bdc2a1876e819b2dc406687ff018a032428784fb16d208ec16a812b16d61a2c41987be84771aec5b380cd0a1e2da43048b6a819b03345b3826d04c60324062823b0d820d245b5423b96e201f416a40cd96e20324062833f019a2dac5b38b710192031435d823b141a0bc409c87bf02560b5211dc6bb16ce09b413480cd16d62db445084e712aa1e642a285810afa2dc413180c904ba098409581550476119c0c3848b0be214243bc88c115de1b5c1618405106618dc43483850f7e14cc09c87f902ee0c0429a433f80fa0b5211dcb6d04920254119823b009e1b0c0dd843d067e0f22273cb6b16ce09b413480c9018a139c1a4820d16d9139e5b88b69042a055c24584e682ab05542da469b9b6636c47038e0900c221e4244469982ba0d5a16ecb730b0a0b7234ac2df01850fee1fd858d0a7d000e030800285ab1e4c08f8261059b0b5416642a38b320a8a311c43316e1125631188b10cda303c24a40038e8e2db400187d902451a36493868a8bbf05342d785de8a8f032401b85468d171e7c2af46878d0e0a7c340892f0abd1a1e51c892d15851a0614f8385158119e63cc8ebb1d4e21da271c5c309c519c63ca8669946e2bbc560465d8f2a2bbc560452d850a14b232cc2230d0d07d60fa815b03a9149e2c2845d0a4d19461b98b72836b2dbc3b181b48c8f1ffc2af84fb16e9191620787428c871e0c1a18f2a8b471cd412641838b46060a320cb730d5627dc451866d046e12d231cc36f0dd5108e2ce842289bb197433884dc82231b1c0888b688c4f1fc40c383308c2b2da401c80588c232d9c34f8a0d05f1028e18780a2878b15e41e2460b8f9a228c1a74193832636c40a6814f1b1a362c5e48db283130dbc0c441ed811209ba047c947011d041e0f681068a8f00442a345ab83da16aa260c5cf0981181e41a86fa82bf021c0af44ff88c628f4577832689ef13fc5b442218a560882205c40b16e1058e18784f6801f003c0b144b7896e2dba0b5c16b16e1084e1098b7282e305c45b9400995ea002206cc94b01b10c6618c856e8c0b0e0411280c500f512e625c8b6e85e3253417844d589aa07c200ecb6f0436038a00cc01d003208122fbc9670c4d179e3ff855e89b72b9c305445788ae136a2edc30d16e1176601f85d8846f0c1c11b44d796de1e7c26b45d986ca180215bcb71056e2e741ad45d196de20d442f44f196d222a43ce84f082bf24ac0af86068abf157c55e4025909e00941d945c989f6222a2e2c37b02350fc65b8830107e22e7415b45bd8e3e12c40f840c386ca030a27fc8b109fd16e64fd86808b632bbc51b871285632dd409182db056116ae083859e8b533cb43c145a582920eaa2bcc57916d516864a887c68b2b0f5c174868a8b172dcc4a886788af31734238456390a22dd21a8c3ab066205243f44069909e01a2137c77704dd078e0f281e306a10ae615c855f987e2aea2acc2d305660b322abc7cd05021b8a1d2cb6f05020e922a9c11f0566151a2a5ca3d15de1fe22a3c6f50f4914ee493869485532dbc14082a88a6f1de411643ad8cda27dc3734049809e01241d642cf8d3e0b3a083c1b70b5e369c38f8106860737cc181424d849a3eaa29acb7106a62f8c15b4205840a12c45b4415393f625740a9452f854e1cca293c59b0ae51256500861f0dc1015e02b8051063d017602e84948a4b0ffc3c0440b86be102a288c3250ba514064a8838289ef13dc1b1846689772cdc33e440b85d20d6a0ddc5a1037508862d182f50975058e0aa8163081507ae5658ac483cf))))) (q (q (q (ReplayFast.packedGroup 6 0x20c43d9849c837716fc0dd43b396e6250c20782df0b4a1b8a061c0c307651a764a2872c8d173be421f43b98d6a0ee2311c9fb02eb249c0ba42ad924e0ab20f5c79f03d512a6254884a80cf103c16f85c909561fd40338336837337cc6fd868b0371172616f8585109d030e5ba850f16e6161416f80c3109e01aa08fc11f00ff2dcc20f807f07550fce23a86228737215c1f984c0862f3abc1cd423796ea118c27d8317046d144e34485c88737144c1cd45df8cee177a345cddb0ced18e6020836f0d4d158e235856289572dcc16f85850765110649c84aa87572dcc16f858507550fe62aa83f90185022e10e8638811302240458440817b096405e81248cb3254458446418e6a0cb439e824c8c47123c21f45c99bf6130226ac2df0675096e5b786b904b5083e6d88db30412083c10243f9926216341fc89e0889f07e4026806e878b3abc26a42e586da118c1e282e4846f2dd45b98585081e1b4a0e7ceb1089d015611b83ac80a3015402881ce8ab306dc3578d8c88f7367c2ac439b87363aec761411f86b2047a17dc5cd05f5119627d85c908ca16343f442fb84362dac17d8b670f5620d4460884285f72dac2e08b730c46118c365859d050e0334106857706fe0e0436f8b6705f611ec5b58463041a188c41988310f7e0afa23dc47b061e13ec2de85fd015a122c36c46238d722d9a2efc31d0c9908961af822488030d7c16d8334868f0fa41a384008b8b16742e245c1843600ca2dec5cd08c613ca2d7cb7106c210b41ad441593f2105429f415982ba2dd42c2815887330b6c19b41b7836e1c7c1cc87fb0d1d0ebe5b787ab04b50ac61d782b08983376c2608df30ced169e2c885970d850f9640b83e50a61167e38f869701510f965348a6d10150f7e2f783df07ca07da1cfc39f0559059e3d4816688831a8c45484408b330534087455d96de1ea412d406b9122017403540a981521c7c1cc87fb088515661fe8da707321abc6c68442894f2da46c584b1094d105e005814d0b6e043c20b413b87fa04ea1cdcedf07350ee676f83b88a8f1f3c2e045138f9e3b22273c7010b8113563808ec88373384c0dc44c19c26167a0c9c1931bd111260c98dea829b05346f5400b829a002a088c11108911136088844c844f04446f341b7836e089a243c1b70b5d02a60548226820f028426a4029820e00a20a8c76302a1005600a855888f719045b542d585660b520f6c09303d900ce364803288df1acc237441d8b322dba134c15d04d10b3618582cc85470db4151441388d619621acc3110a8d0d362098b6e83e31074289415f8116057a007c1a3001d070e04c86c682eb28343aa89ea800b05d40ca8ea71146121c2ae85cd09821aac0028b6916ce1e44304834d06b220cc4188b7516da1c5c09f846309ce2dca002cb67032a3a9c35580050c120d345778833070a1c4a002c55d090e17346c6814f029a033468b80a903e21a2c6f58b6d1be6043c10d85a708f6367c0e180051bf6376c6f244c1890e157418b8623098115760ca86ab11463a9c5b386d7106620c45b3845f0bcd135632b875f0fad05963d58164890f2d9c3d5816488e7369c1f9871e82eb345c05485af029a2d9c23981f10d1637ac0ba88350df505d670f8175021e1d6a239c1951d4e249c38d4421850211ca20bc75b02e90ff605485ae832b065470e81e10dc22dbc0a6814f0b5e363405487911a32230434e88a9098d06560ca814f029a345c05484d50d1637ac08783fc87e7018400c882f090d089616d8466832b2dc40ca822507e62db46c68d8b082e16bc0548d16882f0c3418789310d5e105c0948b67086e108435586930e92253c2ae442180f22dca20bc2b3023a2dd21f9c6bb029a16bc0548d16844b387c0f085df001616dc6ed8de8832b363436e85af029a002c3728b71084203346c585bd082e140c2e6819507e608942d38b6c8dcb1abc6f585b7021e0ff2370c00b0b6e376c6f446bb9bd61a2c08783fc8d17002c6f585b683eb143c0fa441796da10846c68d8b0dba16bc0a6800b0bf62dac6ed88a11bd216dc1fe8df31bfe38547038e09082e21c45b386b90dae20c441987bf0d1604e435d8b728d17283c504863b0d151aee6c68d8b096a1aea210c6dd0b5e05340058e1f03c216dc6ed8de886d70dac21046dd8152345a2dec6dd0b5e053400586e10dba16bc0a6800b0622003470e85471b3e369c2de8deb0b6e043c1fe46e183c216dc6ed8de88dbb02a468b4203870a2ae2100ca370f95044e089820104061e5a36dc1fb018d0ab64fd86ab034103a627d88130e5d02ae1568777101602ac07446d396ea2dcc16f837300d11b3e16f80ce89432b2c2504267947a28dc13346cb92a20e0a297cb7306da14ba364c5790e9d157651d876082db05b475d855c8aa72db410d847116d5090608f80390aa50636120818c84331aac39641518432054408f467f8cfe1ba218cc395166a0c62363c0a50d9511b679089bf1e4509b6236826c8d7f3aec5b8848f0b8d0f8616d8122841f083c1f043cf96e600040c383ce869b24a41a646bb867e2dd20a3c7af125e051a239c19d04e506b60d685cd08e51abe6cf84b10bf11a9e35582108bb724c42ed874a872727ec1c9446f92ce1372119c7b50e9100b65b68095005a08ca132c017002211bc1324583920e2202289c2830b76144c2c145c18b82) (ReplayFast.packedGroup 6 0x11dc23c886082230944258869b1b1a0442022cf0d0686011213ac69f16cd088e0ce84fd000216f20fbc4610a2907d66fd866e83d315bc13d8b7e83cf198416440938126253c38b41df8ad6190a0eec3430831014e0c8830d00a6038432f416f8d3e1e6422f816e83af189409241c98d3e1ab20d4ca0d09d9068e493853b05721d74352895b053d05ee27d830f05b60d7c19c416f95de249c036894f070a1d9a07dc795057103e61b2880d0e460972078c0fb01e203e209ec67505f103e648280f909f104ae1b781c8823f037c07082f302a1045606f80e10fcd0406243855881ef112408740f58286134a067c2df16e900ee26687dc801f2dd45b880cf16de003c5b48191050203d42dd85c303ea143c25283590152031430283a5007609241ef81df03ba0ba416d8691099e07dc216835281eb033c0078b6916de0a0420e8b6c815301f416a404b8b0214b2007cb75019e2dbc07a8b6d16e2036c79b848f1d76249c75381950b8e0d64497892d126237cc10d863d1f7a167414c811f08fa2d9c70f8ddb0096170c2dd8f8901ee04ac0d1811d02de11ac00785f10f7e133409f8d8b046a08b41248d17013e02a40bd85991bca1d6c6fd81d70246013401e816b05c6180428e8f9b13f2106c09e89e50eae3c341f88857078220ec2ce821b02023bdc1928473092e15ca07bcb6f16e20d642ce821b0532098416a80c50c0a152404d8289035205a43358249044a048c026803d02d6180408a80f68097033c5b780f516da2dc41ac892f125a086c14c822309de0b5451b88050095075e5b882e905b6089415b847f077a0c2207bc0f700dd06a65b7821b0c7a04a4577868681eb03d45ba41058d66202207ac0cf16de047c5b680f516ce173c0828b67019e2dbc5b6821b0c7a1acc35b838515de1fe2082c105025604e41a28748820b2dbc5b8835904360a6413082d5018a1524144810503d209e20d3c2dd0f360ae2080c59d06da01e43ea40f5819e2db45b7821b0532047c5b383550446069c13081a915ae19ac5ba84ef12a210545b882d5018a18140f38549051209d407a810102d2075c124832f00de0f82277c59d16de086c14c822304c202d21a2c8b1068a184c37c842a85bb0ae43d1887a823f033c16e8b7516de2dc42358469023d0b765ba80cf16de2dcc5b68079043618f42ce854f146e2dc457787f91262249c16e841f05be0efa088c11110ad11f61fe8d1688a33ef422844739d4e0c5c23e41ab9be616642398542835306a40d5855e89db1a7c29d44b98d6e164a25ac95d0ee2149a19dc36108360cea1dac5850769088e5b781a304460d52246c9f5116613ba15ccad7124e0ae21d7cb17146e20142ba40cf819e00445b38229091a033c0088b6716da17ec1d7448d819e00445b382f1141a1ae44a3848d106227dc276448d96ce2dc45b480db09710ac65ba850f056111f624684b482bf2dd42c28718819f00445b38a0d0d72033c5b48b7316ea2dc4260853b16e62d9c35c8011019e2da45ba8b7109822db42fd815f08fa188a1a4c3730ef5033e067834916cd047e1ac8b73049e047a067c0cf16ce2db445085e90b9a16d22f4cb7316ea0db443a4517898a04d225acf010b5a3c543c685b70a2d033e5b9836d16ea2dcc5b384b5083e1ae43cf84ab08de01fc5b880cf0ffe157c497892d10d21822067cb7505be107c2c280cf00d6178e01e8365065d033e16f846b0f260acc067413b81521a5c09d45178bc21edc28b45d78bca17541688f9a8b933e3c2e445878b0e3eca2eac73f0bc5172639f8fa48b6f3c6c79845ad9e32175a2d2cf191e61002e00585b68b473fa42f445839fd216b2262cfe90989158e2c18120820f029408344b989722dba0fac19103e911be2e48b72837714840dd445b8d4a17da21ec86516dd104e22d843c83db02340f6416582ca2dba088c22702210dae41d846e86170c2c1b54197832e104a1acc00d06b10fce1f98b70844f06dc113413b82761c7a25cc8a10f3e12e226ac3250ba9131e28784d4876f158c5ba43af85e211f4047421993ee086218dc5a30e6e19020afc6ab11461ed40af87fd098d0aae16f831a80230aac5ba801116da0bec5b840839b16020a155c16516cd096e43484b6802300445b388c10df6169441987bf086e179a025c12905120aac3df401196da012c5b3801116e61aec2ce8aef11821eac24e85a516ea20cc2a787bf076d05963d5825a819b28244f789e2809705945b3401196ea2da41d7819116da1aec10d8b71019a1674008809b070215241e580b50292012c2e185bb04aa0f7c0e988a30c710ebe5b386b9075d11b61fb822086d310cc1868368888b1044236844488fb20c43d984b6888b111423e40898cda27dc044874887b702541ed83ca85bb0d645b9841f06da0b5400782dc8d77181c5b3444f8492113c09146af823a09820fac281008207d2353c95105362792351c1290f7d070e70481c31c0d0a6e58b865916560a6a2bfcb731df20d0c2bf41d986da0a9c1e5411583b20452260c041083e0b7c19f83a997c20ea214bc2970169020e22180828033006410f425184a213020b6c16d1e01167e6d3859e876725141d945139be6144a344c889157116fe336863880cf019c5b94241947221a200bcb7309561a54153401586da005c23480148023047416a8011048106e634481b88b4b)) (q (ReplayFast.packedGroup 6 0x19f200dcb690d3e02345b989f716de086c02a859d16ea02d43b88ebb13ca2824507830107020dfc3b18b71091e3cdc68184871b1a06dc0a6800b1e1a001c7cd86d11dee387c68b86b1044e1d6c0f786bf1f1202440398435023a1abc3e682b3022200e434283ad0bfe0fcc316872b065a0c943c685e106b2069426283a500b61edc283864b0cb6006c22740739b1a340c24381b7029a1b4468b82270016387c3ad81ef16e627dc05a87710d7e3aec4f28a09141e2da479b8f9b0cda3bdc6cf807316460a1c58e82510a0216ac6ed83f306060c94329878d013901ce6cf8d03090e06dc0a686d11a2e089c005875b03de2dcc4fb86bf1d7627945048a0f1e6e3e6c336825900e605bc75340739a06121c0db814d0da2345c113875b1dee2dcc43b843f064a1e3404b80a10c2e02fc45a88af049a01ca04ec64f0bc23c541ac85a507cd025e24381b7029a089c3ad8877087e0cb406985e10b560d6432681a50c9e131478a83a50b4a1d02048c50f16e627dc786866d1dee026439285b9060e218475388b5115e056c43b824d01ce0fba046c69f00aa2dbc2e28b7480e7340c24381b7029a1b4468b822700161d6c0f784e70a221e342f08359034a13141d2805b0f6e141c21f8ebb10ed01565b98b1712a228dc6c68b69000e3e6c5b7821b0cda01545b48b750a1e0dec5b98b1712a228dc2ce800716de086c577866d16e2025c2198b690a1e0dec5b98b1712a228dc577866d011a04a4048883b0862137404f83cb0fa60f1c3b18177015a143c5b989510cda026404e872502e227dc43183ad00e6182c1b782c0815b27dc43182590a2a04944df87510b661dd41fc88b5115e0bdc49384da812f02b45b4850f16e625445b7821b15de026404b87250c6605c44fb8863075a19fc3e6836f015e0b0408140ad8b1627dc43187cb04b2145405689f708662dbc30b87df13921f341b7844107960f44160809b05da045a056c125146e2bbc3ba837d01da29f417580d71606037202ac5090392162c4fb830116e2061c3e585db01de09640568805081618845ba850f07f2060c6cf84350f9a01520c1cb7313ee2dd47868ef71c3e340c0db8487082e2dc42478ebb0b8e16643ad8679087e0c940e48ea70a1228245078f370d1e144c326864f1e2a16943db822f03063c3477b8b71091e3a9c75d8e1f1a0606dc34785130c9a193c78a8b730cda37cc3688307116a22bc12685e11f12016c1d284531f6219242d485611a2e1b6a0c1c0750cb617843c287ed074a114c7d886491f11037606e853882070d3c3d88102823f0cac143410396de11cc26f8299100d001e003810316e608a45b785c516e9040e0038b7301c72c5c51b82e70aea20e404740078d3e166c5b7821b16e619b408180071162116c4fb83ad0e762dd422e828707060dc412c86fd0df2098c092400796de086c08182650b362dcc5b48b7105ea11dc4fb8b7508ba02d410b8577050e0e0c1b88381056619ec180876306b6001c07185af04a5040e5b98951146e2bbc08182ff11621fe45b886d5023e2dc417a859b06f60f1c04f832f0f7d047e284863f075a1bdc197410396e62c5c4a88a370cda2dbc5b48b7105ea1b54225847d16ea1174287821705aa049c01c82e302062dbc17a844b042e0b540cd845d08ee166c10d837b0d06060c08f813707c60a0c1ad81e882072084284874b0b16218c20083f9141224b4081818b0762201447c81231612100c09683ed1656272a23ec931061a1d2a23bc52908ed06fe0c88d9e805306fc09d85130052387c0088d9e88f3230443485fc88ef0a74271435b96e2146c1b1835a88e706f446084de88bf2db410d829909b1116e4588540857319247d8843c84570d0c3c286491e1a3be415c83f30ac2161c16e822b00b610f62f283cd08b50ef61dc864f08a207741de435f96de1e7c21e414b874a052c1a98fb106be04d222dc35f06a604d2229c35306be0692228c34309a911366cf830287df14443c6843f07dd10661e283b91d7619321dec78d0f6e0ef21f0c5e10a0e0d643db83e102690ef602d85d5077a0e9428b43ef8bc2141c1ac83e78f6e06941f0c05b07bf0e9426241a7924e069a108c61b0421066623d83fd0b3d052e0a58f9103310f367db8450877b3ed42c143a59f6a11421afcfbd0ca90d667de85a286a73ef42484325864a16b21a0c3e70ba5089e113834086971ad478142e386960b8a0bdc17b07dd04565da8114835706ac5b64217842e1c1a1a2cad509190cbe41d845a83e7173c09c4001874600020b9c1730a5607ca184c9fb0799077e06381de8223376c6818d8d036e37945b4811116d50be63038b66847f280434e42099b6236cc104823e804b009426342f38dbe104a174c63b02fd0b8e313851882a317d40a842118c660842139c6130c3104ee09d810083072dbc08f82f30e0e09cc0cd82f50866060a16cc7ef010a091416c872504b9041e30f88b115ae1e54083421d96de08743d584b685bb3c341a1850685b71c1425642c99a062d9c68b86d108990ae6786857e84231c941b3854483f319b410841119a0604420bcc31b0cfe187433f836f065a01d433381f902f21b9a088c1110ef907d66f98d03036e345c358822703e90ade1138dfa83ef1a7c5b341d796e6114c0fb417196e605c43368a0111d6075a13dc8930d3607ea128cfab0636) (q (ReplayFast.packedGroup 6 0x38406f878f16e902765b38723027902667c4800a812f173c3a4409188d20dfc166408d8d3e1492039c7b70015014e22e817308d900765b7821b0532173c186819100a6143c26f841d003a0a5c06f8283038e169c2f98334800f001c5b3406f9e2a1e14005c5c90bae0d64005813480ab20341ef404d96ea3e2400d403f8bb21fbc1cc8084800f001c5b6402f95822af44978384803717242eb8359034a002e26283a5079a0b447cd8648800f1b445778b730cda3bdc70f8b6f1a06121c10d80070b9e05bc79b82291d4e1a7c4fb8f0d0b3a2dc475d848f001612c43ca845b0c321e0439d82731f120dbc395832d007e25444a9894f0d020e143e487f91b16129c4988599082e1d6c2e38877087e0c943c6802f017e196c00d836502d601340f2806e805f3c3428387b70baa0d6409a84c5074a17243c28f151a2e00ba01fcb7313ee1a7c39d866d0f020d143c389e1141e1bf437c8931007e0294131403f96e619b43c086f90dfa1c9c394845b0f2a2dc457783ff017a0e242c48b17163a118416b863b09420a2c4078531147a0a6429b83670ae60f041f8402f8c9e00a4326400b96de001c2e78b7300aa254470f802f16ea0264050832d097e04bc6c682290d3e3c3479b816f0b76170c3688ef71a06345c35880731dee3aec5b8848f1d4e387c68184871b1a06dc0a6800b03c2171c68b82270eb621dc21f83250d622da42878b7316de1f3404687b7045e3e242ea8359026a13141d285c91bb60444326864f1e2a1e142d481130cb6158401f80c7039a06fc1814073875a07e4395836f1f123aec5b8848f1d4e340c2438d8d036e053400581e10b8e089c3ad8877087e0c943c68b691bb60444326864f1e2a16943db85d506b204d426283a50b921e142d4864b01e61584227809080ab2dbc00385cf16e627dc34f89e1125a24bc3c38a09141e00bc05280a101322da4114816f0b76170c33680550f9a09f42ab83ad03121c9c314862b0806111c0c583a70a462c7423089cb02661e2a02acb7316de001c2e782291e1a3bdc34f89f71d762dc4247816f1d4e387c68184871b1a06dc0a6800b03c2171c3688d17044e1d6c43b843f064a3cdc017809916ea3e243c689e1126201cc35886d516d202841968775097e070c2dd85c315de02343db85d506b204d426283a500b63e6c17a8217012e112c16a87b10072074c6ed811303c6367c02a409796d22dc417a821708960b540cd803903a6207c0f1838e811b3bdc2d28f150c9e0444326402f800e2dbc2e78b7304523c340b78f370b76170c70f8b75005e254475d8b71091e3a9c68184871b1a06dc0a6800b03c2171c5b989f70d3e1b443368ef71a2e1ac4113875b10ee10fc1928f890f1a023477b8ebb16e2123c7538d03090e36340db814d001607842e382270eb621dc21f83250f1a2da45b982d108ba376c088864d0c9e3c542d287b70baa0d6409a84c5074a17243c285a91e4203cc4208561041e0884048408d9f3602343e683070bfe02fc19683e0811b2da42878ef716e6023405f811301ce1c940ad812b0cfd023668184871b1a06dc0a6800b03c2171c36882270eb621dc21f83250f1a141c3db805b0bca0d6409a84c5079a19243c28f150c9e0444326402f96e62dbc00385cf13ee1a7c4f0893116ea3aec5b8848f02de3a9c70f8d03090e36340db814d001607842e382291e1a3cdc368866d1dee345c35882270eb621dc21f83251f121e34039808d000e2dcc5b785cf02de08a434f89f716ea278449880731e1a3bdc75d8b71091e3a9c70f8d03090e36340db814d001607842e386d11a2e089c3ad8877087e0c9479b8f890f1a1ac43c38a09141e2da428785bb0b8619b43e688b5115e09340178f9b0bc20d6409a84c5074a016c3db8507017e111408980e70e4a18cc058850d02b604aa046c3070bfe02fc19685070f6e17541ac8135098a0e942e48785011a3c52048c44d018d023632781110c9901ce5b88b730daa2da428789f70cda2c5c431854d0ace159428a84290aaa0174211840b01c900be7868ef7091e3a9c70f8d03090e36340db814d001607842e3832516de173c79b8f890f1a2dcc36a8b690a1e167417a845d042e112c16a819b0c2a0444073864d0a0e193c3db8f150baa1e142e483a506a604d426288630a9a159c2aa802f0561015668184871b1a06dc0a6800b03c2171c2cc875b10ee10fc192878d1be62da468b81f50c9a193c78a85a50f6e17543c285c90295006e21c8c050301001e0038b7301c608a45b785c516e9001e0038f9b16de086c3688ef716e6387c68184871e1a167400d87951162125475380551b16129c0a6800b03c201cc00d8055000e2dbc34f808c80e73cdc34f89f7075a116c39d8b751f121ca4393832d00e602d43b889e5141e2dc475d8d17091e089c2e3875b10ee10fc192878d0bc20d640d284c5074a016c3db850708220ba405f407396e628dc039408d8436099c1bd859d16e627dc5ba811b00e725445b98b1711621e54577866d0f0209cc42482590e521c9c1ff875f0eea05fc56a8acb06ba0bdc54280ed01d620140c24055803622c43ca859d16de086c5778b730cda1a7c02a869f003622c43ca8b6f04362bbc5b9826703f21f24560405593ee0d141d681f90f8a1f245608a3d146e0a1c1c182590a2a279421383ff0232283c37e86f905a6) (ReplayFast.packedGroup 6 0x28dc577867104021fe456a8acb00c5005e00c8b71091e008c79b8e1f1a06121c6c681b70b321d6c5b481fd1d4e001c5b386d11a2e00a400b87b708320b7200bce1f1a06121c6c681b7082e3a9c2cc875b09ce2dc42478f0d000e0d0c00c8b6903fa2dbc5b386d11a2e00a41e2834100463cdc00b824306da2db42ce83db16d207c410d848f1e6e3a9c1a18f0d05323aec3268b75012202d408e85c30072026404d82890f0a0f2c0b48f15054e193c34a83911df1005e003834300463cdc7868ea716de00645b88b671d76340c5b481fd0da2363468b80290c9a123c02f8ef90c9e3c543c28e1f090e06dc20b85990eb6139c43b8341048628dc1b68b6d0b3a0f6c10d827503220a64577820116ea0b7c2c2811d0a1e02940298f9b0fda005c4988555043e3e2415c401795721d843d38965002e14fc26f82c30b1a082c01382b30041017e5b3836d16da16741ed827516d219b458b89510b421d2c2ed86d50b2a24bc49685ef100a2dd45b6859d06da086c5b481910532143c299814102d2017c0ad818c80eb016c022c359074a131409a4023800e2dbc5b6801916d206442e782c701c2037c0698b748033006407d8b6716ea2db40038b6f017a01145b8848f0d3e02c470f8d03090e040420b85990eb63a9c273800700322dd416f858516de2db410d8f8911621e545778df315822ae425083c912623aec43b802315aa1a7c50688b10f2a2bbc207858d0c8a14d430b84b50eee0e3c0cf87bd0cae2a6c33f84bb01f9008e19c879d00460d8410887ef03f201d477c80bf1e6e03942e185bb01ae3e6c1de864d10ae376c31740e586522db206ecb750a1e17b40e283568143103c05040d796da086c5ba859b0952212c1fb84bd052208d205fc93113aa0dcc1a840b1803201143ca8aef146e0bfc55c87bf05ce2d9a022c0190f2a2bbc5b6800716de011456b806f158101165b380191f12387c68184870202105c2cc875b1d4e139c00383431e1a12c46cf80bf1b161a3c28983c516de2db45ba80bd0f2a2dc424783411d7619341dc82dd03b62bbc55c87cb15822b2c56a87ff05be37cc36880630b8a3cdc022834b018e07ec68b406f817a2dd2022cf8916ea0d0c786804500dd018e34f892d126222c417f82bb100a1efc33080630e521c9c05840d384361e4c16140bf96ce3a9c70f8d03090e04042cc875b00321e545b7800716da2dd405e8ebb10ee143c5778ab912622dc4015841709ce22c46f9869f017e0b6442b8ddb0c5d02fe34f8b750a1e0b7c7c483431e1a22c43ca8aef0f962ae456084a1126224b45b88ebb15aa1f243e0848f0c9a07e41a083b91df20b7432781db008a3c541c78777024219840f380630cc627c44ea89d31e6e1e140058805016102f651e8a37043602da058c35d067a115a055c58d0be9006600c8b668143163429a4019814200643688d8d16d2387c6818487020216643ad8417000e07d42a380ab0162345c6cf8df31a0609ec6ed82c8816306a4057c2291df23cdc7538317039e05b422881dd0f6e08bc1148ef91e6e077c04c40ad8436149c25a82ef042e0ddc16782b30b1a0542055c01916e20c345b785cf000e0dcc20780a10d3e2da40f88b6d04362bbc5ba82df0a1e161408d81150f5a16442cb84df0f960a4436185dd066e2ae44fd87a702e9028600c8a0d000e1a7c4ae864504020b9c0a98b3501c628dc5b78b6d04362da4577809d00a21f743b289310f4e20e4146871d16ea0a940ae845510aa15940108473015501465b785cf000e0dcc5b88b6d043616741b480e101be1e3c5ba401996ce02845b780190b9e3cdc003836d16da2dc42ce83db091e1a7c3688d8d16d2387c6818487020216643ad841715de367c6f98d1703ea151c028892713f613b40b78b751f123aec50785951df215a42a78475040a3e6c51e81fb08821024329867f15a60c6c1de409981322dd2028cd03090e040420b85990eb6151c2e78f370b860db45b6859d07b62da40f8821b091e1b441a18f0d1b1a367c6f98ea7078a10641a082dd0f6e08bc5ba854f012211ac01c809b07960f5c10781fb039e3e2400587851e2a031c1a5403996d2143c16f87d50ec60acc01c81b3080200ac1b0836304921854028824b047102865b780190b9e1a7c5778a3701422dc40038b69003208042b28b6f0d3e2dd428780ad16d2143c16f830b16da167410d812912ce0cbc052876307f2027c0aa81d8815b005c3d388390d320a32050c92713f60e5c1c98766802f143c16f85650a9a173c1b681f116da086c34f82bb0f7e18fc1fd80170956056c1ea83d9093e017c265856e8033001c1b68b6d00322dbc10d859d016a2dd200cc2010d3e2bbc0508019124e27ec1cb839302c100665b78b6d0436001c5ba82a31f3616741b685eb01423cdc70f8d03090e040420b85990eb61afc5b8848f1e1a0d0c75d8b690da236340fa84750682345c1ed869f1b3e37cc75384190c9a0b743db822f014a3e2402d80190a1e0b7c5b6859d06da07c410d89510e9618fc2ed86d50f4e20e4146853302ba0c7c02f84cb09a20a4414e81ff0add006677c864f1e2a1e141158649018e10f40fd80191f6102960488b690a1e0b7c5b6859d06da07c410d812912ce0cbc16a876307f2027c01c81b303b20f2c028836106c60f642b7822c81432db42ce800706da2dc45b7821b06d2)))) (q (q (ReplayFast.packedGroup 6 0xc3c577800116da16745b588b104362dd4048846305ca2dcc4fb866d050e1b2c33d851504b208ec0d881af0dbe09842a8809b146e1b541e983c702ee16cc0468b6680572dbc238821d069a1aac15f82fc80032dac01588a30d56001c0008b7316da1af40198b74805700045b98b6d16de001c2e08b7480032db45b58b71005a00041bd895500a2001c17d8b74800300b435589f716d61cb44518b710cda2db42ce800716d2140c00085cd17ee172c2bc86bd098615cc41985890092024c4a7802b01dd01461a686928093130c4198831024215745b34001805a001c5b8830f16da2dac3d5800108c62dd2000c66d13ee16740038b690a06124c00084b6805b2dc45b589f716da16745b48b6f043600b41b6895516ea001c2e6830f08c6088c143867a805b2da45b58b6d16de2dc4003850313ee19b4187800108c62dd2015c3a3073a028a000c21b16d206742e6859d090a13cc365857b00020f3a013c1990891001e0038b6a80331edc00c400994160022008c5070b4a3c84791864b1e2a272420685df0c9d001e0038b7516da00445b4802b106a20c441980270d561efc3cf88a30a3e152c05b402b96ce001c45186ab0dad009e0038b730432184c2f34011800e1eac003802b16e200b4418883316ea143c00880070d561efc0d089f716e6161416f83b715de179c2578127049e009a01ccb730bea093c5b982df00720cda016c0070df62d9a015c0070d562dd4024883110661efc2af8b71061a014416f858506e6103c015802d02b62bbc25140518092001c418883300222dcc0478b6680932d9c00386ab11461b5a022c4af0d461e4a016c50f114600b42df8330807311bc124402d8ca2019a015c8a3047e0eca014c2410d110046015800716da00a4008800716da0be42e28b748023001c0088b6d0b3a1aac45186bd0f562bbc3368219075a0dbc0168007125e24b443486fb16cd00b63a586930c8e12bc3b58abd057e04e41c1853d012e0224180825f04aa09ac2c480a716d200b40e6826909c2109c44280c10912201a014cb730052101c037402b82ca2d9a014c92f125a21a437d8b66804f068418489f70b1a030a00cc22f0131005e3548272801717542e48044800f002c4fd8017000e2d9c5068019092a19cc0a481a3081e0dcc1d58b7480332d9c005801702a62db400c800716d206a45b781910436173c163811516e90076498864680173e247538b71091e2dbc00b801d0b9e2d9c70f8d03090e345c368813b0b321d6c6f9802b1b160adc0148b6d0d620e6c20c83c5000e006414c821b16ea009c20b84e704523be434f8a0d05be3cdc3ca809d1d7619343278451007207743c68f9b0f6e117c29384b50016027c1e182cf0c223c5439286cd0f0a13dc1c640399df216145b683bd101a02541b6859d007100ae003801716e200745ba802916ce01247c48b6f16da173c00c82990436009c0568f9b0a1e387c68184871a2e1b4409d84171d4e16643ad84e704523be434f8a0d11620b7c79b848f15de027475d88770ff201445778b750a1e340c68b8b670da204ec34f802911622dc45b68df3000e387c3fc893100560b6442b8ddb0c5d0146498864d077a0cb4392821104b90126287869f141a0b7c51e8a3b06ae02840e283a901b9009e114869f141a161416f8a37166a25742b3855b004e0b9c3ee86450ffe24b43df84ab0d0e0a7c15783dd14f20af201cc0490c1900a67c48b6f000e2db400b801d0b9e2d9c5b48b7516e20b7c2c2850f004e02b47cd8ea71c3e340c2438d8d036e16643ad82291df200640fe86b10a260f1434f8a0d082e139c79b848f1be602740578ebb0c9a0ef440680611126376c33b402784521a7c506895d0ace15943ee8645126201a200ecb6f16da086c003801d16ea161419440238bc21edc03a4021871603c4092401d800e2d9c00e80cf004500765b78b6d0436001c5ba802116da2da400c8b7516de0a6410d84df083a07dc00e402196da1614194401d802e2574287800716ce2834071864500a21f7449880210bda07041ab4017802e007456b89270f2a157a00ec01916de2da40c88b6d0b3a001c1b6821b002e27ec493829916e2123c13a8b6707b62dd47c48053004e3e6c6ed801d07260e5c07a401d9a0636340db8df30c5e005c29d8a0f1c3e121c20b85990eb6249c35f8ebb019a3cdc5b7800716da02f426d801916d206444fd840902de2b4c77c817904ee215c16484751126194c1de401780522dbc0038b750ad23e6c5b685c51e6e086c05b80bd05be387c6818487003a362c0db84171d4e16643ad84e7002e2dc42478f0d06863aec43b834106da16741ed8b6704ea22c457784b10f2a152c1e48f8912621e3401c85e106b204d426283a500b61edc16e84190a261ac201cc0f9043d00a600b8b67000e033c011402781220db42e783690bd61e82011c6710ffe008a00ece1f1a06121c5b78019002e2dc45b386d1000e345c09d85990eb62db413a848f11623a9c75d8877004e00a4577879516ea007405e8f3715821edc3e482dd03f21a2a014c0271c3e340c2438b6f0032005c5b88b670da2001c68b813b082e3a9c2cc875b09ce123c786834316da3aec43b834106da16741ed821b16ea0b7c00e850f0ad202dc79b8f9b0486152c7c4893100b615542f2821f0089009e003801716ce033c5ba850f0047) (q (ReplayFast.packedGroup 6 0x104c5ba400580061eac00a8b671182001457784af125a28f43e5886909390056002846316e9001600a8b690082003c57780030f562dcc00d8b670d722304002894700320c8c50682f10966309c2c68139097200bc498892d0f7e2aa43ff833101660c4c0f68187052a2174086400596ea003c6cf801b1a2e009c23d80250ee22db42ce801516d20a04020800316e6086c365826b15de1eac4a9802f0ffe072c6ed810f0b8616ec252811316ce13ac12f85731e1a36342218b71091e3aec7cd8ef7000a01f42be8481091637cc7d58f890c5e008c57789310566101c04d83850a6e059a011c33b0412081c0dc8677048a0c74011402596e6000c00d8b6711822bbc3d58499125e24b4434849c803b086c13580d48037000c5b68b7105f62dd200ac0031142003c57787ab002a2d9c35c86d7106220cc01785e7028e18d43de8844802b2db45b880150005006635c86d7141a0bc441884b90ec9005617d8b748017109428585bb0095000e5b8803d0006005400c8b690f2a2dd416f841f0016006c00e801f01020ed200ec03d00062db400a801916d2002c20f8b7505be2dc45b38a0d003a1e54577801b004a24c45ba841f00f202f41e4802d96ea161438c86cf0f250096577879516ea161416f87f90a96191c51c8a3b00d613340f98349095500760018b7516da1614362401b877e00742f1401996e22d9c5068b7509da130200ac03d00062db45ba8aef00f216741b6841f10fe02f401b8b7107b60c4400a8311006e107c140850f033613042638927064e1c8200acb6907761972008cb690a1e0104140807d0b0a0b7c20f836d002a01fc3b182b303a60164012400b924e18c2001cb73000608a45b340039be6387c0078d9f0016006c0078e1f001600b45ba800f1c3e00f45b98b6d16ce002c0088b71091e3aec2dd85c31e1a3e246f98ef71e6e367c68b83fd08f6009c20b810f0b8e1d6c0d38ea710ee10fc192878d0006141c3db801910ae376c317402d80a6345a00dcb691b1a345c23d84430cde376c317401996ea143c0208f891c0e38240e18247047a01843f7887906f217541ac8135098a0e9402d8f9b003224c401f840108361d1404284bd0936081c282401995de1e5421b806d0405000e7908f2301e6270c00188571bb618ba008c00f1c3e004414080531a2d00465b6859d043602d41bf83811c3e003c68b805300aa019c1fa400b96ce3c345ba8ef716e600f470f8f37001e367c5b88ebb091e002c140828504fe042c0848b691b16376c258814f032617e40d584170eb6171c1f980110b86069c753864d0c9e3c54038878500321e5c49883630c0100665b98f2311621a7c33689f70a7e10dc04b896b0eb213840688aef0ff10046005828116d2006c68b400b96ea00f45b98b6716e2123c75d8f0d1f1237cc77b8e1f1e6e003c6cf804d0b8616ec0058b75007a2dcc5b38b710122123c75d8f0d1dee387c79b800f1b3e069c75381950c9a171c3278f15002203141fa8d1700ce11ec0138d8b021e1d6c1f980710f0a16a47908f2301e601bc2b089c30059004677b803d16e62d9c5b8848f1d76003c0d38ea70c9a193c0ca85c71e1a387c79b8d9f00223c3477b803d16e62dd45b38b71091e3aec007804d034e3a9c326864f1e2a024470f8f370f0a16a47908f2301e615844e18003018e224c00c8aef16e63c8479189c31392195c3ca8b6d04360e3c3bc805f04f206f425640199b1601ba008c071062e1d6c07b847b1a2d002e5b48d8d029e345c23d80270886043c20b875b0b8e0fcc192816f0f1a3a9c326864f1e2a01c400c87851f363c8479180f305a2270c0018ddb1d4e3aec7868ef716e63cdc317801110ae1edc326800b0c9e3c543c285a91e423c8c264856107d6082403b40719e2a3e245ba83250b6e1e34039406f896237cc6cf8d170886376c33b405f96da086c12b82890ec501365ba8b6d16e2024468b801b16d201f41fa805480373e2479b8f0d1dee00f45b98b6d04362dd42ce8b671d762dc42478e1f001e11ec1fe84170b8e367c013810f0eb60fcc192878d016a0e043b880910cda27dc6f984b100be3a9c326864f1e2a01342db811f0f6e376c12c801b0f0a16a407985610006031c038808280bf2dcc49384ff020e0a1c02f40678f2a0104287876302ae065c0ea877915de20641c740539be62db46cf8b691b16014c221839a80473cdc2e383f3064a141c0114055843616740da8381016901367cd8f8916ea3cdc78a85b70f6e015402640199e2a3bdc5b98f37064a16dc3c687b70032015602d87850bca3c84791864b06b2272402a813480471e34011403d807a118c5ba406589f60aac19f8315035900f62e6803d036206bc130820d16d900f65ba8b71061e019c2e684fb09ea16f42908b6d043609c436083550b020a442b783210e8a10b4233833307d200f42a8815502f601940a2845880cf249c0338b7316da17045ba406796ea118c4f985cd16da086c365853f16cd00c610d85c1006202da031c8050e1d017e4f9866d0d3e187c458825907fe10aa029c47b1b3e2da46c584b1088615c2019c00716ea00cc2e08b6c8093001c187812d0cce0924232403396ea2dac5b3800116e62db411480e30b8900b600184e4802f27dc00b402b800e1ecc55b82328003001c000802b060a2d9a015cb6d0b3a2dac015800716e2) (ReplayFast.packedGroup 5 0x1ddc14682e3071e05744e4848907410046048807d07ea2db4287828101521d8c1548615006a011c2b681bd024618dc35080950905002e001800b12a22d9c4fb853e801b1734210400b96ea0014287800316e6161416f83b7001600445b8400b95de28dc2d887f9083e0a3c032400596ea003c5778003146e2da43ca85b105fe0f245b88005001624c4497892d0aa61efc15d88050252003458b83450cca19645b68b67072a2cac598836b020a027c00a800f00062da417f800b0f7e2bbc3ca85b116ea28dc1e48931001a2dc449782bb16ce041404f836b125a13344028b170cb22cc4595839516da19941a281290aa602442e68aaf0dbe17041aa81bd095a096407f89cf13da0f9400986a6802b128400a801b04b227b414d804f0025006e32b84ad071e06f42174015883e0db41ed802c80270b5c30182e10de61de40be8230801b2dd45b980150d9e118c022400b800a2dc45ba800f15de000c51b8b690f2a0f2417f85b100160b143fc8acb15aa0c3c2318225002a2c5c4a88b6d16ce086c29f841513da00342c784cd13be004c043810500c61c2c384860280272db41878795070e048402180a70f7a1804149838f06c60d941b081bd0ef206ec274400d96ea2db42e0859d04362d9c048801b001a004c062838100f6026c0e883cb02f6052400e81870a3227244e3804f095900765ba846316da086c2e68381026e0c3c005816308ce015c1b0856f0511006e10d8463061e173404886df06aa16f40de84ad025a05ec0aa834705a900565ba8b73083e033c2c2836d00d100160018b3516e22dd45778a3716d21e541e482ff0b620014498892f125a1efc1d7806302522dcc2c4841f019e00b41df801f0a5d0016001800f16d228dc17f8005162e15d441d8b67166a25743ca8aef146e283440087dd007614fc2b189070b1e25b44d4867505b500165ba8003146e2da40078aef0ff2118c5b8830f166a1e541e485b116e6005420f80cf1122057c20280a301e204b45b383670cae12b401087dd180a001200ccb690152066c5b480410502143c26080a9044a016417180c9006a011c2b6812307da0f2a00acb7305de1734179837700fd0016378850c800700540018b67000a00645b48b6d16e22dd401884c08033006c5b68b75024e01e443f4015800a2db42e08b74800b001400a845d16e900565ba800f000600545b3800515de006400d8b6916da2dcc03e801d042a0574011894f12a604fc434838504dd008e0028b7300062d9c007801515de00643d588c1093224b4434849c80371ae4577860908f224b401440198f9629dc0b34015800a2db410d85cd054209941c086df16e2))) (q (ReplayFast.packedGroup 4 0x400385cd0b9606840158375125e096a004c00516e62dd400080d90d56251c0198051011602ec5b64005800e002428186ab061e000400585cd0b962fdc002883110660e7c1a681a10b1a27dc5ba835702b6055c01c400b8012001c28186ab11460c3c000803316da21641a6808b16ea118c16f80b9031e0ab405581a08013001c00485cd16d20b2c5b3400996d21aac00080090d560004003800b128e03640198b75011602e4028400b80661aac4518b6d0d7a2da43cf800702b210ec57782b5061e000442c834d04da2dd411b864708c60b7c0d08891063216340108aab09e100265b9866d13ee251c00b834500662bbc004835f069a135c45d860f1472281c0f581d6800b1a345b74003800605945b3400396e2036c00180050c0e2d9a002c003001e28dc5ba8005001624c4493892f125a0cfc5b8880516e62c5c4a883af16122d9c1ca800d16ea002c5b8892d125e000c002892712620cfc5b983af012220144a88a37162e2c241ca8b6716da154c28780410502003c577879505fe1efc094866506d604143b182e3013e006c4e183cb0ace019c3dc400d801a050c0948665020a027c00c400d96da2dc4048807d07ea00344938931067e2dcc4a88a3716120e5428782250aa601045778669002204a41c0807b013615243df83cb0292) (q (ReplayFast.packedGroup 2 0x1c3558005001600342e582ad0011003635588a300162db435e80050002001c01985d116ea002423180cb061100260038b7508c60022005c0050cce04b4003830f00022dcc4d889f7128e0864098821306de16240c3893f16ea118c0744009800e2dd427d82df0b0a01740244005801200145b989f70d56) (ReplayFast.packedGroup 0 0x16d6000c5b8800100662dba000c8a30002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400089008004000004080002000000000080000008020000010000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400089008004000004080002000000000080000008020000010000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400089008004000004080002000000000080000008020000010000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 77, 87, 115, 157, 175, 182, 206, 219, 228, 231, 235, 250] 0x400089008004000004080002000000000080000008020000010000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
    exact (j9.mp hpred)

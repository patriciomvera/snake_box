import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21a432849) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822844e899) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1b235c6a8d3)) (leaf 0x1ea2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba35469855)) (.fork (leaf 0x1ea1d439865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7a0d416825)) (.fork (leaf 0x1762bc5582b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xce595242)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde1ac2782f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1d239452865)) (.fork (leaf 0x16a2644a893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbf57723a)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x18624c41803) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023f44087d)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17e2844f88f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xdc5b1360)) (leaf 0x388390660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 12 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b43584d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023f460881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ce394718c3)) (.fork (leaf 0x12223c46889) (leaf 0x139842))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb6565234)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda19426845)) (.fork (leaf 0x17e2c4578a7) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1422744681d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd5da4246)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e234467851)) (.fork (leaf 0xf61dc39863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa611421803) (leaf 0xda1341680d)) (.fork (leaf 0x1722c454889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc6d8623e)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15a2744688b) (leaf 0x13583a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f636c5d89b)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x12789e)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63cc758bb)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb255d2b8)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21dc39837) (leaf 0x131832))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1622b41882d)) (.fork (leaf 0x1da2b44682d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xd1d9c336)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c437869) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x18620c21803)) (.fork (leaf 0x1161a7) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc357f23c)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f23646b859)) (.fork (leaf 0x11e23445883) (leaf 0x110619268))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ba3544e895)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e27c4b88f) (leaf 0x146685286))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xdf5b736c)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1b42682d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x4f01e)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e639c718c3)) (.fork (leaf 0x1a228448889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xba56d236)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x104a07) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xba14426845) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da394668ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13f677282))) (.fork (.fork (leaf 0xda19431825) (leaf 0xd95ab248)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22644b889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xca58d240)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2744680d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f63cc5d8b3)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xe45c124e)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 11 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d61bc35863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1c22844e891) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63cc758e3)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xea1942a835) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd216424809) (leaf 0xde19c17827)) (.fork (leaf 0x1d62ec5582b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f63b47586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x122894)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc157b2f4)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c23646b859)) (.fork (leaf 0x19224444809) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1da3345688d)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de39c678af)) (.fork (leaf 0x17e2844f81f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xdd5b3364)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1b43284d) (leaf 0x12b826))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e63ac738e3)) (.fork (leaf 0x14224446889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb8569236)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be35c63897)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x124898)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762bc568ab) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239c728c9)) (.fork (leaf 0x111197) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc8589310)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2744888d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1de39c578a7)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe35bf24e)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1da3346284d)) (.fork (leaf 0xe21b43584d) (leaf 0x12a824))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x110a1f)) (.fork (leaf 0x16629c51883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x202384688a1)) (.fork (leaf 0x11018f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb4561234)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc39837) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17a2744d81d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd619431843) (leaf 0x123896)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e2344678c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x19222424809)) (.fork (leaf 0x1d22a453889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e27c4c897) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc4d82302)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b235464859)) (.fork (leaf 0x19623c45883) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1ee35c5b897)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023c4748d1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x148689288))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xe05b9370)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 1 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 10 1 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be33c6384f)) (.fork (leaf 0xde1ac3384f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x6704e)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16625c49883) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbd5732e4)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x12622c41803) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xea1cc32863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14227c4b88f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xdb5af24a)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1d439865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23a473869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x121812)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13e2444788b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de39c678c7)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x10e1f5)) (.fork (leaf 0x1822844f899) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe5dc4250)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x112a23)) (.fork (leaf 0x1422744c821) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e27c4788b) (leaf 0x13783e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1d239c728e3)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1aa34c4a855)) (.fork (leaf 0xf21d432835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb214424809) (leaf 0xea1941a825)) (.fork (leaf 0x1d62ec558a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1762744d893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xcf597242)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da39462865)) (.fork (leaf 0x16a2744a893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xc05792f0)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13224444809) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x17a2b44e88d)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14227c4781f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xdcdb2362)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21b43284d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d6394718c3)) (.fork (leaf 0x16224447889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11b806)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1ec3985b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2c45782f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17a2744681d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd65a5348)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c2344668c9)) (.fork (leaf 0xe618c29833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d22e454889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc758730c)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f636c6585b)) (.fork (leaf 0x19a2b44688b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1da394568a5)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xe2dbe24e)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 10 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a23344684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x14e29451883) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x116a2b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb355f2bc)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1dc39837) (leaf 0x105603262))) (.fork (.fork (leaf 0xd613425843) (leaf 0x720dc1a833)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d638c6586b)) (.fork (leaf 0x1422744d88d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xd2d9e33a)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c66851)) (.fork (leaf 0x1021c437831) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1322240c809)) (.fork (leaf 0x1622a453889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ce31c53867)) (.fork (leaf 0x13e2644b893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc3d802fe)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19623445883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x17e2dc4f897)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x144858))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdfdb836e)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 9 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21bc3582f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x5702e)) (.fork (leaf 0x1111a5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x125643274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbc5712e0)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x20238440861)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1121ed)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x142854))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x12581a)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ae35469853)) (.fork (leaf 0xf21d439865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1722844c889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xcb58f240)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ba3546689d)) (.fork (leaf 0x10e18d) (leaf 0x13683c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3946a8c5)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x14685c))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x128820)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1822844e821) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e27c4780f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb155b2b4)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1ea1d432835) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b44682d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63bc758cb)) (.fork (leaf 0x17627c4d893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xd159b244)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c668c9)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12620c09803)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1aa2744c895) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11e88c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235c64859)) (.fork (leaf 0x19226444809) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1be33c4f88f)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de39c5786f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdedb624c)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1de3446788f)) (.fork (leaf 0xda1942682d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d639c718a3)) (.fork (leaf 0x1a224446889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb956b236)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf61cc3585b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd219431845) (leaf 0xd85a9248)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xea1541a815)) (.fork (leaf 0x1d62bc568ab) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239c72869)) (.fork (leaf 0x1422644b889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x120890)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1622bc568ab)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xe3dc024e)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 11 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3746684d)) (.fork (leaf 0xda1ac3284d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15a2a4528a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d639c728e3)) (.fork (leaf 0x11318f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x109151) (leaf 0xb5563234)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43b869) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422744a88d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd4da2246)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c234467891)) (.fork (leaf 0xea1cc31853) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x10210418821) (leaf 0xba1340e80d)) (.fork (leaf 0x1722a452889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11f88e)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b23544c859)) (.fork (leaf 0x13a2444688b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x17a2ec4e89b)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023c4688b1)) (.fork (leaf 0x1be27c4781f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xe0dba372)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x79072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3a472865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x126e46274))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11d80a)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x18622c41803) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023c440871)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23bc738af)) (.fork (leaf 0x1be2844f897) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xdbdb035e)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0xea1cc32855) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1422741081d)) (.fork (leaf 0x1762bc5588b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d88b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xcd593242)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15e27c4888f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1a233c668cb)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844f891) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xe65c5388)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a23346584d)) (.fork (leaf 0x1d21a432829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1c22844e899) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15e27c4788b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ba36c6a8d3)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea35469895)) (.fork (leaf 0xea1cc2a835) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x15a29416825)) (.fork (leaf 0x1d62bc5588b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13e2744d81b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xced96242)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3b472865)) (.fork (leaf 0x1aa2644a893) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xbfd782ee)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c6a859)) (.fork (leaf 0x18628c41803) (leaf 0x10de14266))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x2023fc4087f)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de3ac738af)) (.fork (leaf 0x1be2844f88f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xdcdb224a)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be344678cb)) (.fork (leaf 0xda1ac2682d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023e460881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ce394718a3)) (.fork (leaf 0x14224447889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb6d66234)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde19c27847)) (.fork (leaf 0x17e2c45788f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17a2844e81d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd5da4346)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc31853) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22c454889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13065927a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc758723e)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19a2744688b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x17a2d4568a5)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xe25bd24e)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 10 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da3446684d)) (.fork (leaf 0x1d61ac3182b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x10e1a1) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x10d1df)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x138840))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb2d5e2ba)) (leaf 0x1ea2f45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1422744d895) (leaf 0x140850))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd259d338)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c437851) (leaf 0x12e82c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x12222408809)) (.fork (leaf 0x15229c52889) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee39c53867)) (.fork (leaf 0x1aa2744a815) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc357f2fc)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1b235c4c859)) (.fork (leaf 0x13623445883) (leaf 0x110619430))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3545a895)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023c4768e9)) (.fork (leaf 0x13e25c4781f) (leaf 0x146685508))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdfdb824c)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21bc3584f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x5602c)) (.fork (leaf 0x10e1a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e639c718a3)) (.fork (leaf 0x1a22c448889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbbd702de)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xd9dac248)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae35469893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762b45588b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23a473869)) (.fork (leaf 0x1422644a889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xcad8e240)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ba354668c5)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f89d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe45c1380)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 11 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a23346284d)) (.fork (leaf 0x1d61ec3786b) (leaf 0x129822))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227448821) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be35c6785f)) (.fork (leaf 0x15e27c4780f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb0d5a2b2)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ea1d432855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee19c1b827)) (.fork (leaf 0x1da2c45688d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1762744d81b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1de1bc2782f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3a473867)) (.fork (leaf 0x16a2744c895) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11e80c)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15226444809) (leaf 0x134838))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17e2bc4f88f)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de39c6786f)) (.fork (leaf 0x1be2844f81f) (leaf 0x145683286))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12681c)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b43282d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x85)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d639c718c3)) (.fork (leaf 0x16224446889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb8d6a236)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1ec3985b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e29c4782f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13de74282))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xd7da8248)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233448851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x13a2540e815)) (.fork (leaf 0x15e2b45588b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c728a9)) (.fork (leaf 0x114197) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x120810)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x114621440))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ee39c5b8a7)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23d4728b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xe35bf37c)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 11 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 14 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1b435865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023f47d8ed)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x11218f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xb4d62234)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43b875) (leaf 0x106605262))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1722d41c835)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd45a1246)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c64851)) (.fork (leaf 0xee1d439853) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622a452889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11f80e)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f23646a899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11161b434))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x14227c4e89b)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e27c4781f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xe0dba24c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x6a054)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da3a472865)) (.fork (leaf 0x1a62cc49883) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xbdd742e6)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23646b8d5)) (.fork (leaf 0x14622c41803) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xee1cc33863)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17e2844f897) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xdbdb024a)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e635c69853)) (.fork (leaf 0xfa1d439835) (leaf 0x130830))) (.fork (.fork (leaf 0xa212423809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1d239c64869)) (.fork (leaf 0x13e2744d893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x121892)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3746689d)) (.fork (leaf 0x19e2444788b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee39c6b8c7)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1c22844f899) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xe65c5250)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61b43582b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822844e891) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1378be))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de3ac738e3)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1d432835) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1762744d88b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x122814)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde19c2782f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744a893) (leaf 0x12964b276))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xc0d7a2f2)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646b899)) (.fork (leaf 0x15224444809) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1ba3344e88d)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1be2fc5089f) (leaf 0x143856))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xdd5b324a)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21b43282d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x20238460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a224447889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb7d68236)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2bc5388f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ba2744681d) (leaf 0x141852))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x124818)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0xca12422843) (leaf 0xde13c1780f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc7d8830e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15a2744888d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17e2dc578a7)) (leaf 0x360300588ae1582a048030))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xe2dbe37a)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3346284d)) (.fork (leaf 0xe21b435865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x10ea1b)) (.fork (leaf 0x15629c51883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2023846f8a1)) (.fork (leaf 0x10d18f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11a804)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc33837) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x123816)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021c436851) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10413f) (leaf 0x15222414809)) (.fork (leaf 0x1722a453889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2644b893) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc4581300)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646a899)) (.fork (leaf 0x15623c45883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1be35c4f897)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023c4768b1)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe05b924c)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21bc2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x5d03a)) (.fork (leaf 0x15e2a4538a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16625449883) (leaf 0x125643484))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbcd722e2)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1338b6))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd219c32863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14227c4d897) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12589a)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21d439835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62b45588b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xcbd9031e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x10f18d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1be35c678c7)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x14227c4e821) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x1288a0)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1c22844e821) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb1d5c2b6)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xf21dc39867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1da2b45282d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f63bc7586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xd1d9c244)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c2344678cd)) (.fork (leaf 0x10a16f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x14620c11803)) (.fork (leaf 0x1111a7) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc2d7e23c)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f23646b899)) (.fork (leaf 0x1922a444809) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1de33c5788f)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x114a27)) (.fork (leaf 0x1be27c4d88f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdf5b724c)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1a233c4784f)) (.fork (leaf 0x1da1b43284d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x87)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d639c71863)) (.fork (leaf 0x16228448889) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb9d6c236)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1f61ec3985b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xba16c2a853)) (.fork (leaf 0x1de2bc4782f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xd8daa248)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762b4558a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722644b889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc9d8c240)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c23746a89d)) (.fork (leaf 0x15a2744680d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f63ac5d8ab)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4e899) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xe3dc037e)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(inc h 11 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3344684d)) (.fork (leaf 0xda1ac3282d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e639c728e3)) (.fork (leaf 0x11518f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb5d64234)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021e434859) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd55a3246)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c234467851)) (.fork (leaf 0xea1cc29833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d22a452889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc658523e)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be3746d85b)) (.fork (leaf 0x15a2444688b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x17e2ec4f89b)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x12781e)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 10 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d239462865)) (.fork (leaf 0x13a2644a893) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11d88a)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x14624c41803) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023e440879)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c4b81f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xdc5b124a)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1111d3)) (.fork (leaf 0xea1cc32835) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa212422809) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f63bc768eb)) (.fork (leaf 0x17627c4e89b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xcdd94242)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19e27c4888f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f63ac6d8cb)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c22844f891) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe6dc6250)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19d425a44b988d628f225aca3309da26b434a428b85220a2c13e44b1946a054c21d81a48957051c10a44a9946a191435844a78512188c338861a893f22d457d88b2893b22fc4fd88ae835306a451a449b8e86123a249c931126609fa247c853109a0a0a243c7fd138220fa239c49708cd115645e845488bb0dac1a8845986560cb413e445784a2225c22ac8c10505114e24b809f0415114651a86b915d21aca225c10902160a02224ca9b0e3111164fa89e508dd110e437887304fd10f610a8a8b042110de1c288bd116d094651d889304a2225a18fc323063e09f220dc2f505f60a02203ceab1d750b9e1738d2c87eb0b9c69543f185ce34a21f6c2e71a4d0fae1738d2485870b0c62143e5858631021f0c2c3187d0f661618c3c87930b0c61d42d585aa30d21e3c2d518650f0616a8c30877b0b5461743bb85aa30b216bc2d7182d0ee616b8c14875f0b5c60943ab85ae30421c8c2d7181d0e3e0058c06871b0bc45d8438985e22eba1c3c2f117590e061788baa86fb0b7c5c742e985d22dfa1b0c2e916f90bae1758b7085ff0bac5b742db96c20bfc16d8b52869b0bfc5a74343945618c219eca2f0acd0cee5178514812728a4049433793ca154438c43358fa6255a193c36306a10c4e51a86b9159e1ada184c63f0d6d0c1e35e86290d350c16039827c860703fc51842ed9a7e1f546a042e79a42000469141a5834a28d2017ca3101f600bc080417f82fe1a7201fc2cb007e0b4a172ca330d362b1434c42dd970e2e24048c553012228ea16bcc0b0512303216acc2918560556325815514690b1e60c8a8318350b0e61b82a1187103de2c58a3681db2fdc5fa8a7d1795002e0058bf117c1002e18180ed05e22ecc1778ba505da2e541748b8501ee0b1c16a82d705ba0b0c0058eb91d6e2c52005c00b16450b0e1618b3085bb0b9459d42d785ba2d2216ac2d716b10b1e1638b6881ef0b9c5bb40ed85e20bbc16f82e905d62f1c5e48bb5176e2ec45d08ba3172e2e445bf8b7101da0b6c16a8b5116a62d345a080f7167d03b65b08b5b01da28c2181c2f105de0b7c5ed8bdd17960c045e18bb117462e3c5c38a6b17110c065e58bb514ee2eda17fc2ff167a0a1459f42ff85aa2d02178cba7052a2ea2177c2df05da2e4a16fc2ef05e20b7c16d82d516c62d945ae8b5116a62d345a080f5167d0bc61758b7285df0ba45c042ed85da0bac1738b7485db0ba45c142eb96d6000c5b642e996f20a1c5bd42e7858e0b7c5b342c785ae0b1c5ab42d785ba0b5c5a342dd85ca0b7459c42e585ca0b9c75b8eb516250b9e0058b2085cb0b0c59742df858e0b6c5aa42c785ae0b1c5a242d785ba0b5c59b42dd85ba0b7c75a8eb316210b7e0058b1e85bb0b0c59642db858e0b545a142c785ae0b1c59a42d785ae0b6c7598eb1161d0b6e0058b1c85af0b0c59542d5858e2ccc16a82d71d5e3ab458542d780162c6216ac2c3164d0b1e16382d51d623abc58642d580162c6a163cb29058728b4592400b94522c5a004c0091586002a15dc0091582002a15cc009157e002a159c009157a002a153c009156a002a003c009153e002a002c00514b2001a150c00514ae001a14ac00514aa001a001c00514a6001a000c00114a2000a144c001149e000a143c001149a000a142c0011496000a141ca2f14562912140ca2d1452290a13fca2b145e290213eca29145a28fa13dca1d001509e650d800a84ef281c005427193b2002a133c9d50015098e4e9800a84c32464005425d922e002a12dc7e9000d09663f3800684af1f9400342558fc6001a128c7e1000d09363ef800684931f6c00342418fb2001a111c7d7000d08363d5800283cb1ea400141df8f46002a0dfc79f001506ee3ce800a835b1e6c00541a38cca001a0cec663000d065e3308006832b197c00341918cb6001a0c6c659000d05e632b800682d3195400341678ca6001a0b2c6170005058e30a800282c315dc003415f8aea001a0aec573000d056e2b8800682b315bc00341578ada001a0a4c533000d04a62988006824f14bc00341258a5a001a091c52b000d04862948006823f149c00341178a4a001a089c523000d041e290800681f3135400140f789a6000a07ac4d1000503ce00384cf000903c600384cd000903be00384cb000903ae00384c90009039600384c70009038e00384c50009037600184c30001035e00184c10001035600184bf0001034600184bd0001033e00184bb0001030e00184b9000102e625a8008816f127400440b589360022059c455001102c62288008815f0a1c00240ad850a0012055c283000902a613f8004814f098c00040a584c20002051c25d0011025612d8008811b0964004407d82ce001203dc165000901e60b1800480ef056c002407382520002038c125000101be091800080db02e4002406b816a0012034c0b30009019e057800480cb02ac002406381520012030c0a7000901560398004809f01c4002404780de001201fc06d000900ce0358004806301a4002402f80ce0012016c065000900ae0198000805300bc000402780560002012c0290001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x153c14a874b11b615e2235ca3d08de2acc235416582ca28ca07fc0ff020502ee14a80ba8d3b1acc51a469b88de28f2233c467147911c62388a3c800f001c3d246998d6a28d234bc6b714691a5634e8a3286670ccc51d469380021eca159c2b313bd0ae615c8a0a896700143f542bb857612ca346c2950af11a2e44c8a3a8d13225451d433d81420cf2326c155145e1932132c00104c91a0e44b8a3a8a6b000c29a42a7854e246a340c28902550ce619c8a3a8ccf0a84333467b850e01fa338c2850069069e0d38a3480eb000c03a4183830628ca332c1891465062e0c58a328c370a2430d425f800e097a331c6991465198634d8a328cbf1a5451944b793c228f207ec0fd146103ee07d8a3088d311a451e43af850e14f21c3c761146d002600484b6827f28cc09f816702c60d0a175c3af070e2ffc0768c0117c22f945e782eb176a03dc5db4387870e2f822b1cdd50ac6375a0c2c1851465197606580c904f9196e3b485510b5d0dc61b888e706a5196637184548127024404946579462092c02b80fa8cab31ec3628c7c8ca70e6c13e4101820228c2325ca350d7a0c2231cca3508a2171c36082828bff17fc5af4387870e2fa2240c4811d0518de2408e8085bb0b745c545f18be22e6a20cc21d04360a04135841905a507be0f58a8503dd18c673289c51ccd18866c982fd1b291876665873b199918666ea88c31bad02a616580a90599185e36981c50506185600282808c27341c1298d048c23336466d8ccb199a32fc54e8cb68b27364c42a8d9489eb0d3c53a835889b70b4c52e82ce88e70d54553834e871f09b424483cc871322fc45d8a4886fb11cc51e433f888205bc20a43018ce219dc13f4253946e28c4129878d14690bc627a8a3c85df28d4324856e85bf0cfc4618a3a85af1a14343827e85ab0e5c20e83cc858f0a1426d42c38d0619ec13f400b858e184416182d505d2309c16b838906fa002c16f82ef05e2301c6048301071e2edc5fb859317110e3e5c78ba3071e2ed45fa8b9701d228c21c7cbb1173e2ebc5e28bd717c22fb21bec37d177e0e3c0768bd287130e3c076838917ae2fbc0058c088c2317cc62842c798ca318c3088c53058e3152308c2e918460f1c1f283b98be6313a174c3b90c220e1c5f782e907122f62308cc05070e2fa45f0438785d22f545e9830105d70b6c5dd42e985b60df45e042db870e184430982e905d617fc16d461385ba2e32308c5f1173917fe5188b5b00be2d722fecd13000e34522fdcd4d000a353a2fccd5b053635722fbca311c020e14701448b9cba10bc72f4481891639fc2408e7c8917122c51e45f59d360aec74e438d9d460024752438986fa2f141c685f105de2e821bec3890bea0b741be45f58be22e7a2f9cc45146e1a2462345f1972e02845cc45ef97ea2fdc2f6c60b0c0a0a0a2f5c4e10b5517a614185e7852a0a022f2c4e70d39178e31f86b48bbb000414985dc8bc3096414145d790ae175a2efc9b91342266a2eec26904c9176e2a587188bb325ec4b0455386da0d8c2a985ae87f3390c1fc8e448baf217414145d5934e266a2e9c36b0b9917460aa80a10e5e082a2e7c7ef134a266a254c4a904fd17363fc87fd06a1172e2e28745098d17264488a3a8b8f28d42b781690d6517163a3874b091d170e18c830f0501052e0a5858a8b83018403281e888db11b451e45bf924a249c13f45bd8d2e28ca20cc2190436087c140830b0832291a2ddc1c9039609f22dcc2d3007e0f541e680af00f20a022dbc7d3116d16961b5836d0b61168e0a8820a8833106418682d28b43072c03f459f8fee1fec13f459d818228c202fc50f00be28d22ccc3a9074e09f22c8ca3b112e2bd444c458f88360b322c6c8931475130e45b84c31159162e10d821280ef082c10880770b0708741404581939215ba2bfc6070c1229222bec96b12ce25944b482830c0215ee3018a488aef390c4b68e448aeb236446e82828ae728ec141854308aa22622b8c1e914d207b22b7c6b1146915b6306860f1491159e2a385aa8acb1b8436e8a48891739f473f848b13ce28ea2b1c8d3119a0a0a2afc4890665156e4b78975149115664a688b08aab24b4495827e8aa7153451d45459902325a29dcccb04423332081c103146114e651b86690ec114de44d8a3a8a670e5c25e45318fa6272426044f7872a13da297c8b715b222d21ffc3ff148d13264ad8af912bd05960b284c88a5b189430d452b8c8a255a294ce6d056639ba261c15b0985149e7218e4512f625f414141059462092c0824525820a28c2291c76b146d148614187bb113503fe5188a6f01fd146657889e08a2b0d4c557834e8a2719b44cd40a1814228c2288cdb11b85143670682a71c1d13fe74484fe8a1711fc2354509956211ba282c39708d1140e3e7820d12b913362668e9289ff133474844fd92ce259452444f9872a135a27bc47d08e113d62388a9708cd13ce519876b0cea13a6519869703221a5226fc6f10c351366241846c89af28f424b84bc89ab2c244cd44d38d2e134635f86c31491133e72183f31c89122e73e848b1cfd133674682b91d1d132e55983568993058c34a41ab835628d2263c84f10a22922262ca330d2a2bb434944bd947a073425e44c384b60a0a260c84115fa20fa25fca11146d115e22b8a3a897b11fc23744a18572128225dca330ed6) (ReplayFast.packedGroup 6 0x31f2453cca31955229609e81e68aeb37542ba8dd6913f04f41e9489d8f6e1a4a44dc2a5053e09f244cc09d0175210e4218af71089225e311827e912b36dc6dd489398f61b2c63e48919a5e09bc698488b916e056c45648858c92270c1778739822e1a5a399c7330e71220e30d827e8e731ce452448819b9a377a040c0810cf521fe6ef8dec90d70dfc518486980b61e523e3c7c7116e095c4244867891e0a0c3e3884890cb0d9c1a8485d8cbe048c3304855934226ac524484795c616f241cc9c305dd20b671d8e4a902f1f4c4e0884885bf0b7c14048098dae17dc2668637077213fc1c648078e6e0a0a402c35515520d42401ccab197d1ffe3ff8af7100314044e388448fff14044e388428ffb15241d747eb88aa0a0c3e388b68a4328ec22b84550a9e14823f4c45505061eec34547e7890611a23f2c41f067d1f8e51d87bf13e61632219c43308291f8647a84ed0fbf15443ba85aa8fbb28ec14184550a9e1a2a3edc86110be292229cc7670a711f6606280c704f91f5e1db83c508e11f56211804505951f0e1078a8704211f0613f8679058d1ece0eb81d50ee11ec651a89c905dd1ebe27182c68cf319f433c827e8f5b05c413e47ab8afa1e743d4c4e703111e9e339866f04fd053e099814f0d011e9609987a382d61a023d0c2cd15420b423cfc66f0a591e764b4896b050506c651981b10086061a3cdc297018e1df2329c3990ca50e3e09e842d04da0e3c55b83ca8f2b00e4063816d0ce113de27b8a3c8f27119c3c8c1d703aa09f23c7ca3d08fe0744234478d84d209f409a839f03aa1e260a686808f0b0e941d1827c8f0328cc216813d03062a340c2477f811e0cca3bec03b02ee19c23b8c2a9055609f23b0c7cd0d251d6e7138e3687db38746fc83ec8ea737646f446cd9b72372235ccd971b551ade6b68d828bfb35b46c445f98bfa17e235accd119c91ace6688cea8c9f0f2465d4635994e32ea319cca719810eee1dd8c9685170a2c639461398b231ca2fdc28b18d90fae62c8c6c877b0d843098d9886c30bb42fd8d8485db0bb41b083bd07d634da176c2ed1add0d8631983610d9a33f2319c5ff0d72339a2ffc5f30d6e334a2f9c3c90d6a32f21e4c3c90d6632a21e4c3bb0bfe32621ddc3910be6320a1c8c28b079231ba145c3bb0722316a01ac00f001a0a1402c828b006917a618c885b10c60c3c2f446178d96070430b44df8cf2248c14486450c4e137a28fc9150a3d14764e7851c8beb281443f4569940a193a294ca050c69122e5028568878f285c4fc438b942e18ca18ec38b0639025e1c5809685b70b6c1e342ff85b62f9417f85f517f90eee16d83bb0a522f9a240c48b09011b7624586dc8daf1b5c36e47519c8239423a7ce3f1ca11d067208e4e8e7f38fc727473d9c4638ca39dce231c611c7e6f883f48e3737446f247139ba6378a388cdd11bc51c2e6d88dc48e13363c6d147059b22368a380cd911b491bfe1f08d7885cf33c417346fd99e60b9a37dccc919b91ba66638cdc8dcf332466f46e1993e32ca005c00b191d0f960058c8c878f2f941dd42db878e0b6c5de43c797722f421c6ce9507190ee674a8e9885d30ba463b434d85d231d2005c2e9001631e2175c34d18b90ba637083b907ca0f1c17582e918491b861a68c608dbf0d3462f438d9d2e0e32266ce8b0999120673d84808dbb39e424046379cee18da245ce5b09151b5e72c848a8be3395c2f845f79caa17c21facdff07e90fc66fe83f08a1b37ec28685f71c0d14362868e128c2736042fdc2ed1ad50f8669e83e087b334ec1ec43c19a720f022fccd3507790bb61f585f90bf634cc1768d428bf717ec6a845f98bf2357a173cd0305cd0eae68083aa870333fc1c045fd99f60d821f5c6cd07d617f467c86131a1117f62fe8d168d9b338c35ccccf0d6f32e435acca50d6732542ffcc7f0be731ac1e4c39118ad0eee5fd82fe872317d42f983c9077630745fc83908be717cc62445f597c614a65dc8bcc85bb2d3416e440796960b721c6c407071a17d4750438d871a3aa2203c4070a5217d474f4529871a3a9a245c5291cd6122c73145298a5239ca2f8c5f11cd2122c73045f18a5239c21fac3f50bee382a1fac50d1c2d0fc61f885f71c110fc62868e1487db0fb42fb8e0487db143470843e187c20fb41768d4a87db17ec6ac43e18bf2359a1ecc3d907c20bb46a443e18bf6355a1ecc5f91ac90f061e083d905da351a1ecc5fb1aa90f062fc8d62877b0ef41e082ed1a890f062fd8d52877b17e46b042e785ce0ef43098d10877b17f468f43ab87ea0eac3098d0e875717f468e438187e20e043098d0c870317f468d436187da0d843098d0a86c317f468c434d869a0f841758c2107810d362f98c4c85ff0bfc1ec83bd0756307a17fc5f318950b761c085f105ba0d8417f834d0bfd15664a785588bb312642db45a1850e027c2d0412b851205d40a6812a8a871f242ec453d850e150c29e45e3946a1af42f1458b8e3e1c744ab407f850e021403f43858b160e14518458b91be0d522a9c36b0aa5160651986c10bc902f614380bd013e01fa287c057146a143c2c0452d851214b22bfc2870b41051e0a3858a8afb25944b3857f0af91ac6481890b0b3a0d5a2b3c5850acd1abe4d089b713350c1e1838a328af3094c3ca41898b5a2b442d941879466061c540818888df))) (q (q (ReplayFast.packedGroup 6 0x240c1ac406791ca0a6c1a8406180ce01ac03080ba948336fc7258a3f9b9a38ec6ef83f1137d28e662a86131466321464388c718ce0faa517c36d0d0528b61bf889b0a291bee14686fa8adf28d4161856e943328cc2738a189457270c3e3866d0d7528a651986bd0c561982513c90b06a5017e02f8a30944b19244e18956944701241634a218f7a1c7a50fc45505061f2c45b4a19822e2522502c59f0cd5254e1b48a468df70d8c1ac46e78df61b9c6658ccd19862a7465b415d8b5a05742d5473d891a278c43c473b940a28f2203c4070e790fd61fa873c87830fd439d438187020f021a6c34d191122461748c8a8e7b254c39e43e192a638ba1ecc3d911220f846bd49f787b235da3bbc3d91ae905fe277817e847b08f43bb8a3293a716fc50c489981aa274a281c0211131083610687cf0a062bac4b0469381ae1a4a3bfca3b09121dfa4c0c7b91301279e29c8a36829f05ac0a7477d853a1df24bfc48d13ed23ee06e88fa9297015c4f348b990b6170c43188b89263100c4bf48eb929628ea473c9311469095e1268a3b04ae23ac473466f8de2188c337861a8c2717e43094101946202740804a1d8852109452345b78422280c2db42658b32099243fc87f1c590fc66f683f0943724bc494846880b7016c3384a1984fe0b0c32186ed1415285e27684ef0595285651984e111ad282e313861a941324a451e469381a221bc3e88692940f1b0434c4a0588d219ec4fc49ff91f609fa4fcc39d073e09f226ec4dd058d0d6e1bf835a91f7035406786ed11f5040e518810114c6040a4fac4070e7527ae6b48d7093cf02fc0b688f293c30e441dd8545118e319a1a0c3410c3228ea030c06100ca07aa4aacddb0a1b25546f5850c93bf008400c8583013a1f0a036c115146101ae034806d03d5019e033806b03d516c62d78ac50b611f1e36087c68cb331ec63e86db0cb1277637c86f704fd276e0ce828293b3008400f80190b0622621a0cdd50682375a4ebcbf717ea045451849d580ce275243fc9531b9a21fc1f843179b260c5c6ca46938b7e1ee434947539b262ab46ca43ed8ea60fb24eac06b03d1121e3e98486866b270419a49d388861ff2056c0ad0501274665f8cd4921f28cc276890e939f392c2fb4899889622622c1c21b0b0521e651e8497039a11aa43bc87710f209fa4e6c03b059519ae283866b13971384163418f8266063a1ffce431c8a0fe41ff474999961d246664419883a10624bfc401050225ec4bf49c59bbe392c6f68e3b07e226fe4a98e2c937b153414149b981f629cc07e49b1814222b24d7c96115d2256a4c6c7690aa216aa20cc7a1008210622c7c28f0b1d260613782d483cf04dc0f3497f80060a0a4bac7d10d25083e1098a6f041d25be099823903cd10ce09b83cc80c70c0c03180fa882f35f46cd8d9d0b2635a435b41c5882e10ca0e0cc7b18fa07040e28280921309b420e82ca91af28cc31789a70cbd141651e847d0a0922e61508282901328ec4f288ec8e3f28ec47586888c6318c446b42eb917231a451a8a3318aa231c1758c7119091b7e3188808880f242438f43ed880e24241f6450d921214322fcc8b90dbd0bb644885f885bb22e444882dd05da36221e0c891078117fe45c82dd0bfe33aa1ecc89107b11bfe44886fe869b22e41a6496791720baa145c2dd11720a2a174c8b905d10d8645c889105ba0d82327c8b905ba193a2f9c8b905ba17ca1dec2dd117222441de8daa8bf70b7445c85fa92cb0b7445c85ff19c90eee45c82dd07750e4645c82dd072103b645c82dd01d90f2645c82dd07923302370c00b0dc11b5e31886d6890318c424046dd8c621b722f8c6310be117de31885f68e7b101c39e473b880e1cea1f8c90907e10fd64848df307e925562038e1e92a7101c71049518b0a161c13f494f82a6084a499c53b19b11d36519858109ce1b0449947498e9a1d24141494d85061e743e4895c92971a245798682929328cc34a893395ca16f2498c1a7151e06aa48dca33008a08e43c049199b2617a46ca491780761e8248ac293053209f2489c55d1161244651984e1121f1dd432f42f985ba22e41c885450776195463442f785ee0be452348a5891222923f6c7ed0fe209fa482c4af147a284451b43e58fde266a005c8b907ca243c633890d120a002a487c34d001524364638c52880f38644978e1a85bb243416e84ef080d2436519840700920b72484cdf706ea37d2482c2eb05d11fa63f48a3a887310e420a49018caa31520c2c13d0309214e429880091fb260c4bf8960907320e451a48fb84fe155432384a691f328cc13f83010c462172479c0390ce123b651d826f0aa21632475cad10a6d239e12b824d0d11013601b804d0ce110ee21d841491c71f4c4b1427584ea09921bac37511f228ea46fc03d0ce1236e09481250b5118f651a86bd0c7a0c4a46cca330d7a18a41838ac90d29020604d80808f8f1af4141415b915a1f1c45b815b0505235e71e8751101223567258e4d099e38d471c48d18f6a1a4a466c3190591229604788a485ff38e472341bd98f606f463e42db8caa31a41f540ed85b603b417f427184e22922464cd711b0d1b6e63d86db18f9231e63d81b518f9231642987fe9173306c0a08c18910b38a471c41ef811608ac0f74847910a28d2331c8470cc51ce651a82ef0c921ce245acc7b0da6) (ReplayFast.packedGroup 6 0x319c59a8a34824304842d74b4f86f60d7c1a94b4d94aa083a5a5c8ff09f92d262c3895108862cfa5a3c37511d20d42512c7d314491d862cf8760968b15844564b358bf62cd25a1c4550a9a1642587c589161d2d061ba88e906a51d863dc89250ec12cfe3dc87608fc715443f14b3d844e0a0259dca11146d2ce65088a36966f07440994b358a8a24041924b3389fa2582264c0eb01e21322598c2190429051607280ef099104b60a2812c965f2c2c596ca2113791b4e3dc858c8d971b2c3698282845f332c1178ccc89bb13ec16b84dd04fd13263ce896109921f243208282826704cc3404b2b94020cd23f3ca3d06421f9a57fc295050521ae4358aff0b5d2a6601b8a989653044c2d44b2792e625e45244b1b963609fa1edc3db07a92bb658085c895c7216c1414891912228da138c26104e100c65fa89d700620a0239ac7370e6a1ccc42c8282944704a440046378a0e288a27fc63709fd2ac651e847509221a6a4f0c47508f2291a4b6c48d13e60f32448ca1112d918c65768630864b2b8c55889e085cf0c9457682e685f32b8c55882f88dbf2bb436f46b9864a1ae216ecae31562224416e45ff95622b8c2ff470b864a1c2a288c3250a210a2e558828a8c9f2ac4571864e8be72ac457185f28bf72ac42fd496595622b8c4b243bb95622b8c1dd439195620e42076cab101d91516571854487932b8c55883c88dc32b8c370400b95c6002c64f8cb4899b2bb426644ff95da13fa592c3251b592c8e5718c9c96432b8c64d4b1f864a36ba58ec2d3007e02bc2c141af846a06bc0c54acb89e22b2c16944f191ea13c42d547e391ea1f8a1ebc13d08fe0f5a581c7690cb62c0c0c44b1b8aaa191c4ab4b1991b6210258bc28908b1093646d8455050609343454b15807a1162589ca01123a172e3e989608937172c24d84c69533012c3384471947a11c454c84689623280c05d496d947a1024202840b1382135c299813d08fe2be450183d7123a1f4c4b64b0f94620dfc1a74b0d82220dfc06080fe94f30d4453c835895970dd456541a38c7e068c4af4b0b8c7e25ac4af4b09806a1162403c735100d2c1604e80fc9607012457fc37505952bf609a8680944b28045124035807a032c01a496d92da258257dc03d14f52be609e847f07992bd60a286808fab19741a7417982f2068c4ae43bd86d61f521b0cae3064a2ac41b086b915e20ef2579ca9b13cd1ace3598380825b04b43404af19afa1d4a576ce8514063a1a192cda7064a369c43a8da8864b28ec1928da88c2333143084ac7942228f2435c5af158e16ca119c0f710d61452117c233045e0a0244bc4e1112d2ba609a878895cb28ec3dd8aa895c732440e78c92926732dc661893295c328f423e832108d1141651e84ad0642141256fc04305992b76067850715812a9651d835906da2a9256dc8ef0ab52a7651e8a9d08cd2a161ea8a8507a1011e02382809483391c6e58e391bb6290256cc36b15852b5e32e8a308b1f010c2c74ad5937e38ea568c9ad0a252b3e13682d48f5b05cc3d64acd8d6a0bb2024c4ef009228ca565c0490b5509061208259135d2b2666582251999227e23f81ec84b70e5c23f889e8493092412d89ae958b0dfc060835295870dfc06083569583167c4214abf865e0d3a074cab101d22f845fa8390957b028407d4ab7826e04aa55ac58304292a5654a8ab1976a03dc5db4aaf995a32fc5364aad844609544d74aab8eee362a554ca3b11ea2a962a885c8954711f41cb8505153211c244fc41f113d2a7e3f987f504fd2a7655c846c95371bc4379827e8457106c11582f6952f28ec2e48b030d112a560768be09527270c48e899a8c371a1430d495f92ba2bec4af4a8f82ea05dc22c404f82e605c422c4033947a0e8443c40318066013c167402d806200b41674a8b821204542d8495386be254a544cd930b863652543c38119aa33a2541cd9311723652520c50d1c510eae324896285c7017c171883e867304d41e64069866601a419c438191220e02173c8910dce33141738cd90dfe33b438483ab0a221ddc3888d8b13ea367c39f8daf14821b7a176c89105d929fe44883aa8dfb224437e4a7d91220b9a1b0c89106c10ef644883bc8ea311f41ca83d48c6338d41f08e3b0c621d4471486df1c4a15dc72545cd86420d8c2e64a7b8196015c3384a7789320cd253ac8f509da16aa25bca3d13ca21c425b4927924e282a453ccd90c22187445340b5816e02d41e94a07946a14045034a738932125c4ac4a719402158405d4a6f946a18fc36386968dc731ec3718c7c90c7364c4318d9494db14ec66a49db90ba276c330447b88f60aea535c957160a256229cc6eb146e1e0c570853894d31404533c863108129967218e4512fa2912531cac90cc11db607580f10fd11d8e3b1876d1491297e28086c10d3926f64de8a3a94bb001414140e78116039a52cc2d5083a295e03c83d4937b26f422b49d981162762510ca3b117a288252ac21f0432291a529c155042514f62ab853c85ff38a417f4a518c8e186a527ca11146d293630086070a4d224667b823d19e90ba644882e9149631c2174c2e91911292e63d8c7d18d22a4c6334a459c8624c472247af8b0e1eba432c32110c9290e519876711ad14ce2998a3c91cb28d40b781a4836706cc0d78a46915b151c1d740bb915a2c04457406b9216)) (q (ReplayFast.packedGroup 6 0x14343184b618a8a18d25aec6b715061ae2254cd731b0d0b0e51a82c309512d666cd8b251b752d2663d8c7d03820a5436546df938a1b7a597c0050bdd2ba66e5895494c333a41c04a5f8a8a32b465f4083810619ea08ec11d148d142e49789290a1508ee11d847a85a30b4c53082d094b311fc09e842d13f20f324f7c92f123a10b457c49e98e7e26fc416c82d0dbd26e61cf89f9122a2bea4c2c40108060a024a5c91d15de27042e7463d946a1e0c31e489187da38aa3beca5f14691cf63238a0a817f015c05f877c8d271efc4d2840e8ce3252c22c461f8c3e18ec30d45c583aa2ba224dc5c5093516fe320897d12b1164611f837708f5148e322866e886711fc21944ef93e227b452444d388b20d3a24cc91d1c4911de24884770d35103e3168946881b1adc35c440b8f6e25d2111c25504462572204c8c111d510161b582ca87ab1ef44a3431d937228c2171c3530a2a28ba113c7b50e3d05fe51e8321154505266658227199902de32284a680d71f2c4c2402d96ba28f4016832f063900b65ae8a3d039a01ac51b85870b0a1014204840d081e102c05b8a350876155422080f716ba28f45188891146619d429189c10fce00b44d38b610292038c2a688c1091a164434d80b9168105262c385850aaa28cc33a89a716c2288431580e30a9a23044de86890b2e1ee45b2865e805b11042028409081a103c205843b0fa610fc5198675147a148c4e08a8508fe1a6c23483cd09320cb41958141027604dc2a1833512c209f425d818d080200b453d804d131605fc140829502920a0a05cc90b0bb102de5ae8a3d039a16fc2058b5d0812101405b873d07a902de5ae8a3d0816103403580f7146e162451884090b7e123434d849901721f9c2c28891146619d42c38523080a27042aa8a59016e28cc33a89a70ce227a44f7854d05c6283c26940b7950a0f3405880b7028212ec2c08455066a1f4c0aa8649116222dc050890b043208545ac8352805b28cc32f802d09de29ea2dfcb5d147a0734205806b16ba28dc2c28891146619d42c38523081210143f3869307aa269c2df8a170e9a2cb44cb859716d22d22349c40b08122d740358a370fce103451e8585112228cc33a85870a4610144e0855514b22dac03585870b0a15544488a330cea148c4e089a7165e265c2cb869316ca13125b5c47f0d360f3424c81410976160422a871f155a26f41418375052a16e25b4c62509892d963128950965f1d3459744d3946623bc2cb84d296c7049c2d44b5d942228da5acc24712a52d565088a36968b02741404b1d826e1a02533cd930fb636523e2c7c511a1086610f821912a62c7252cc0af142e2a12514c51116a1285e519866d134e28a2035c06b142228da502c0a1017501ae4488a3300d61dac51b498592f62562489c0c3140919ae51986bd0c521a52035ca3d039a01aa25ac8c112250f6e37c8b4487ab28f423f83db0d350d164a9835280d7102c2048a3d00d60cbc23f847080d7102c20484d700d50c7651e840b081211fc238406b912228cc0358a350cda102c20487e7147a10144e084b5112228cc0358a350cda102c20487e7147a1014206837511ea285c16583d514660dd450b866d1382269c514874d123a252432f86bf0d8618941a287d316aa115447b88ef16d2155c483831c868b167c349834487ab14cc23f8499079a0f542dc814102fe0a542c084c50d7a0a0c4c284550cd512d625a85470a9a19c4299847f093211a41e683d5028204dc2c08459050a155405784550cd60a0a25ac891146601ac51a866d081610243f38a3d080a103420789c105c614cc23f80b9093211a41e683d5028204dc09d8581096a11640168985015e11543458aad05060a542dc855302ae1f4c4584671946619b44d38a290e9a247414187cb16a919ae3e5897b155a090425943458cd609fa18ec8b1063727ec52440af8c7e25f44af402d816228d4519865f05ca285c27786bd06be0d141678671015e0b84016844d0bd2113c18e831a85c728cc33689a70e9a2d8a035ca3d112228cc2048405081a103c205843b08822d945ac837511ea285c16582d300d622445ae8a3280d72964220840508121034207840b08761f4c3f38a3d146627044d3891d0c56197c0a086250f1201ac1718a1914cd0b8e22a8b5516d2127c2ec859f02ae0bc41718b6b0b652966299847f079a29640a0813702fe197c035898b130a205c53b81690bd12dae3cd845896d311545aa8b678aae127a035c375121601ac5a08a31019611625b2c441080a1024206840f081610ec3e987e7147a224451989c10a8e15345ae8b610a6611fc24c8469079a0f54196832b028204dc13e82850aaa29dc4b08543031a0a0c4ed84e713161a540a4c149022e210a5b0c7d31466269c48e862b16aa2864273885d0b7a18940a48ac096ab28f4141879d14422d544b04b5d8cea28da5acc89114662d742028409081a103c205843b0fce28f44e08a37132e2d8451989a70d2624745ac859096c311fc23483cd028204dc25d845916c227342d54b63923a16424e6c36b13992d862778a7b146116462c884550c5728cc4b5862b12be2d7e0b482e496bb19d451b4b5b942628da5acca331432139c42e82c712921894093827f0a8e16d25abca330d82139c2de4b558932123434d4b5392f612ca5a8c71113e9132657584c8966b) (ReplayFast.packedGroup 6 0x275c1fe811c98132584575895c97cf1ddc5f3462d81ca18b45c749a5934a1fbc5b844c9923a1322602c65d0e4e3012603c90b0175301637d80ba9807048c0c444e38b0e138a42bca9510ad30065808aa897ff367c385461d959a18745694bfd8b2635a242bc61316f51cd642b873497f70dac53c4b9192a22b7257bc0e30ae90a461488b90937b2bdc4de4bdd8a9a1bf218fc31f17b91b4622a86d1071109d614f827497f30fcc3a84af78f761c7a0c2c239030922ce4598af711612fce24689e508e12fc605f845c967b11fc238411d823a2fda1c0c6b3167a0e025f7c5070f5d10262a7840884bf27dc6c54247848e097a05ec1d701790bbe1778a349107123c4338501108519e633c888286b719741ad4ba58a9a2e92177c67904fe141c3c182ee97db1ee44ba43bd852e0ef25c7c6eb100e1c621dcc48d13c611a21c6c3b9071929ae3248a6a963f197401a8b1e899313245c74b898c7e256255dca370dd61e0c1c346c99ad22de45928d931b2a2e2435b46c78d8e1b2452444e391ea138c4c644d98a9e157434643e98fce2aec26c43e387d20f8c2334beb957611a2492c92514ed2fa607683ea97cf362c5f2cd9f16452f8e1908bdd86c629e226cc32109b115be51a87f70b3e20dc2b74671818219c41a84bdb959a17f2188c5d706212f665bc8b2510c61adc3a48acc94d728043e98a6a970b328c655863317092f5e6e78dde838731ec0e18c7c90f30e5423f887895a7328c2f9853b1599114e0eb845286231824153430b95a61a2a115ca5506220c2a114c22b04520bda03bc021013a01da3b0c6850ec20b5a229c24b08a52e7607780e313791c7638e871887b716141ed46178c2e31ea2b7c6430add1b2e63d86cb18f92c7e1bf88e988b211ca13ac32b04e91bf614184550d1913762c380c309b9132e47484ca8c3f24b4378861e87b31bf41ec4a7d94fa0f6237fc6fd0dfd133653e86fe877313341dc470b963e1c2a5c5cb1f1b812c8e58f8dbe869b0d3459142e985d22c8a53fccef14fd2c866438b20849b093451d4b3f971628f2587c0f7161d29be3438a6e95bb2e7451b4aa38dea28da53bc86f167d11de23b8a3c9227033c48942338b1208ca0d7c1af1465248e0618adc91332a8c51e45c5892e29da281c0c31131129600f850288630e7c2e24243894a090a1e8c92307a108ee218823a97372e6c51b47e38fc628ea29cc539146d1e7e37b89230c8e1e7a1a1c14106851ad606a80cf0aa90bb635a82ec975715545d54a6f946a141c41cc783107128b648a845c900b28d43bd8a6e8edb25dc15c4085810a02f2198ca2d03ae0c845168805013e0cc433d45ed8b521db42f64b27964e39125ddc8f5131a138c54d46b98d6e1ae46de4515947a1f9c5dd85148c7718ec4af81950c352f5651e81cd177a2eba5e9c47f08d12f46421881700be242c07d4bcf977a224614c8890979b02242d04bc9921614ba5e3c64716552f160ea81d712292efe48588168ffb15843fe48cd8086233204ccbbf1539020e04c80829787257c4b08a030ba118c673a8630978305b40b5827c92cb25941764afb842208540aa8a7695b30a341b58ad915662b12448c16d15f50ff61fe83fb05011dbe4488e388ecb1dbc3b284fc96df2dbc721497392e63912582ca3100da2c125dbc62d089122a64548bb6977f075c4fc4bbd865a2ef2032c20b00ca084a265c36d09962d025dec45913f21712565cacb059d2abe66a86b286af0c841ab457b9c8639144bc8e450a4e29344b9857a885710ac55740b988e602e454e4bbb873a19725dcc1250311250e4a289430e3d18c66e78630976f22ac4b0430b8616160a318cddf07e20fd43188bb58a1a376c6e38dca9767028424f44b388aa1e7425982828fff288c3ff81250b651ed60028582864f0c8419345ff8f6a1a2a1c0c5ff07012e763758b9c97631e744b04baf88fe1e5e4fc84688a3b14743cb4bad833a2562416c73f10592eae54f840b04fd2ea64fc8470974f27e457c4ba591821a2a5d1c5450c652a066e58ddf1501296e31a8b490a891ad6327853b0d691bee48584728ccb0c8437d44b38f961ef4259418b8316296c33242eb85d62c8251cca3916412e862fe8b78964b36745924b9f91de196a215cb3d19a90d5e1b1835686df2fdc08c8bf4848710ac23c836f04860aea08ecbf50237046c08e4b9d8ed22e6e5778386973322b413f4b97942228f25cac9e5147915ae28e856a967b187465b473d8e7a0bb22f3ce431c8a149c20184010bcd08961128b3c8f9325a43e489608b8b05ac2e24b93849603ea5c8c03d059d2e3e07980eb01e225325c6c3e11c750cee02f833a90bf364c42f8d94971727e45704b8990b60c3c1768b490e7b2d8435a43d18dda1cf21e5c3d115720f2a5c3c89312312b8e6c98d9510c62b8a498c9190819048609085aa8ea725f44984417964a1d4c20b4b858a7633525c1c48d08d52dce2a28b7297030a841404b7f99da29fa5bec78505e108ee25283690475227e09e889e815b0114202405580aa02b25bdcc851641185e30b8c7c87af10b41eb4b799b362c92185c30b14a92dde1f5854496eb07440e9827c96e732b41734b7195de266a5b7c9851c892da632e847295030fc46ed8b688dbf367c3888b1f13ea36fc39f8dcd0dbd07ae0f48a8103d52db62a28cac96d725144a1858c96d3)))) (q (q (q (ReplayFast.packedGroup 6 0x2f4e276865e95eb21c443a8b3c816f1bc449680b683cf11fc0f3413182622bd23c9c55307f61e8219fc67f146a0cfc33a8a3287430e8460d4197940627f43c98a3c832306440cb87188fdb09fc3f6867c97132de45e98d9491bf05245c4429d82e60a7446f44c5828204f42624c5b940627f454e4b898e92000c564828089b325f45c4440b900e115426c828280f724ac205404780f6011a62cc1cd0ae1144e20e89c30a25315e36d8aff036d314633a8a36987327042cf899a8a2710b42178513146530d651a89c70ef9198e519866d0f8e198a60dc423051e10e254cc2ab15312fbe1d484588ca709f43298afc97d720442d444b9947a11f41ca84b897bb28d44e1864a913b1fb444e4bd9851a121a5e9cb7917b2216c6c945318a0e14c2492c7f712492ebe51e8beb08d92e965268b268f771eec4104ad794661e9c32f49098022003c02f8ad711bd2296501853289430a5c48443fb809216ca10fc21f07f61282279c23911490c9654a84f285f30be41928a32967b2f4c51e4afb945e09bc1654a9189da1dac2da49b381e2038c0778bdc82c305843ce434d869a31ec174896718aa314c5488c7c90fb28f451d832110f91bb621789b284271bc410944eb89d628ca1fec6ed07f926f659e8a3c8137005404d43818702151209cc0cf0271252651d88f5137910f64a48a3286170c2c51d43c9887a2bea1ddc3bb07912e760bb8c389723306c51e4ab7972228da41acbaf147918b6079862c8adf20d42b7469393e61a4a26ec0d109b90c0606e83008f5f030c3d749b1872e24bc4e18ad090f326c4519467d8cfa2fba19fc28f067d1ff643987fc87d30fa451e4869974a28ea204c409147514665098a368a1303c45ce440b90de102a226c9c10899119e51e850908cd0ca628c8a3c817b0ca405e439b84a630d2152c39b156d072e1528868810b072c04243a390f228f213ac3a304e90f6e43983da870b0dd41c242df85be375216dc2db1471313e256829717c52dde00e8019036d2cd6011801f036d0c164098d68814f19b42ea402b814e00ac182490f8f3a0a0c3fac7cb135d14fe02187f4838314fc0e047f585f61e82279cb3516ed0d961cb87e486bb28cc4d684ed09e50c065198301135a1fd20d9c36506ba06ca406c811091e20340ae42df9bae0d0416f47c18b3e1f023bfca3b04da1dfa46bca330eea235a3fac623121d0cce518837f00ba018a043ca3b06ce021c19947af8fea0b5c3d74c4d8a0e271c2604a8d9476120c1908332830728cc11c813d030a2a340c141a7951a069a625c92f072e27041f24c499402157405d4c19983228e23a6ca330ed619a43a6426584ca09f205ec0870179311e5058a36988b04dc3c44b7798ce28d45198c530caa2dda565c19d032a0b92295c92d138614aa4d8c7750cd516e64d885248a1b3774286430d89b62b2a115c21b043a08ac18683150501163e21180190036163a10bc1530496085a034c0690b71310e3bd878b071107b611a81ec8273191433c40618472160c03081390ae112e625c8a3c983317e451a8c6918e23062453ccab126633144534a6b939229aa620c0f7069d10ae137868887932a542fc8c7116f632b41e4842b0a89298e2fb8a6291b328cc33488d8875f1bcc1d745bb947a11fc1ca8468813716ec2c1809a987f0a244a843818be60e024b2ccb712c92c9e5938e42972728c404f8b928317062c5194c3d831a115261dc38306f606ca61cc27d0ee229ea61bc8f50acd2cc63298b309863242c0508a31018204440814c1f8a9a30c2531c6dd09fe282c1c641c18aae0eba0deca3309a219a40de876314c506f6519866909a2307a0dbcc7b18fa07045198655146a06f40db4c35814203ea484c36312112e16485883e830b06145194b118fa62c422a2ca950bf231c45bd83eb0a8a2e1465185f30a761aca619c7ad0846105225cc497097130c647a84ed0b5130be0aa895c83df08dc0f74c2d8dc6179a615cc0b00c130a627685bc984f0dd453c4c25826e15c25d5c4431755295e52b83cc8463094c11847c388b21f52251c74514911086288871085e7128c210422985ea0bec114427384e60bd4179409b81361f0a611c7d906a1308636d86e3050508b63b3862f0cc108a61168228971f153c5c746d98db219825f6c7c70d7524864908bec888311045088a3c93cb27942904c1f8ec61a52275c8bf09d5306e5ba8bd2888328441cb8c1b151e0a8c5058441083a105260eca010969306e505847f08e13036488827e80c3160c030828083fb07d40fe81ec956f072455b4b3184fa16ec55b45658ae207a40488a74840308040fc8570836f06dc1404245848a2cc2275c8bb08aa13ac2b247159216127a29bc68b0e2a14da185c52108aa0c2a0bbc177181908c60aa86a9034908b6118822d050130461258c10829f07440a74c1985b6305e4868b7a9293139c0c48127129130563d5857d0a9a16c22b2c5650b7901fe0e9807e80c3022c0304c1389fa258a608c497181f054c105494f892e253a4e8ccab0b232744530433f88460cfa210c4210b210b6e3098b7b05b62c82605c21b181525ce4b98e428fab0dfc3ea4c0d82ea09f2605c13b0ae11ad635a85c4941712bc5088a3c842727cc3138a0b0aa21da40aa8449042529fe518810902011c7666a8a7e87fb27cc313871d124d04765fb8bf50232) (ReplayFast.packedGroup 6 0x2fa232bc4eb147515765198c530caa215a275c7bf13e630043f142db8dc2321a047ca1306d60b6c66a84bf1ad233846638a3d141613ac5198c55008a259c54a86eb011e0f6c2ae829708460d4402781848abb28043e98a33129601ec216891b08fe28d454b892d12c5023e1b58a3b011e0c9c1568a8c89d70b6c67086d909d61d7c3ac8a1306d633546638a3d141628c43e98a0114fa259414b8c4f15320d4451d855d065a0cac19784370cae1df253ec4eb0ebe1d6425f8d69138226b447d83e512562ada36cca9517c214e232bc0bf166113ae3b38a1305b6335425f8d6919c2331c51e8a0b09d61d9c670866915762a5429c8be089d728d4634800b0df21b9c53e8b7f12661bac0e68a0f138226b46288a0d17361de4395872d14621f4c54c83e5125e2cf425e8373065a0cbc58882091166242c32b8bd514660e2427586290db12a664b28c4f121602ec51d4a958c661bdc373893319890a2e29c828a94db36845914a399b422e2a385cda10e1527de6cf8b8a8e0327dc3804a2d93ee36323bbc7770e010d361a68cae8df30d34658400b869a002a174c2e9195d1bde1748cb08c670ba400542f985f218ca31ac2f90c691ace17c8cac8c272a5430945f9952a17e2076c0ed0c250eee0778cce856f0eec35942b185620ada1bec37d147901d61c9807485df1be437b82ee92130a644844a0795e628da04dc01901350e061dd83808273037409c48f191e232f2490c92b196504be0ba812e913b281c51a417182e22b9a382ca6d146112163828a3c843f121410f44dd819e137229ec8730a7921de0648cba8ffb284451b45d5802217523f9c1c918d51fc60658a9880f71fcc03d47af81a21eba180c0d506011f3643789208cfb1fc433e46ef8dde1ff216dca3117c203b42fc8c1914720b6c6448c53198e28f44488cd51416284c3e68287086228b23e6c4bf1ad21fbc6638a3d142619f44e38cd50f9a0a245f8855515a11f366638a3d142612fc6b487ef0cfa271c3f687cd10ee155456848779326313c43b889d147533560608a3099a709ac0db4cd184de306a5f8c297095a2fc2667c7c70c521a7a43bc32f052e12b443b8bfa998f284451b41b5836a1a7a643c6e7190d33165bf8a7c990f321c53e45cf938e173a25fc4bf19c2133225fc4bf18aa259c1748cc5147203b45f044bf897e0ba42fc80ed17c1323665b853b0dd112fe00584bf195e1b9c67084cc8a7303b42fc44bf99c213346628cc7097e03b45f044bf946e328c2fc82db183232246298539141612fc51e8431191a28c23a4ccb70a7631e20a4c14916ee1b8c3a44cc984d6136a663ccb7001614ec3744cc5801632c43734cc3869a328c0058caf0dcd0dce51d832106e5295624a8a548c3b09bc2e4445184a611422f9c5f30c3933060508a03116532f64278603054d32ee1918bcc994328c41bf8ca0997323040ab88b29377131c52489bb109132d65478c1a99671fdc4ba4b29820e2ca24b1c1390282258a654c43111350d5e1468356856f106c15b8a56994f107c3d6841498db0734605496f921629c24b2c36b052e0d4a0adcb2502b51df651a89c90efa192c1414483811e120c4b24069947609b419080688b730c0c48585b892cb07444b74433873e10ca30ec61d12c9258e32289c30a56258c1ca8c6c994b0a5c22e4ca1946201745c9461593ae0dbc30a85ee993f01f42b84c9d93aa17040814c6d87e60f4a54bca3513920bba329c7ad0ca51dce0ac879c8d031dcc00341438b922a5c1ba8358825f04bc0a183a90d012c96636883e82bb13b40ae4417882e2de243dca0311651dfe43d8a3c8d6f2de45928af10d6d0dce51d83730efd00de01b827c901328ec43888088bab00542ea4a5983a62dd42eac26914b1157e48e85d4811328ec044855e99370a5c256841495cf0ea40994a078efa2b9c5034c9997ee2fd44eb86051505325e51989a705c93256197887108d1324e14d8be2834f069c0d24c9196161152647c18d0985168e24b85a2991b22441b584590ce2021448a4ac586d60a3456240e78212039a645c04508460dac14b80a8991328d4633865518fd321e4538b7e990b06740c6869891cb056419e437d8f220df21d2c1550c8a2392192c3250c690c263638308829f0e940a7470588fe0e5434d47018e021c145788d8a98cb1fbc3e9807b18c9134e1bf80c109a507fe0fd81ff01f50fae54a83ea92db25b43454c8384de1a2a640c7690aa227cc316496d84de25b2474c89111d1134e44d81cb09a5220e3f7888290cf1fbc4334a6d80ba0dfc18e44f7864213da36fc7770e12362c28886de94c329b45304b8193ae0dbc5c085ee98ff31c45bd4b07922a0dac61143ad875a390a4adc95b160e256263cccc319b130a64d68c288dab31ec63e86cf0daa29225f6c66917d9315e3718c568b6b15442da4c778d0a24741e882128a8b31a451a8a3318aa15121d5c9c3075531d63ce8c0898e719545194bd397a628ca637ca11147931b608f88488e630a0c403855d0e61119e51e849708cd31ae0a687a498cb2804631c3db16353186317869e8d67193c29d86b287a31a141e844ab843612aa2a2c8c70a89317e4e18b0a8e932b2430a87488877275c08cc6db165e06da03ac41d0875014e029811900e9317650189fd0d3521ae1fd886a8b5b0b3c02484db0b59306e20e802d0829)) (q (ReplayFast.packedGroup 6 0x2aac5f28dcd1bbe2a041f88b79137e361c4168d711c863914543840112f6237a051c47f08e102360348a330cea028c497839d073e0e5404687790f0e0f6c47d8a311426283432e840a811b028c1cf8ab9073a24bc5098a0f0eb215443b4808d065a116448a81bf1461023650886ad00be28c451982530cba11cc485838306f602345e2879117f62d1c1fe408d953a12442e28b1102aa08c405081ab01660f240468953148e28740ee82ba8817280459587d30b3e1c9c05d85df12160e24239832f116506fe14286ad14f600ec5c483fb067606fc28e43fd94f601243ef434596da10ec35942e793560e220ecc47f0b760bc40ec83df0fc506962eb8816814728cc50886750ed227043e983fd065e028c4188991130e01d425e85d90b8a30f456840a387fa0cac51880a3019619743c881370f11028e5188a33142633841fe8321065a0cbc02f825300d2394c50887d313821d645068a0f0cea15443b480a310760a34562837f16820c0c1cd865b0bd6140c24e856d0aaa1aba051ca3100be094c3568be118d214e46388a8d1466314c5f48de71b6a0e8c71a8e750df2002c0518113022e041c5c48b250b4a1a543588141122a2f143c440a3897a14ec0e68477140612542dc82e7121603ec10381a503562c7405980a306890b9e5018d7d0c3238946b48dc70bb2056c44588bf0cb218a42938b6d05ce299c54181ad1516222438c4345922a0d121feca1108fe11c21e2c07f08b904ae485837f102d01a6256806908262a3c508847f08e101d608b81070b7901a650883fd072e01a40958423052e284420a802d078a01d423843fd82fe28ea14ecb13099215f4205412b80d2284c4c48993131e265c3ac8aef141a284450786ad0ed2017c50c822d03761da450a8253025628c46278a3b0aa224941fe829c825712c4315812b02fe28ea14ec3db04fd04ae3e98a330c5e1da42a889f30f9a0f5438c853d02b21e9c1098ad116962c42034c069072e284403a847f08e101d65de8891146101a6034829700ea0e5c60d826f19921f4c13685511312264c4c78aef141e1ab4129876900be28cc095877907b630245958a0113fe06340aa872701ea13ec22a81ab017616f445886e5121623fc43a84ef028504ae134839713122bbc5088a0f0ed20a7419683690d5a28c409581bb022e336a095c6610b7a0504024812b17390da6142891108b20504095429d872e11fc2384069872e107403441879466284c14b8397183609bc6648a1104d203dc6208951053a0d44518828906d20af413e81d7156230ec0c34cdd81ee254414e8b16999321bc4904069852e01a2606cb6d19912ec65b68ba28f4f28cc3d38c0c82f305e438c477391162ec20b0c77302c12e260898cdc8ec31a141ed84430ec12cbe5088a3c90b727cc48e862f134e1c6439b83d4856f1814433414982920ada327ca2d14d916d647a85b482930524543403181da2db43598b35165e00c22f2c11714661e9c2f2430f9ad22f846298a3316f22e246c98d951932193c187885b18ad084e0e6821299cb044c08385b4938b1cfc5f289c499c720dc6ca8d7d17cd337e1cf833899bb041c2d94cdb8676147628e857899b3031c0264cd7942239d266ac62302710426518809d021214924a3c79d128d01de00c8076981f092c60745eb819e03442f54a81947636d430c8dbb15011cf665b853b0e79333e256817e949b11fc61547158c0a055c38a80fe8c1329342938609164d298e3108be493a314ec4e84a4990ae29224e2cdcd138a298a664ccbf198f14ec54347cf8f9e2c924f2c9e5147508461298783042116d63b485b4998b2afc1714cbd88fa11c265dc205041203ea1f4ca3d16ea0fa2659c27f05ae2942658c6050a9616a246cc8d9146518f6334863c91b31d9c46c4caf87d62d845668d7d081a32641b04069947611f41b180688257003c3c8812a95cf2b9c358815a8b1b0dd41b1858c995b35cc2fe4b45989e0a5c60d8a3a95f3107c57c44478c6a2d844eb861684e7111c02e837f04e52ad65a28ab4836328cc0b784230361326e2118c9a99132ffc608870a990f0a0420d804098d7184c6448c5480830dac0204c518caa30665f48b608db3319c36c4a6d97ca29b4608caf11b0d2e2e17a8cc896470bd413582ce96430a0c3e384e711b6182c29a4af384922ab43454acf828218bc23e8ace883308ac20c439387262a12525c92f072a2f1a309c61316f62c8452583ea8d63242c3588ab306a5069e0d38a34915f2d845574187946610b40c346b98d72372a0b0ca0315a2058445747738ee62b42043cc510abd01fe51b89150532116404382930fb22f145098905142211cc54e890b1622028403f4ae79206056a043ca3b04da11f40434ad19406125c4b045cb938224145088a9d1406125c2e54ac992d61e7422a854f14f92a86248849505ed0f56141879d07a9010602087a095332e8c29d8a86951b2dec48680ec94fb28ec4f9868892c71e4460846d1917e1b1c36845a383aa168a467c37508ad17ae4a8876b0bd508b61168a3291971bdc49948578572233c4658282900f12b40bb8a8f01920d3a3fcc3eb16c11cd639a88068fc70f4c55083ce8f7f32dc29d8cbf0e391d7e14d836b0ff229e22c8cd6917ca29b448c8d87166a2b246b88b6d0b2103b60768b7b1642292c5f446d98a7231c45908c8918aa) (ReplayFast.packedGroup 6 0xe7c5098243142207640128a3d189624bc03a839f073a1da40b68bc1147a0c84129805f0f222a742e585c5031a084a121c6ad00ea009451e832104a61da402f8a310cba087c0e687ef147a0c8454e85cb092a12442e2818d02aa06ac0d98355121630ec40b82431019087e518865d034e1f52109c7ef1462197405e809f01f632844068bbe83b3284451e832108fa11c20ddc5e716de2c944858062802f005c00a8915063d06e65bc8a38826704cc4404075837228cc012876906ba19d44d6807503760764190802508fa28cc4d6867518962d5423841d9942228f20ddca3b11ea076451e835d0ed228cc33a89ad00ea28ec47a8a0d0aa213b42de81bb06021fbc129805f04260cbc3f48521061627b43db89510b6a087c47a876b0b3a057210fccb90c0a09ec18184c71216205a109ca33135a19d4625835d0ed201d451d88f503b22d6c3ac87e106d628c453c829905262e420ecca3b10e227920dcc1b9142228f20dcc025088220dc41e8a330cea26b426a8a130eb2312c51981d903721f820ecca3b064211f423841b9958a28c20d3cca1195106965d58443115905ae51e847d1751051651d85510ed22eac144861f08b217b40248a7a804b00945088a3c82672094671411986fe0d5a046c0a1162101ce49d8b7080d307340a34025941601cc0348a3b07b60094640855114621e1c50986ad04a61da402f83d11422023444889251382254413f80f509f6283414e814f08b2043c1498b7507c6069c1f383ef05e1043e5fd8132821b2c3c099408d990215443b48a330cea286442d4069942601cc5188be3051a0a64149829b0f0e1de401280690ed224744e08b7114220fa44d187d31382280448e81451626162c49c84fd126a176c47f81a480e7023451d80250eb22bbc0348253021a01cc5de8891146101ce0468a3b04a601a40128aef0eb204340878a3b085a01cc508891d141a283c0e689bd1236172c1db857d1605043e4e0891d13e615443b489a70c5e157c22481cd10620f240508b110a06084c61c410d8fa6270448e89f30aa21da45198a19134e18bc2af82e50e322094418819102c212cc109853d18710236509802500d20c840398be3146101ce4e0891d15de0a6c5e2899b1276172a037c363051a0d6a02ac3f30fc50096012805516b628ec190839f073a28c45f1865d179a245202ac025147611f419087fd08e100c612f8a6280532ddc6164025811a284c0128a31005205ac018892f073a0e54595865d0e4e2bac47487d3180d00c6046802902da05ac22c8a11046100a60128a3107b61e1c3bc8a13011a01a45198675005224bc039839d072a292c32e8a0d081500a65198675004a1e1c3bc876900520cbc50089c10fa61ca43958055165625644598983159601d422a4029946619d40128a3107b61e1c3bc8a13011a15440348a11141a23ec01881d917220a1401485550815015651987210e561cb445988bf1176215403a84550c520cdc1d1403180020a4c4ff8bfb14f20dd42f54025811a01bc4978073073a2ae4012816d178228c45088bbd0f22094c32e809f0792078c39d402580de0e540468073125e01a45198c5300620c84196845908ca118c48a8029004a33845188a131bce38946e386191b6a1ab4634800b17c214e46388a8d0df21b9c6b488cb0dfe2dfc3bb85110e2227d45f48675142239d43e989c1196e1544729825300be051c4ef8a89021a2a245a78de71ad22b141b589171afa0d4c0598383197e2db463d8c7d036e01540dc821f143a02a2086cbcb021a32fc0598d7d106e20ec1bf899b0bbe0e6c1818b4104f2283c3ac849d0ada16c2018ca310d5a31a45f08c5317d20e545088e750fa627041ce8073125e002c29c8c71151a1be43738d6911961bfc65b8a131bce18647128e531b8e094c32e847312160dfc1c1837b1afa33845bf81cd0eee2aac54e84911622171456880a102aa063425582450792246450e821d03c62ffc2bf8711122a2c1c4fa8be3179602cc65f8b6d19a600c2086cb6d02321aca037ca31011a2844037816d177a08c2037ca110fa62704509808d0aa201a47298be10d5a31a429c8c71151a094c3b4805f146619d4086832f06420cb41958ce109ae011c6be883b158a0dfc23f84bd14062c442ec839b01ee19745c4806f08aa1f8c314897d14e623f45af410d942211fc23840479c6a379c7128dc70c3236d400586f90dce35a429c88cb0dfe2dfc3bb85110e2227d46298be9146639d465b853b039a11dc25e8a03092a0ff429c88cb16fe32dc6298be9146611fc03787e3008e073423f80c10b72042c08780df01b204340f88a1d0b0609ac219404797960c3c65f8b6d0d6631ec36d89d70bde00140238bf487fb245432e83fd140616e46f386191c4a35a46e3836b0d62042408585d911162dbc32c8a8316e50ff65e5830f068a32fa187ccb70a7636d46b48dc7037e2a1c6e68d711502361c18742bb9ae2193a0dfcd69155629b46638d708267309c2d5408d9462023444881bf065a11644fc8a59029a04ca0dfc7d3037e28045098a31057624bc1ce839f072a301459542bb9422023451888910463296459e41dd94b216ea0dfc08d037e2ef44488a30837f02340df8a31073a24bc2188253112226e432e8791013e19ec0f183c8837f0234508847f08e22ef44488a30816738d46da8e251b8e))) (q (q (ReplayFast.packedGroup 6 0x2dfc3bb85110e2238944fa87d3146238d41ab8d931b2a326418c839103760d140b14165852e0e5c65a4163905a0aec43f411b853a28ec0238ce117c228c403b8bcf18a628cc33a832f06560cb44e0824b0b0e155466b80f714261da44a88a9b0512187c2538623122a179422a80951afa05946b4811b1ca628ec30c8de7121620c441483530abe36541b58bcb06ad046e0e680e9893e17642e840959462017c41d837f157a127a03bc0470fa627042c38555146203dc14e8a3b0aa2284c3b4847312160dfc074807710de07343e98c5b0692172a03bc047053a28ec02f8095146601dc729816f030d01de0238be1012a31540768a3112a2161c54d80f7142611cc1bf8d7d07060dec4858ce1053a28ec5088cd71b6a379c3b481cd05121f4c2aa805f153a316c2e2852b02aa058c19d856b00ed03a6592829b0ba62d1c5944095808e161c54d895119c215545088cd701ee0a74509805f094e33540aa8c690676146c24580951ca60e5c23f8470812b2f8429c8c71151a188c1448a3108e60dfc6be838306f6242c51d8db51bce1da40e680778c322f8429c8a310496371c6b48e35153a124458880a1067a239410a8105052a176c04a821b151227cc5f981e3143a38942d0831b122a390c1fc83ad0431011e51880770ed20094182829d147628446e3824b17361bc42cf8ce101d235f43e989c11cea18646da8a131bce35a471a805f17c2042429c811b065e2f3c5198c530cea03b40bb8e530abe38940d48be1179e314c076832f06560cb41258a3b00be0a14283845913f231a40a68047163906a654d855512ea2dc4137842f01b603940718863148a0c6a08dca1117f601fc1cf878e80ef1da4012830517361bc42cf8ce101d227045098be102362f3c519867502ee394c2af829d1476314c3b485510de2167c5088e751426379c03b892b13061c0c3d34077947618645e58d691712092c6be83571b2a20a41058a03028e01dc544411b94221da401283050236032c064883482370a7451d8a110ed200941828a9d0922125462d8be10bf215445c48dc704962e6c378859f19c203a46be87d31cea18646da8a131bce35a471a805f08e6242c0d480bb052e028472981050416286c2aa847901ea141c2d98c69141e28342bd811b18e20c5c5468499063506363e989c112c2063419a42438d6624345b640db9c4a2f845e78c5301da03046e3824b1afa18646b4805f04861f4c424832f0496042406080db086601fa121cbe10a7238d402f890b10520c0c6ca810b0bce0c6a06dc40509b6036c45c810511822eca0bbcbcf146619d4197832b065a05dc1cb8989168a0da413789211535082e3e980bb138221245c48961066a09640c6828302b6055c22180f50b6505964c48a330512129c5ce804902c903a63b48025053a28ec41b80e9123a29dc16b891d13820c142208b710abe24ec51985cb177a0a1412140e994620a7451d84411ca61da401283051422371c712828d10761f4c73a86190aa236d45098de71ad238d456c824b171217e46708b9b03520cb4195831f1466314c33a861311962a545078a0d16fe1ddc288871113ea0cdc41689bf07e2377c6e682bb179615445f0834506fe0a3441d883700be0fac63486ab0a0e15545e5824b0bbe0d6c32e814d01d217141054337851a0cda1a2c613196e0d1408f435b89960c0c07d85af0ada028424e43579c4a371c6da85f90c26232c5bf8a950eee144438889f5196e38d418d80b30bce32fc1b786b283531f4c4e08c5b035202ec495886f17860d26647833485f70a3417d80408397072c5de43378bce149c2bd82fb0f250c7e2188bc1163d0c6e4658a9516fe1b7a187c431172609f214ec31b053a282c187431b942228f2187ca1301ee0d8c190835114220a641908a3110ee05aa14ec29d142228f2182c1cf17350a76505829d039e284c37a8ae1073e28c45f1887712290a760128769173509ee3a58856848b2db43df424395362e6a0ecc2a3095a0d920d4c5510ed22a6c07a810f146104ae13d831a823f32fc66340258eaa0092084ca3101820422051ca310cba328413e40259416009203aca310676197408f812b06a900963ab824503b2009451d84eb00ea10c447a80a3053a05bc2a8876900be01ec0d4832d177a1dc466e8242835328ec2188397083e05bc356825300be11c45f9847508f20c14016841503520aa43b88a3100be30ec32e8b92860b28ec47a826f180223b214ec39710122be2122ca111479028e0518a110745028e0ec8a3b1426379c0128e5309d6389430c88f50aa236d403a88c71b8e2f843568c690a7231c45468769142228f43ac8245196e232c051843118960e744d68c5519c22fa45bf8a9516da32fc66387010a221c444fa8305065a11645e0829d04850c1651d8a11147a10c473a89c10fde0a7421887d30b2628c46f38a3b0c3219743ea834f1afa242c05983051091028e0ec8a3b004a27043ac8a11147a154403a86ad0ed210c4051832d06560cbc22c8bc1050a090c1a48347147623d43ac8ce50aa2017c1cd833b0a06069428f85550c761e6450784550fd215e438a81ad0d190a7603f8279903e2632122c9c10fa6094c02f8a0118ca28c407a84e3018216d408883030a4a242c502424380be1e542788a7b1461028e0518a3c83b31d640128a11147a07644978c4b073a) (ReplayFast.packedGroup 6 0x24142af836b053603e43fb8a9b05ce28ec4f98317039a08b430f861b07aa05542a787190892056451880c1041e0c7c588422d93e628cc33a89c10abe1fdc52180f915360a6c1b5891d134e08b43b3862f10ba061c61c84430a9228c40c880c108aa0f5418f8b66862f27cc48e8a33134e1d9c317867510ba27fc18b85490c5a0f5218cc319095a061a18cc31914610c7e48186b08633061c14b844113821f4c059836b0182284c3588997107d0c5e0788b8e82a7054c229430b8b0a140a089c11314790c165f081ab195d0bde5d286030c110b9e51e832119790a7671286ff0eee2aac2888b5105390a7e33989ca853b38945448b6f138909de4a88a9084c7002c646424392621b320c1c23316f1047e2fc8c71030617ec121811e8467326417642218092197a0bcc6db0dc605e210fc3bf076611aa10cc2f70f4108564fb8c111471084e5fb860b17e9083636386ba836b0a4c0da420b84d627ba0f1c01707d106ee6be825f031d06d6022842d04d210120d9cd731b0e105a0d5cccd0442332a011c02300422a220d4c0e301ca2b8a0c9c0f101e62b8a00dc01900362a2208dca3b08aa046a0c7cbe517fa0aea0c3ca111479060e60b861282f329740db41778aae15041d7416987e239d44f4416586d601fc33841638326063a0a2c9c11625046e2a4887311d5045e0b78c9a82230734003849714221212082c07f184503d644884588167001c24b8a11072a12f203aca3318a61b6c60c4007941603d42c2858700ea001c51e86f5092600e651e89fd096d001e02f80f50b1203dc003807502221f4c518824b0b0a161c4e087ef0aaa01ec5d582d705120c040598039164a242c47440398b0e16145d5861f060228c41258a11007205bc1cb8ccf083e0414137802d082a0e9415587b30d6a044a082c45511ea0414190832f061504165f98aa8807304444e0858901ee161c2c28bab0c3e0c041448555141a1fbc518824b142223d42a8876916e2283c4cf811701e211fc0828039121623fc18180fb0c0a028423784a30df900e62178a0f08aa28343f788f50aa21da440b88f1102200e43e9860102ae12744dd40398b5200e40c141058fde2704518824b177a11c41ce89f90f22027c33d810517a203643028bea822f2704433890b11d1044e5de8a9c81670c043b484ed135a19bc3118b71036a02ca088c0f71462092c1bf830301ee16246508a3106fe16142c388f517560a24180833109a6226c5878abf06562f040a240f58236282c0038075004a1da402f83050226058c5cd86f50de21bcc5d5828501ea28c45de85b50182044454e80ff022e04120b1c00700ea1da4012807b17762e6a08dca111479045e485808c8227044c00380750fde1da450688f50aa2017c51987e109da26b433a8a910b7a283c0ef87d31462030408880ff020a242c0508817093a131a089c00700ea1da4012805f02262e6c37886f3175603d408385b48227009403a80070ed201ec5dd8b9a820f2c3451840dd9746331a03aca0b00e9036e5c4828280ef31c4546407580ea161437980250ed22e6a03acac700ea28ec003832112960e5c23e8a1108e101d603b875d00ee1bd451e86eb039e28ec1908a9d0922125437880070a0a2a7c62d8ae1125e284c3b480db13820cd40c68b7102aa1aac32686510a3e28c4125839f073a0c8402f821313f22f0414281ab036601d206dc077000e1c0c25d40b380be055435588e6812b05a45d64077812a28ec03b832108fa0e5c5088470812b284451e40778166025400387ef1476284c03b80250ed20c8423e8b9b01ee161c5088a310aaa11c406d839d0c3e037462d81d7178226e206ec0dd146210c44e087d30a56041c48588e8820f2c940ad833b10fa17d428d40db8ed2009451d8b9b01ee0c8406d8107178a316a083c769004a001c5cd895113821fbc5b889ad135228c407b84310fa6255c0c68961020e1f3c48588e8820f001c3b4802517361aac5188a110b0e03dc218833b0a2e146c1e3838b0ad20d0c3268723020e176c13b897e820f2704433890b11d1036e1938a3a8167284451e4095812a28ec509807708620c84059829f043d02ce51d80250ed208cc5cd4095942228f203bc007142228f423e8321146619d44d684711895001e0038a111479001e3b480070de600942c28b9a800f282c0034047996e3032003ca13053a011c4e08a3b0aa200943b48a010fa628c404a892b0fee21bc664820d165606344688c1d04de0a0c0898117016603dc03b815b1216241c239816516e2098c5e7872f0e4628cc458800705cd02ce0128adc812b011c3e98a011382009458d80cf156d01de1468ad906fe2d045944047853a28ec023861917c214e4518824b1b8e161c2aa8cd701ee32dc6da8a131bce35a4012876919c201dc1978bcf1466314c33a80ed11962a545bf87770a221c4408d87f7124a3324712826f13ea059472986af141e283406d85010226045c08388630dc631a434a8be90e1a2db40038cbf071202cc04a8d7c81b70a7451d8077008e046c664826f02ca24943fb80dd14622f3c5198675065e338412585870aaa335c07b85511426379c3b480db0fa6270407b809508aa22343ae862902f1036e5188bcf18a628cc4e08a3b049636d46b4805f1ca630e4217816301b62f2a0b1cd7d147618646e38db517c214e40768a951196)) (q (ReplayFast.packedGroup 6 0xfac5b08aaf037622041f88ad50e9e28d42498dbb1b96255471488d51c720e9419e83ed060a1b32049ca4f147a11fc2518a1300661f4c51a8397039a11ac501852b095a11c4196832b092a2bd4558812f052e271c12d813d194e2be402784d90162113413780ab089e248404b8951146207b40aa81f503fa0cd403581e9047a265404984d315fd07b611d813d052e12b40e6847f0206194c32e87f1169e160c0f68a46878f293c25183c707b60e8c206418f9afa2dfc555818f03562a1a206ca35144a29bc2aa43c79416293c2518a131796394c6708dc707461f4c71a85f919460ba423288a7053e32ac3df83d9068632dc65f853b1bce18647128d7d18ce28d4543825f07c21c441e387ef10a628c45f084f11b6a06ec31881691b76179c0d98b7709090f1e6be8ca308ca32ac2fc82e9114e1efc65b8cbf0a762a1c12f829f07b20d0c1f08dc7146a0e8c71a86191c4a319c1e383eb18a61032278ca3d17c60c8443b829902d510362328cab197e2a1c6338a3117c212742fd821513ae0dbc5b78168878f389438889f51afa35a46b88d87074638d429d8cb71946124c10a8631078e36f40d488b5081913ae2a3812089bb2f8454c80dd17ee2fd44eb86050c2d135e5198c530caa1fe226ac1b31b75134e5118bb9100112de51a89c70cda227202ac47f072a0152258c48f0f760a0a253c4551291128e5188a37141628dc5098a3b10ee128c51e832117c60a640b54107947a041c5f144a3942228da223cbcb088e2d82240cc6717960fac29d8cb7194628d42458480893b35f46b48465195632fc5438d711b0e319c51a8b790d92126664c85fa892735f46b48d711b0e14ec65b8ca303661b24639873c891714ec65b8ca317961cf45668447912618d422380f10bdd103639e840c890b0dbc2fd873c8903319c2408b35195d12066be8c67146a10345c38cae88f304a42d940dd998e0374480810888ef141c0b243e7942628f451d826d064e0d8c190829901120f9a23ac297064d0c8e4aa850d06822d74366408994760c8c044446f8c1e156a232c5f918d5117637c893288a735a45f3443b94661dd406c435b87e22b54389895513ea38a43a78e391c9a0d6a20acad506cb394c1b24413857605a2205c7b9128d0f1e71281691102179c1f88b7700360da45b08b79078d101631789a707a90ff67258dbb14820e921fccc5718fd0ebe1d7861287df394c2fb43e99c9617c21f3c47d0f2d0e962f8827707490f96092866287c738d456a43c7959a1ae44aa421593ee0f1c10a43e197fe32241e3c59313d50f061498bfa86d338941b443bf964a11521ddc32b1739007e509801e8767188c56b43af921a31fa198ce251b960c7c1f8833115aa38a43a78955053a375c1c688d3075b09cc53289ce86b70a741ad43a584e60e321c5cdcb03522d62145c0ed121a0a2a1b4ce29066105a6388888113ea05a21b2c29d1c960d6e1c685f704e50d5e44083c08663389419888d50bee09cc1c6848106931d3c19b84cf1c690d167148330868735f43848bfd0eed0cf63ad8e4886770f843a04337937e1d02198c9bf1c790c7e6e78de08637373438d43199b9a3782185c6330dd10be637086e8853f18cc373400b80161b9a14ece750dad09de73a86dc84e739d427f4231846228f2102c555196507ee5648a3a83e322ec36841e381e60eea0e5c6f30615069e5088a36834b13dc51e4171851a09ca04dc00d013504e606a813882cb161c14f41598c7a28d2097cccf147904460e8812e8213037c17c410383a205c2070c7fb09b9019e4828066806300c40dd40df8c261aca06ccc291465007e00f8a11147902ce4e083e4803f28c400f8431095e07ea00fc4af146203840e68ad90fa62704125836b0182036400f839f073a01fc1e28105063e015c48b84630212051c2e180b31081007e5f0853918a603b406c8a3101c2371c0ac81a51ca60dcc50883a308fe073456c87d31382092c6be8d690182379c173846b192a36d45018ce10222037c081814d026e1f8c00f86f712662dfc71a8e750c661b9c30c8e2516de0a744c2831b054212ac4b0895b0352028422a8558820728c456c87d304960dac060807f078a0c7c02b89171082222c08488b8803f007c0108ab481bf28c4085805180a216e206cca3106e628441d18ad90fa62704519836b0182280447d831901b224bc1cf839d00fe06340b2810481b30dcc5188a1115b21f4c0608a3311f60c6423f81cd138211ac0fc820908fe07341b58a310182044441f890b063e040c03f80d901be04dc0f841a581820a945f8416590ea2b9a083c29903c5038651880c106e6092c03d816506fe017418181070aa223d407081a5034e072c56141a594660c0413b4165895e06942188165146106963e989c10fde0dcc03d8a33095e0c042a888f50222254454887af107e30c454d81a483f7030444883c4830f08140fd846a82b3284c0c3890502b228c4218816485170a2c5bd431985361f4c1b5859f063e29c218bc91d133a26dc5b8422d8a221c4a0acc18702b208b406280c713f108b618c8a330cea290c4e0855f01f21fdc0ac892f120a061c18b89a70c5e2a6c3b381cd05360dac42e85d3063e21d4116861f0c361154074824b14610c5e0c38a3b0b9a031406389f882b328cc18c8a11134e1d9c317867510ba290c0c3891d1382) (ReplayFast.packedGroup 6 0x32dc65183910c6a2f6c11742a384d20e6460d4249942228da0edc27d08b2027c2d081db0791022651d826d01110906256839708e108d621383cd07a602ac1fb82808213328c6298109046908f614688910f8505fe712831b13ea38d40bf42358a762a1a117cca316f2105c01181b70e7905fe6dd817e8357328c5f081aa83fb28f406480cb16ea20d20abc157093d06ae0768cab197e06ac54341f59c4a2dbc16f816883db17044ea80fc80a7014c5058a3683d70ba414f41c597ee2fd42f7860d08dd06ce621868a830300c40d98be481130d8c044417f9b960cc45eb835a822b09245568240814b2d5c1414053860a014c0bf8a11146d02461bc835280a72ce41628a37142628ec51b805307b628dc2064053806618847128de71b6a17e465182e908ca229c6708b7f05b632ac51a81150caa319c0488c5307d62a64380851114762ce418286191b8e1c444fa8a3d0a7628dc71a8be1146232dc39e8d730c9e22041f88ad50e9e02946b481cd06fe0a8c3b58669072e11fc27689ad01b2131436282d5057e09ac15a82c106a603dc2b2818900a6160a052ce351c4a17f40528e351c4a2f2c2fe8b791b76372c4aa8e291c7223541d28e47067a39141f6897d12f608bc36640a596f2390c1fe4091860a045451b8a31167228f41cb825b15f202ac0198a3d072e1dac23f8a3b039a14cc2388ab1014a013c19683970546071424a81cd027a11fc11d81ed03fa07d40c0823503d62a84523895301222d3c3d080f714e904561828b39006628cc08a8a3d04b6107c1cb82a30872013c1ef82f0822b04545098a36822b338451b8a3b022a0f6c206411594662ce451e85d5047600cc3108a35060a0e5c15189c314620dfc6f38db5179617e465182e908ca229c5bf82db1956319c62a83eb09ba1c042888e3515f209bc12d80ab027a2f8423f8a3b1c4a32dc245853b039a14cc2388ab11ae6371c5018495065e0cb4027864f0c321c440e2888113ea04740f683f102aa07f40fa8ad500d608f411a81eb0e9e2d244a9809105ba0d4c5bc80f71b76372c4aa8e291c7223541d28e47067a39141f6897d0d9a0d846b488f510d204843f4410194620454080444793ae02bc3a987f50bdd0f861b785ef000a2ad21e3cd6905750e4e17b87a90bcd0d061ba88f50b1d09063e5824116a50c161828a36866338d46ea83410c322254198438f81de17ba182ca31071e00cc1828a3d051a284c5f1438f860a0e3c51d82c507b610321c7ca31060a00cc1c78393146d0e3e1c78a36872728f40e682e706fe21dc1cf889b142614521c7c38f072613b451a8a3b11ea1dac2b383ad935a19b433e855501650e4e51b8a131bce33841828dc718ce2f2c62a83eb146628ec30c8db5146a0b1471a85f919460ba423288a7053e32ac3df83d9196e32fc29d8e531c4a2a1c38085110e220e4c0b486311c8639146dd897d12f610042f78b490e7a35cc20b8be105b90e4e6518465195632dc65f853b150e319c62a83eb146636d451a85f905d2229c3df864f1ae6122c5f0438f946e0c141c78a3b142613c21c7c38f142628da1c7c619060a0b142fc8ca305d211944538cab0f7e00cc3108cb70a76394c7128de709e236d46e38bcb0bf20ba423288a7053e0f646b487770a221c4471a8cab197e33845438d71057605a43188e431c8a36ec4be897b16f217bc2fe8acd064a2f82162c4f914790afe15f82c507990da663384d71469024e6338a35146631541f58092860b284451b42c380be0b0a177c489071d08be2f78360842b389451d8db5006236ec18d8dcb13ea0c7c1f8836915aa25543a78dd51bae0d0414e88dd075a0e320f4c02314b506ce65180230036064c1178b49115d00ce0198a3681632d0c141409396c2240422340338066024c5278a35074629aa049c093149e0e8a049ca0b1426024c5278a3d03d202c401984a3146a024c3e989c9149e24945078a0d036507a66278a30836724743b58a3d039a14cc1cb8a0315a22bd4295893d127e254438f88c10f5502c65188c6718aa0fac5198de70126371c01985770fa628d44e48e350bf2328c1748465114e0a7c65587bf07b20d0c65b8cbf149e28f40e6853b094618646be8c4f1b6a33842888a870e2206ec44083f107ea1cfc48e8b0b132e2f8424581b31b76372c4aa8b8d1c960e947238e391c560fb429983970d9a2b4457a8481127a35a442984a68127328c5e58465195617e417488a70f7e35f4019894b1ad22aac51a89c9123a2c2c5098de71ca6371c14f83d9068632dc65f8a4f147a14ec251861918ce28c45f08ce1150e0f8438880b1014e0a6c5f18db50376024c31883eb1b76127462940b199462f2c2328cab196e32fc29d8a870bf20ba445387bf1afa35a45558a4f14663154240849d1b7a085431840978046064c5a44093994632ac65b8cbf0a7635f454384930b2236ec38986308067128c5278a3d078e00cc1ed839708fe103451a89c7083a192450087d314de15541d583f307261f8c137814119920bbc33c4033878e293c51e81cd072e11fc2518a35006611ac50187d30a56024c519876b012e13b433e8c371755025e5278a3d08fe128c50980331c4a379c6e38bcb025e36d451a80931466195462984ad19c235a471a86190bf2328c1748465114e0a7c65587bf07b20d0c288871113ea32dc65f853b18ce))))) (q (q (q (ReplayFast.packedGroup 6 0x185213ac26904e90c4645d88ff11de0c421e9c12316c50f363038534874b110c1cdc95117310e66448806b14222df20c1c9551b9636ec0c186b6872728cc51d89a713e60d6a1bcc7b914f909e647a827886bb165c59643018eea0c021adca3b0aa20c1c5ab845681230a341af809086630aec2e78d68865328cc336877517ee2fd430a860f0c1a2154183431b95f61a22160ca330eea0b02182c7f70ff61e0c4e9856f00650c0636084e718c10b0633b8a14857f0c4c00386ba856b284451e428b8c8228044b589c1123a238a124cb350db6185210ac9c10fde123c5e841f58c8614b20f6c0590735076e51e89fd123e278c43883288363152c30285ae835f2f9415d802303262d2402341ab81be32fa0d0c0471191067e3ba862f089105fe3f08c54822328ec1c4811082eb280432487830e6105a651d845511ea15443f48283065e2fcc572415d86022eaa088c4ef0d0504261e8895081eb25ac34940dd8f0a119a029ca3b1182014a05acc5501be328c06e854480a715342e44043894e28ea001c249147a000c5198053146203641248a3d095e010a044c42d147602241368ba68087092451e80031466014c518810900a609240018a3d146628c451b80b51ca617e465182e918aa184c4538ce116fe0b6c44885d508fe38d407a8cb7179e10c45ea824b014621dc04f81ab1b8e07f450d808303b635f41a18db50956284c3c080310a22379c02181f4821301ac2dd40f5947a224407a832d08b227e40a687a481eb20d41828088816b28c45198891147a08ec2ea842d027a11fc0d8839705aa05bc08b846b08d209ac0d78435087e02d41968459148e194c088837b033e06840f682808007092451e81cd000503664488a58800709241d1800280d7053c07a4003849228f4257800280af09fc2cf87c4800728c412480570fa60afc51e8053146e19d44e0847f141e28340358bcf000624bc4c98991130611ac7298a0301b2025456582e502ce256a06cc249147a014c495892d12a217e465182e90e9207ac5188bcf18a6184c65587bf07b232dc65f8a1309e236d45f08de70c32371c29d86750ed638d47128ce1150e1c0428880d91ad20aec0b48e450726071400c8108800717e465182e900ae1d240f580531462092451e806b179e314c3098cab0f7e0f6465b8a37057e284c2788db51bce18646e38e351c4a000c1cb8e5302ba0394077835d0a4e35a43bb851102d20aec67081aa82bb014c5188057049228f4035800308c6277c1258147072e394c5e78c53146e283450782bf142613c46da8be11bce1f4c6e3876b1382338408483e1038a30ba06cc4ed11ea03640c4815d024e12c2084cbcb0bf2328c17487490c2632ac3df81eb07b214ec65b8cbf150e1c0428886191c6a09247128635159a35cc327816902ea05fa001cbcb0bf2328c17480570e9207ac0298a31049228f40358bcf18a6184c65587bf07b232dc65f8a37141a283c15f8a1309e236d45f08de70fa6371c29d86750ed6270423f846b14061714568818d02aa071431a8aaf0e021444001824900ae28f402982bf146e284c51884f11b6a2f2c2fc8ca305d21d240358bcf18a6184c65587bf03d60f6465b8cbf0a762f8431a8aaf0e021444195832d141a283c1258de70c32371c3b58e3508fe3894065865d19c22cc409b8acd1ca61f8c6b984030802193c55a816902fe00640ba400399c22b346b9864f042a092c30c8e35147a11fc7128137054a1f8c7298543080610040b4817f12322ad417b8b79000617f40848282842b0854729817f082e17f46b4822f935a02ca10ac32d122a0cac1978997151e2e7460d82df063505d617b8a65045e042660f8d6880d7092451e8053146e28345078057057e284c51884f11b6a092c5f08de70c321f4c6e3853b179617e465182e90e9232dc3b589c11c6a11fc71281eb08d211b450d824118b60e7c1ce8ad1031a394c32e81c508e60a2c485837f19562c446be87bf197e02841ec834309560f242888919043a338454381bb042a05a45bc82f714ca361c60f89ea80af092451e84af146e092451e8a13057e19d43b589c108fe28c415a832f065a0cac3e98a0107b6307402b892f125624b42aa8951050a038413e81370fc616fc141845500d622c43938725070d015e15f8249147a014c51b8a1314620ad419787d3183a0f6c50083211b6a371c195832d19c22f846f38a0d141e19d44e08bcb0bf2328c1748a25178e06346048c690b3e2b8c0e283af114e0b6c5bf82df00ae0e5c1cf89f91ca630e432e88e9050a26b4629810918c635a438087c51ae20aec2888c2102fe2b4c5d04057849228f402989c1146228dc15f8a13056a0cbc3e98a01031a0f6c5e3859f05be33842fc8ca305d2289463483af114e2dfc16d8a0d141e30240e28c1d1656055430c83211b6a371c1958be108fe11ac02b8a37049228f40298a131bce283450782bf0cea1dac71a847f1c4a2f2c07b865d026e2c743d287e302ea04243a98e5318721c0400c89ad0a220e4c1604057866204dc22c805719750cc63f18c9d0ea50c6e15e8352860b284c15a42df92160dfc0ad42c19ad2104a15aca3d08fe11a41ce81fd07b628043e989c1147a11a450d82b508e50afe1248a37147a12bc51d808907ce2cfc0658a30856b2584525818d12160dfc2cf8c49102e2c942f0422f8a76) (q (ReplayFast.packedGroup 6 0x19fc4e08a3b142215443b48505091e0cb419581330a3a150c22986f10de62a6c2aa8057175625d4289826f0eaa055c31f8697033a0b144af4157946228ec2a88a3708aa0a0c383843308ae245432e8b411606242c0ab445398ce098c5e585f908ca232c6708b7f082e28ec30c8db5146a14146e384211bce28dc3b48551026614742a18e2513ea2f846be8a11093a03bc4498527058a38d439f829d071a09cc2408ad507e222040dd804707d617ec62a8c990fc2114a24eca37146a1da45cd877b04a6283463382630bf211944658ce116fe105c51d86191b6a14146e384211bce1544099851d0a8638944fa8be11afa284422a82c51c6a144449785550a7a149c57181690e7e35a414e8aab17ca1272288ce251b8e2f2c2fc846511962dfc51b8a0f18ce270465b8a3b142218646da8b7104f235a4555851111fe2c9c39f829d071a09cc2408ad509330fc44408be509321642099cc6704c617e423288cb19c22dfc20b8a3b0c3236d451a8505091e371c210832b146e19fc4e08d7d1422379c3b4829b0fde1fdc6b48a9b17c22e6c506899104a61dec0998a37146a1da454d8b9b0ef6094c5068a3b17c233845e585f908ca232c5bf8d7d1ad22aac6338263082e18646da84210a0a283c33f8a310fa6270450885511bce039407181a9042622d4296851506222f942fd80470cba2204464828907e22d641d283f51b96028445589550b46258427e83ee8267150c71289f50aca18fc2ac841512be0fc40998c848acb38942fc846511962dfc3f78d691556371c51b8a0f1476284430c8db508aa144447f8823164e36545f2888107e20cdc14e838d04e6147c2404559946e28441d1451f95aa0b1471a4511979617e423288cb16fe2aac6e38a37146a283c63387d3138232dc51d8a110c3236d445b849f13f6299c5f2888107e20fbc4aa8dcb16b2232429d81cd058a2a1c5e181c50bf606ac48080468a0b282c51b448f98ce098c2fc8465119633845bf8417146e28d451887d31afa28ec50885510ed2147c51b8a0f0fa6270451d8a110c3215446da8de70ed20a6c3f787f714f235a454d837515562e6c50689910cb604843bd847f05ee11c41ca839f073a38d4288865d1c4a11cc6e3890b084214144fa89fb0e7e299c247451f8a3a151c0e786f10de62a6c62d8a9d0aaa015c00084970a3e141432d81fd0709151e51b87690fa627045088b9b0a8e032406589f908fe11c22a3c473121620fc35381cd153a2cf449785c48a8728ec3b4891d124a137c54d8b9b04a6073428b41618aaa1f4c4e08769124a09fc54d8b9b039a094c0b0454187a214e63e6827e82c315443b489f30c4e31dc0b087188a5b2e24420812508f1037606e80068a4306c4181451f9406125c65c818d050514763e987fe8a2f28ec4f985510ed2110c1d2827f1442028429e8283176e0f2228ac9c30a2a10bc28b451b87a62ca434e451796ae10b428ac50102420db4265890b14d22104166812907f5144651d89f31616115a286c90b099511b63e9852b0b3d0d0e32489c3140228945fc88e281bf35f45e585f90c261bdc1a1870916fe326406f44679afa119c2368bfd119110e66be84a9087114160c6888b0fd5140e0c6815a89ff319c1f58465146a011c4498c6717960fac2328cb714c2011c1f081aa849332dc5e583af008e092408f44fb84c204420d0c1a116b10a4640d8290889b186422644cf9192133a014cbcb1c4a0fbc56a89550692372c14e8b59071a32b413982ed0052120227cc6af0ad913de6da84d51b960c641f8832307dd0a7e14f8a3a87c72f2c26a823316b10a7e22b845512d906fe5e58e251bce0aec44083f107de25546e58b59195a0bb45fb8bf513ae18145328337053a0e3413983a307c5060e6b48e25179617e437b829f11962dfc20b842113ea35f465b83eb008e297c0df88c911020fc40c183ee879b139c59488db079913c63178c9687c70f8c24044ed919222041f883ef15aa25541a48dcb053a2d641c6801b04e6179c24044d787e2133e5ac84d68647133c077832289bb135457444d79b9625541f744d59afa13521f7ce2507dd134e3a389770ccd133e6da8a3b12aa2bdc191cd7d06450fbe1a28349053a0e34139848107de133c71a8884882b38d407280ef18be149c7128414898b0e54222443983722ff421c436587ea0d92258cde7176a2e32253c58304562b7a251ce47091107d64ee81f4891f2f9424744158e7e10521b2c74f06c912761c6888107e2122a249ca3518d2231c569448f91020a741f8838d09172b541c0c48104e50b761c085f31ae60b720a4c1ab02910ebe2fc83af08c901de36c853900ed09de726827687df39341f744899c9a17c2242ce4b04ed120672583ee88df35cc516429d9ca60a72236cbff0e21119e3858710889f2ffc389444d8e161c4a06fc0df0c2110fe5b6861088731adc51c41758dd605d202bc55500ad04161b58104863723ac18d420593ba081221aca11146d09061208a3c884f27f4452409b8cfe28da00bc011002d0086010809a882f0f641a1441396fe0b6c1a1440186fe199206ec15301b90e863d683a087fb1a1c3b043f790da2afa1eeca3b13e61b4a058c0b11475085e1ca889100d608c20fac1f504fd078624b85a1013e078410b43d7872a2e4417882690bba0f741eb43e788aa123430e43e1966a) (ReplayFast.packedGroup 6 0x6ec5f28c99023d023606c8c69026628c451d855119c2379c51b8769017216145f08dc70eba02345e78a33034219d44d384f113e6249452188f903220d72046ca37017216146e38be101ee03646348a310266092c51d8ce11bce11cc046847312161f4c4e08a3b142215443b4889109320a6c2cf8b470c3e049422a84570bb202645f9408d921606842aa8a110aa21da44f98925153609fc31381cd08922a7404683c8834328ec5198c5302ba095a092cb29163102e606c8c6919c228c40998a3b1bce049405c8bcf1b8e28cc62987e104ae2f8205cc125026628c451b80b9147628cc3f080d918d2314c1f58a370ed215444e087d31462044c5078a0d039a389406c8c6904c617e41d788cb19c22dfc20b8d7d146e28ec50886191b6a379c54e8c5b1b8e125c2108e3513ea068459e892f0319095e6b48e2504c617e41d788cb16fe105c51d86191b6a10844fa83eb1afa28dc508824903060aec4648b350db6220448c84d6841b0fac2fc83af11962dfc65b8a371476284430c8db503521b8c5f081d7808e06fa0d0cdc70bf20ebc4658b7f1ad22aac65b859111022f84094c3f1034102e63b48a3b0aa227043e98113142204a430f84550592075c06480b88253270450882c9050e03242cf849882272e240894125946204cc12589c1146e28ec50885510ed224744f9892515362e6c0128125179e28cc33a89a7039a067c162843d0a2e31dc1e4862b08aa3302092ca3b124a2a6c48e87d3138215443b48113024a0a4c5e284870a2e242c1448b68824b28ec4928a9b13e6247453c8375039a2cb430f8516822704841b68a790536211409281290311036651b8a0b026628c43e989c1146e28ec508811310ea036414287fb0a0e11dc41f8a33121611cc0648bd481b328ec089887310ea28dc0998a311422110c2aa84df0c8a148c35a8a3301b22a720e7c7451365044e51b813314621f4c4e08a1102260a143fd850708ee20fc519890b086223a40648bd4822728c4099820d1c4a28dc33f824b0fa6270451d8a110c3236d46708de70bf2073c2c280f717c215546e3875d04ae1f4c4e08a3b142215443b4829b0b3e0a2430f86450272148c35a8141146622445e7842d11d2044c5a3890b03ae27e414f85011631095e2898759093228cc629855d02ba19542918a9512a2015c06f8975084209bc4fa825706b218fc35e83a3057d0d666da8d7d1ad212745e585f911962dfc5558cb70bde0a0c1c88295008e1644464888107e20fbc4aa81cd08fe372c5ac8a89028e118c52b425788e6242c41f83a3000d073e1ac8a31026628dc33f89c11422095c31f8453039e1bcc2aa85c50eaa2a745e78a330d7a0e8c15f44538c7e28dc3b4867f0fa627042a38b9b179e28340128a33060e20fc4c188ff08a5095e518813306b21f4c51b87691476154428e820d1382284412b86f31536155400089750a2609bc16287070866001c22b865d107e0e14485832d122a132a12bca370ed228ec2a8851d141e1f4c4e0854717362f3c506877b004a1aa4519883f108a23fc22985550a7a0a0c12b885909dd12765e585f911962dfc55581a904262f941c88881008e0fc426744998fa610c4474890b107e0e8c003448f85be11ca229ca370ef619fc50885df02560b1419a4359946204cc51b867f14221da43fb8a9b173626444c386a90b8a0eb451983070a4628dc518813305361fdc54d867f1b8e1da451d855113821f4c4c38453024214b45ab836d12162f3c1ac44539736264435485c517c21fbc6b4820d1c4a35f450886191b6a33846f385f904fe0e94143853d0142149c57182c918a615744658a9516fe037c555842117ca27d444083f1066e0a741c6827309022b5471a81cd181d0eb6448811303ae0b264488bd4841b28dc507867f0fa6270451d891d09be055c1d680c30ff603844918507058230e418b8513107e18dc506894311fe0b2445f8c430c7e0832164ca3b13e6288432b824b0fa61544058845506da29f418d826f126e2f141648ad1028e17a21d6ca3b02ae137c492891d141e1f4c4e085510ed2150c54d80e501c614b418883a517362834455877b0d52304a099ca371416338409987fb146a28dc23b8a331b6a28ec2718d6908ca319c62a83eb0bf2232c5bf8d7d155606bc30c8a3117c213fc464809717ae098c20b822d1bce0fc41fa8a111b8e372c4aa83ef0aee0cec14e838d04e612045c683a31c69025e65b8b59012e0f8a099ca37146a28ec09988750886191435a8a0b146e28440e68a9c826728dc099875d141628dc0998dc7147628d40ab85850aaa19fc4e08ce11bce114c51b8de719c236d451d861914222f841d68a350aa20a6c2cf82890c3e191409c85230d6a1154519842d039a1c5c54e8b150635114e3ac84530c7e1a5c0ce855912bd114e51b8555141a27045b88db5147618645088be1075a154422a8453103a20643454453946e36d451d861914222f841d68c6704c62f2c2fc846511962dfc20b84211c4a27d45078d7d196e35a455582c51c6a12640d0ce2517960fbc56a89550692372c14e838d04e6120472285e7038a2ddc00d85fb03410eb66338263179617e423288cb16fe105c2108e2513ea28d46be8cb70352084c45a85fb008e06ec44083f107de25546e584d516b20bb44648c55075a35a20abc92509be2542099ca37146a))) (q (q (ReplayFast.packedGroup 6 0x1da4216811f166a1b540db841b0c0623bc13585ac823f38946f38a3b00f635a42fc8465152a232c5bf87770c3236d421089f518ce24ac06b8cb7146e284402381bf18aa332461c888f0d222632075ca370ed228ec2a88b9b0ef6283c50680bb17c2029403d8d6919c22f2c2fc8465152a232c5bf877718ce24ac06b80b91c4a110c518808d051a284430c8db51bce10844fa811f01d638d439f829d071a09cc2408ad507e2220415d80570fee33243658513111e011c4c685fb00922c8c5c0411f817238946f38a3b014a338451b876917361dec5078a0d17c224ac06b84431462047c51b8a110745047e02b811e822728cc6298655029206fa087ca3b12560004221855105c61c7c32e826f03ca144c21940eb9476125c0e684c4814b02e47128a370cfe28ec221808d1462284430c85511b6a33846f387690bf22a6c13f839b17362f84143853d141e283405082530ef604cc4fc80bb014a1aa435282c91b8e31f421d855d1ad2232c54a8b7f0eee10844fa80eb179617e42ae88cb16fe314c4e182bb008e0e443e981cd097a12ac539861512ee0ca2075c88107e20cdc14e838d04e6120456a8e3504ea258a052ca370ed228ec2a88a0f141a2e6c3bd80bb011a28c409982530142270c3108ce11bce06842468bf3065611646e387910b46111471a8a03021e260c05280f301d61f2c50f88ff1056156c277817f14e5029651b867f0ed21b2c0528bcb0bf211944658b7f18ce389465b8a371476284430c8db5085a044c19c842104d627d45c0873f0bf60a74023838d04e6120456a83f1110205845f2410f938628ec2a8810f0f962bcc56d8bc2821f17e423288cb16fe2a546338e25196e28dc51d8a110c3236d46f386cb02521b2c5e585f908ca232c5bf8c671c4a270c51d86190aa236d451b8769022604d421087e313ea02bc223810f050617ec1f88121008e220447a83c6834333845e585f908ca232c5bf8a95146e1da451d8551141e28345cd877b0176023451881331c4a0a343108cb7142218646da8de7074606846e38e351306068c45e8ae5145e1c7c6b48a7904de1ddc22c8421026e27d439f829d071a09cc2408ad507e2220415d853b08fe27bc25e8433150e0f3c6298495084a10a408e81aa834728dc33f87690d9602945e585f908ca232c5bf8c67196e28dc51d8a110c3236d4089842113ea1cfc14e838d04e6120456a83f111022f940d1820b1701068e2fd804702c106866708a370ed22e6c3bd82531c4a270c0468a3106fe0a3451d8a110aa2379c6e383a3023e28ec3e588bd05c628bc38f80cb14f2095422c81d5178505fe35082b2814b0c1c0524161857611bc6b4817f05d902ee29380bb164d04ce1bf80cb03d904a65198c530fc20fac6b480470eee0aec0df842106ad047e51d86191b6a044c21089f50bf211944658b7f146e19fc4e185510ed21b2c08783f11102047c5e5846518ce13fc0238c550bf617bc31481a30e31047e15d8d6904f202ca087ca371476284408741138bf211944658b7f152a1c043bb84ff02fe35a2087ce3515aa10541a48283053a0c441c68b27070102e651b808d146202e206cca3714220e8a05dc8ef024102e651d84df0886270c48e837f051a15443b487d3124a283c0ab8a9b04fe0e6c2a18b9b0a7a028450680e502420c44129877b06da132c27e8a7901960cac3e187910b462f0a04cca3b13e61f343dc898714fa07ec2078454811b28dc505808d17c228dc51d84e301b231a40998a3119c2379c04c80b9147628c4099808d01322f8451b84e31ad21fec2c380d918d215446708769118e2f3c2188dc7017631542708165021e001c0a98914817738946f38263179617e41d788cb16fe105c51d86191b6a10844fa8cb7146e28441f58047037613dc11981be817328cc6298dc704ad026651b86870186033c3e989c1142224741608c39179e24ec56881cd1539023651b8a0b0176389451b80b917c203dc51d808d0886187c439855510de0b5c43a80d918d2098c2fc83af119633845bf8417026628c43e989c11afa284430c85511b6a379c3b484731b8e242c21081a113ea231c0898c55045e28341d18d691c6a001c5558bd901322d1c0928a0f023d044e7128263179617e41d788cb16fe105c21089f5138235f465b83eb008e06ec44083f107de25546e583e309aa23241768d6917ee2fd410982b6817728dc05c80f71476023422188730aaa21bc54d8875146204cc12587d30aa21da44f986270892073463b83c91406028405d890b141611ca05cc129146e28ec518808d10ea12bc3b4813317c2092c2a889c10fa6044c05c8e25141a283c221861f01b231a413185f9075e232c6708b7f082e35f450886191b6a379c3f08d691556026411689f5074638d46e3811e825328cc62a81331462231c51b8a3b011a21d4439886f05ae12bc3b48be1049615444e087d3022602e471284430c3e036463482630bf20ebc4658ce116fe105c50886191b6a379c1f581291b6a2f2c1d783eb008e13546be8cb714760f8c17688c917ee2fd46b4860504f2312c0b44129808e06ec1168bd713ea0fc41f789551b8e372a08fc3af110204a205cc87310de1da454d8a0d141e2e6c2aa84430fa627042a889f30c4e05842248719039a23fc451894f035a2cca046ca371416023204ccbcb0bf20ebc4658b7f196e) (ReplayFast.packedGroup 6 0x21d43ea839d08fe11c2031ca37011a28c401e84af0ed2018c0518a330c3e0a3451d855101720cac1ce810d14f22fcc27388ce817333842fc8a37011a28c401e84af0ed21bc45cd80630146314c3098a95147603540ae8d6911962dfc3bb892d1466148c63483eb00ba094c30f828906fe0a343108cb7142218642a88db51bce19746e384cb0842196c0908457020227cc5f083031c4a09240d889f5014b05e40df40a385120dfc508889111d203245ea4063946e00f4257892d051228c4046828d147628d426f85231466018c43a85d50fa9018e51b803d125a28d42918a330de21da426f8b9b04a612bc144808d14620dfc1468a3b0baa1f0c32e806300b2132c2904063946e00f43788769146a2f84496852318aa28cc26f8b9b04a612bc30f8289011a28c41bf828d0c4228ec2a88ce10f8619746e380590996018c09086170fd235a4094403d946e282c01e406988622244051403d9476110c0468a3106fe0a342a88ce1014a000403d8d691b8e00f451a8c69049605245198c5300d203dc5f084cb06660f740bf8029071e02e2034c08d14620294000803d146a05246298a3318d228ec6e3807b1ad2110c2a88ce100d203bc14a80f1118217bc05d802917c101a651b8a3b011a28c405280011b8e338403d8d69007a31a451a8149146619d462980d708861da403480b900ad00a651d86191b6a17e407584cd075e232c5bf87770842379c71289f507d6188465b8a37142209240df82bb036e22040b883f11c6a00a205dc379147502e67128a3b0c3236d42fc80eb099a0ebc4658b7f0eee10841f58a371422379c6108047057622041f88407041a149c19b829d071a09cc28f848080d328cc49589f3087a269c317840a807b28dc51d808d051a28c405280011256110c1bf85510ed219fc05c806901ee132c0bf803d049601740a4833301f603fc51980a1017627b44f880db146e19fc51d807b0ed20a84183866b083610bc02482cf04de248206dc7f71992283c357888d0ada127c47f883b09de073c59040bb946628ec2a8817f146e19fc3b4850905c60d6c3e388bf117626ac4d08c43141e21542b683cd0d021d0c22b403d947615440468a3106fe0a3451b80f7099605fc5f08b0f1c4a270c5e585f901d6338403d8d69099a28446e3892b0c4232dc30c8db51bce319c23288cb16fe1ddc21089f50176123406d80ef10d217bc13781e516e2144c0898295011a28c41bf8a3b051a132c5f08d690c42338451b876919be116402c803d01fe2c8c65881b70d22315409440db9c4a379c51b8a3b142202346e386191b6a17e40758ce1099a11944658b7f0eee10844fa8c6717c2188465b86cb01b61b2c51d89f1011a28c41bf828d146e03dc2658be10cfe270c6e386210aa23384216810f146e28441d1410f8e2e1c3c09e812918aa1f1c08f82830c7e2f740578667079625c413781b281b7314c0b040bb946e03dc33f89c3147615443b482e3117e22ec5078a0d0eb2146c184845680d302e405280db01761c1c51d89f1011a28c40008149146e371c3b48b9b0f161dec354806905ee2e7c59340bb9476110c05280b901b602ec4608a31011a0dfc146810e82ff28ec45e85fe82c30fac0eb41299c4a379c51d86191b6a17e407584cd08ca232c5bf8777084227d46338cb7146e2844094411f946e19fc4e187690eb2146a05dc11f0e0e28ec08f89f1011a28c40008149146e371c2a8876917361e2c3bd86a9017601a65f08a3b13da38946f386191b6a2f2c2fc80eb19c201ec6b484cd0aba232c5bf8777084227d4519865518a6092c51b867f13861f444958a1100d228ec4f889ed011a0174125892b00020dfc1468a37092e13140ea865d09960c0c32d87f709f101a671a89570e7e280c14e80690719047e67085f9011a28c400081490aba232c5bf8a3714762844146807b1ad21f4449585510ed2047c0b083a3000e1c0c51987c70cfe28ec34a85810cc20124141842f134226ac18d863f188628aa0b0cbe11c4a17e40758ce1099a371c51d86191b6a379c3bb8a29146e1da451d8551141e28345cd877b01761aa43658a310496371c71289c3142218646da8ce11bce2f2c0b08a3714220e8a0b0ce3512ae1cfc50189fb053a0eb41c68c530aba01a20a4c4310479029651d808d1462188465b8a37142218646da8ce11bce1da42fc8a9b12a209fc0528be1050e14f451a8c6905920ebc5198c531b8e232c54a86750fc20fac5bf8d6904921ddc15d842111020fc42038149037e2cd436d861500520e8c71a41499466154448e89f309e210f40c8840481d732dc29d830a80d309cc2408ad507e2220415d8047072201a419440db9476029405c844301d6036c3838a3b118202341468a31000224ac1bf855105c61c7c32e826f03ca144c21940db81d602e451d80a5011a28c46e384430c421c1c5f0811f0d9638946f38a3b00f635a467085f908ca2a544658b7f0eee18646da842113ea319c51b867f138632dc50885510ed21d5406d8c55025313fc0df411f947622f411340db8c96036c31c40eb817238946f38a3b014a01ec6b48ce1179617e42328a9511962dfc3bb86191b6a28dc508808d051a28c46e3842113ea319c1bf8621196e03ac5f08a0f141a03bc07888c10bde043c0898a3b13da319c5e580f101de17bc2fd829500f628dc33f828d0c42)) (q (ReplayFast.packedGroup 6 0x14ac50d80c9031a110c2474009946e0024014803d019e034455b802500c628dc01e8009095e0a140148a31142201641bf805d17a9018e51981650ff5017600980c911d1016651b8009005200f43438a0d019e034455b80250f0e1de451d84e3095e0a1451883db142227043e987fb01c22b040b2883f0e6a23fc02c8a01146e32044f9831709fa292202cc059125e2f3c1184059946e0f6c3758a110aa21da461c82670dda13bc4da8719042e14a409f8b2a807b00f451d8a3700120f6c02e855500b228cc47d844313fe1f4407b8a3106fe0a34265855102fe23ec51b867514760f6c50085510ed2283c5068a0b00d212d4141824d16520f4c27383cd00c614d201eca37147600241ed805d146627fc3e888fb088619d402c80f7007a15545188a010aa21da44e0859f1872015c664842f04de282c25a806905be01b42658473053210cc22c406d93820a0c1268b29158101a65008a11058a063202eca3700b203dc034800914620dfc014805d0512282c474405d946e016407b8a3b00d20024518837f0052017444883db04fe00041874069946e2bbc51d808d146e00240148a311122016407b803d07b6155450884af00da0a4c0348289178e292c22c837c80db22445a38b1700d901a61b687d3088609fc664826f110e2f24034408d946e0024014803d00b228c450587d31382224407b8a3b07b615545008a11011a1f4c4e0842d14021bac51d85510ed20a2430f864714a22f1c52588e911c6050448583f3024a1f8c1f38a84811b110c13f859f00da3324553826f00d2242c1a381dd0a0501a6216806906a901b63e989c10aaa2804221827f0b3e3324137806d1216085c281406d885a3104034c8e9073e04d466f814d08be1e8a02cca37001200a401e8a3b07b615545188add0ef21e1c0128059051a0dfc0348a37001200a4518803d00b212bc2ea814880d328cc47d89ff141a110c00080690996197447d8a370cea0f6c61c8cc9085e09bc21940698fa223ec51b867514760f6c2a8865b00c727042cf85df0222098412e884a80b3002451b8add0f0e1de401e8a3b07b6155450086eb0aa21da402c88ef11ee01a451b8009005228c4448805906da2b740128a11095e018c53c8293090e07f41c24069946619d447d89ff0b3e30e466485df085e2154137888f110e1ccc38c82b9028225e41e54063865a0cac22c89f91782053459b4059938228dc004802915ba00943c3877914760f6c2aa85510cb6018c51d8551146e1da4090865b0fa62704004802915ba00943c38779007a0f6c2aa8a31140228442578a0d042e0162031ca330cea23ec50684430b3e2b042ef84fa80b328ec5e38c09031a110c560845713da09c201eca3b07b60f442a0859e80531da451a89c30cfe1e0c3248abb108e1a5c2c3802914760f6c2c385550aa20f440848443013100a651d83db0aaa2804375833511c60e541f9819d0e6209546648205028211fc3f14009946e282c2fc80eb19c228dc51d803d09c635a42668587011a0a343108cb7142218646da8de70ed228c41bf8be11b8e0024125805d00b20db453c8bcf1466314c16084e10c2638940c488cb160a2dfc3bb842113ea00a451b8a330b0e244a014cc6900520fac5fa82490c0a029202cca31011a002451b8a3b142200f414285510bd628cc034801517a9002651b8a3b142202345188dc717c20dfc2fc80eb19c200f42718d69099a0a141468621196e18646da8de7146a319c23288cb16fe1ddc02c842100120db42658a79065e0cac22c8063050a1e4406489f9146a28dc51d84e30b0e28443b4891d058201b406c8c5e80db10b451d89f314420a342a88455050629f418d829504de0fec1688605083604c411d821b097a05f40bd82471541018e71289f500c617e40758a371476138c6b484cd08ca232c5bf87770c3236d42108de71c4a27d45f08587051a284429f85e7014622041f88337053a0e34139848115aa0e8c71a40639466314c32a8160801328d451b8a3b142202345188dc717c20dfc01e84e31ad2161c3438285051a18842a88ce10ed217ac32d898d017228cc62a804901f221d458083f7085a2c8c0318a79019204a41af89f918f631f40e181b708e22fcc0e389e1013a01b4552824f092a03f4137800905c20c3205cca3b0aa228dc01e8687146a161c4c680f900c617ac519842d18aa01645f08a3109c635a4142808d0c42338405c832d08b2371c4fc81350252224c14f40b99476154451b803d0d0e28d42c3898d01f2018c27185eb146610b4046828d00922c8c62a8be114620dfc6b482850c42338423980c913f22fcc1288b491b8e04a2051c5f908ca232c5bf8a35057613fc4898c5480c728ec4f98a9316d625145764059946e038401eca3714160234518837f14760a3451b806301ee132c5f0803d0d0a187c496828901aa188465b8a110c3236d46708de70bf22c3c55f84591b8e016407f80a3049623a41998a3318a6057429186131ad231a44658a9507d62dfc12487770576108444083f1080e02e401483e1037d028e37886850c3e24b451d85510ed228d44e184df0c8a04e42918141146610b40518455053e14dc1ca826f0446257c1e5828308060a54658841b052102e65198a3b0aa227cc2788a430246115a051cb2907a61a62031ca37007a0a24518808d051a28ec50884af00c6) (ReplayFast.packedGroup 6 0x36d415d88c91b6a28ec4408319071615d205cc46518ce28d42fd81ab1202297a05ac91d01e9029e4b882b2814b1b646338a351466314c32a8be914bd028e30c8bd68133314c4b38a3303762f94543802303260fe4401409389ce11e2046c7090eee008c0c98c57048900e651e8929154600e201bc037173902266be825f08cd01ce51d855101ee25445a083dc80d72f846348c5307d628cc1248a3480d30a8c004406389aa2d640f48acc807b36d426a8dcb0079016626e8884802f09cc4aa82ff07d1002e00583af0df100260048a13146d002600b89050011005e02c8a36801301ac0048063000624744e0829b146228dc5b88069002e041c49d814480d700240018a37002e28ec1fe80890012000c031829b051a00cc4e08a3105260a645ba8a37141624745b889a7146601a40a7806b122a19740f08bae80d3284451b406380c62cbc51b406380c6284c51b406380c628dc5188a0b17c5018e51d8a37002e0f6c03186750012000c3cf891d134e30e2031ca37141601cc5188a33112228dc508806306fe01745ea4063946e28c40318a0b17c5018e0048003146e005c48e8a3b00c6269c33a879f07b630e2031c0090006005c51b8a3b142236d44a58d69138235f46f38069054215dc5e585f919460ba45198c550c2633844538b7f08262aac6e3861917c2282c2108063001200cc51b8a0b146228cc4488a1100d60f5a031ce35099229ac2f784930a8a10e40314069946e284c034406d9762331a034ca3100d228f40368be3141628da036c009000601b44d38017123a28ec51b86750f3e0f6c61c406d946201a451e806d146e282c5f1406d946601a451e8a3100da0dfc0398891095e01745ea40898012005c1ed8003123a05145e3893b187101ce00b8a350c92270c51d8a010012000c48e892511c628dc1ed8a6f060a081449c8b7080db28ec30c8db5179617e40048ca305d2315430988a7146601a451e8de71462005c00185771afa00cc14588910c2a246451b8ce112962dfc2098d6915562f9422784af1b8e22045f083f1072202d41fa88c916b2372c4aa833b053a0e341398481171a38d403583d680d3284451b40639b6a13546e5831f007a00a61f88b8d06c9005e00b8a13146d005e00b8a3d142228da00bc0090006005c4d38029123a12bc5188be3053627045b88a36802f28dc00b8a11147901665088a3c802f005c5198a31112200a443b8a37039a0c845088a0b106900a60148009000628dc4a540298052284c51b40298012000c51d802903b628da01ecdb5064500a651b8a0b001200f45188d69146e00a41bf828d14760734001891d13821f4c02c8a330cea1dac4d3855f10660e8c315806314062b443e4893d128224fc42e89db08aa130c2a688750285018e00480031466269c3b58675051a005c125891d13be051c25e821f08360edc16782d300920dd432f85670c4a30e202cc017112201745ea4029947618646be87d300c627040048017049607346da8a3b00062474464802916b23654011801b0b060f24050809d1512051c5888ad1104601ca014cdb5001217e465182e90e92016415d81eb0dfe1ddc5558a3b119211346f380030aee2f5c6e383f10051018e004853b196e328c03189c10012073400b8003123a184c1d78c5318aa31a444880a700d2314c0a98497073101a65ea8bcf050e316c23640639006338454340259bce0fc41fa802480b333845bf40299b960fd4014403d942228da00bca370012000c00b8a35138624744d24017946e005c5088a3c802f28dc5098009002e28dc0198a0b080228c2014c955004b0cec14e838d04e612045c683a31c69005e51b8a13146e282c6f38a3b0c3200246da853b179617e465182e90e9232dc23288030e3a07ac1ec8d690eee28d451b867f006618844e18003123a15dc50883a31c6a317c6e3842119c22a1c198888107e2101c39f829d071a09cc24084b116b232b45668be101260c942af8bf717ea084c4138605096500260048a13146d002651b8009142228f2004ca3700120c840148a31002e161c2c280f7142215544e08025001200a45188a37002e03dc2c385850aaa0c845058be308e610b44858bd9007a28dc00b85870b0a15540048029146203dc08c89c106420d8c0338a0b08e6242c3e98b2517c62f64508828b00b228041d5896902e9016651a8107000d00f6136834305de001c51a4025946619d447d859f1872157c505842f17c611cc136890b06862f6451a80070ea20f7c0d24017805228c40048321146e2b743c18a35004a2d545058be3002e1004243890b03fa11ca014ca37141600240148401146100a60148009064228dc4e087d314622f8c14d8299178a284406e816b107e032437d4029946e282c0048a37146a00a45198a31007a11f432a8c530cfe270c2328c67064233846f38be308020a6c14c8bc5142211dc0b584b918b6286c3e9822f17c20a1c064852b1b8e063413f847305be21bc4858db7164a158c0c1403d938624745058c93014d00a651b8009005228c45058400805328c4004803d17c600a414c80890fa628d40048a37146200f45f1829b178a2cec33f8321123a2a4c25c8c5b127626ba01eca0b146d00a651a8b3b146200241908be3053200a42838487121611cc064816a80532f8c5e2829905362cec3e989c3064212e423e816b18b6)))) (q (q (q (ReplayFast.packedGroup 6 0x1f410740e7947623042a58a330eea197c172891100921b0c35f827f063625d4277826f0c0621aa01fc2c10a7100160048999131e265c4c9898914661dd462380dd000a00244cc898914661dd406e8acf0cbe2f4c02484a0800b28ec2a8810f146228dc1bf8a0d141e110451a830716ae039c05b828301d604343e2895114ea28ec5198009146e110451a8775157603741cb87cb000a2d5c183845506fe154414787c5022a050414f836d099623bc53c80cb065611643c8811106361c7c024826f04aa16f401f8c1b15a2134403889fb057208941074115947628cc0048441146a1dd455d8b57060e11542a880dd051e197c172891100921afc3618a0715360c6c27782530d420e945f988ef014204cc34584590b46088a086c009051e0cbc22184e10219044624684450fc6280c24b8114821f284c51b4107883a0022075ca3b13e60374004828f0506115451087bd065e2a92073c41d001101be190806e81bb069c51e40db942628da06bc9fb0ed903460188af117c902b663380db1469023e242888501d500a651b82b5146e00a45098ad9146100a65188a370052284451e4029946e007c51a89c70cfe043c197832114761f4c2a880290f061ce43248a6f15ba0f6c50083130b3615541d5819d02ea11540834029946e007c0878a13064228ec5f086d90aa218645088db51b8e0cb41978ab301820dac6f3876901ba03440228a350cfe023c6b48c6719c202b40878a3714260c8451d8dc7065e2acc060836b1bce037400f8a350cfe319c26f891d13e624944a88be10052043c51b8a131b8e0c846da8a3b0c3235a40478ce1003e319c4928be10db211745bf8777084235f45558a35065e04642bb8a111566379c06e80d1022231545f481af1102035c51b801f18ce043c1908a3b124a2f8451a832f0232044462a8be9092e1b6433f876909be25441c3825313e615446da80c106d603440228d7d1ad2338411c81cd01ce052c5448b591192011c63e8893116a185c351845702ee169c3e040d79b96255401240299c6a317c0148be918aa269c3178301187205dc1ea40299b6a28ec30c8d69146e023c670801f18ce24945f086d908ba2dfc3bb84211afa2aac51a81190cfe1da426f8951070e1dec50689f30aee24745078a1101ba034402281af110200a44aa8dcb0472039c06b8d931b2a06a442f8a8314ce218427e812b04f5035e5ac88c9008e31f430b81f102ee250c61c40ad9c4a10b40568a3714220e8a056ce35015a03442168e251476154430c8a37003e28d45078a111b6a037402289c71afa023c6b48c6719c21dec5f086d908ba2dfc3bb8aab084227d406b8be918aa02dc50687550eb2244c11c80e702461da46c98d9510be299c541886109de1d2c0bb85db0b3e15543478b7082472f9444083f115aa1d3c14e811304e612044b98b2705ee2dbc62188ff11de0a9c64188cc815b11745bf8777084227d406b8be918aa30d45ee8455027a02b42cd83870e0e0c6c48a842b086502b6087832114761154216832d065e1a2c14f826f13f20a6405640d79afa338451b801f18ce11745bf8aab1c4a28d40d7888107e22b543a7829d022609cc11c80e7090229945b780e316ee011c06b411f869a32dc6b4845d0826047a08cca3b124a27cc51b801f146a271c33f86f10de61d543ae8a9b0b3e038428382c70b8e169c5964111864228ec4f98a370aa2125c33f819f039a083c0aa8151124e11644a88285074a028408840dd946e03745088a3c81f31214075c4a30231037608780d10846013c06e80d1008a061200bc4851b96005c08940dd946e2e5c518810f01ba28ec43a8a37003e28d40688423008a271c1b58ab3077a0a5c060826f059a03d45aa80b7141e1f4c66483a3141a264c4cb8503107e205c4fd850712a21f6c54d877b13cd037606880450941034651b80d1142228f2068c1231ad228dc0478ce1003e319c6298967146a28cc32a8c7f0df22f845f4843f16fe1ddc087832f024a379c55983211b8e36d430c8421025203ac71289f501a2043c0928a3101822acc07a8965024628dc00f8129065e1f4c51a8a0f14661d9c33f8533084e17644458437117e22ec3be877b01b9034630c8dc7146a28cc05b87d301f212dc0ac8a6f140205d422a80d1116103e651a8a330caa319c629896718fe2fa437c843f16fe35f405288c9057622041f883ef12aa372c5ac81a9074603e2098cdb512ce31fc37c8be9087e2dfc6b482bb11020fc46be82ed007a0d141a483a31c6a221413b811304e6128c2448e431c8a0cf44be840304860fb2075c10f06420cbc0754129942228da092ca13146d03ae51b801f146a19fc5218a330ece03aa091ca370246284451e412394760c84087c10f024628f41b58a310182311c1a88bc500fe0a64009883481bb215418380dc8247284451b411f8842200c4fa818f0e7e220414e83f10916044a08cc2730227311c1c641118c5e28dc3b389f304fe2a6c503854908920734108410f942628da084c4a90c422d62083c2550d15040651a89c3050a0b0c47940fd8bb214c422140d99c4a1c0421080d881f338d406b40dd938e115445e850101ba210207ac90b12062592075c5a70725037607183e481b728cc6298c50814b32dc0528cc680c72d640c9806281b327d406bce25006213b2068c56100ad033e41d87b08177) (ReplayFast.packedGroup 6 0x14745188a11002e0e5c51989c9021a0a5c4f9891d1616115403e832f08fe090200bc009000a1da40878001132e28c451a8a3b0aa204342568297122602dc2218397007e005c3e980931001005e00b88c102ee01f413f8bf300e6332200bcdc7021e28ec30c810d1bce000451a805d000a28c433f8913016e110c01f80711c4a38d4633800b0bf211944658ce116fe105c6da8cb70aa21da453a8d69002e08b444083f107ea2b541a48a11141e02bc07c888512aa372c004841d072e19545f089c9095a0a5c03580470c7e2f7435e88050c52134c0468009095a00146be89f117e6299c027832b16b224243c888c9088a125406e408d80fa22ec42a81e3009202340278c1b04de23b42c688f7059a310c3ed80a6811b2844004847f0481011e0358dc7021e28ec30c810d1bce000451a805d000a28c433f8913016e110c01f80711c4a38d45e58c67001617e423288cb19c22dfc20b8db5196e15443b48a751ad2005c116888107e20fd456a83491422283c05780f9110a25546e58009072e19545f089c9095a0a5c3e98d7d15c611541418b5900fa015c46489f117e6072c02380dd009e0cac4c985fb049e24243c881c5178501ae0008a35016e00144898009021e265c33f89c914761f4c2f1883f108a01ac141407180120e5c4e48a3b0aa2043414b89f3134e247403e8301192100fe6e3805d021e28ec30c8bcb0002319c00585f908ca232c0028ce116fe105c6da8cb70aa21da453a8d69002e08b451a865517c2284471a810d1bce35f462980a511920f8c05183f107ea00fc7128ad5069204c46e58bf717ea275c4aa860514ca023a01fc10f1476000451a8913016e110c0048997124a00fc075807080bb000451a87690cfe2aea00bcd7d16fe2aac5e58be5031e326405c8be08003000450883a28003043c51d8009021a0a5c256805d1466005c05b8005122628c42218a0f13820e5c00385510ed21f4c4cb883f108a242c47f809300d602340bb800104fd023651986690f8e0a0c31f83070c52134c5f6877b10a901ae22189c10012096402b81cb132622a202ec10d146222440048297021e28ec1cb84ad02de306c00289c1000e1f4c3c68997170a017200bc10f147615443b48a3314ea35a46298bcb18d20ebc0058009021a027c50880051c4a001c71a86191b6a379c6be8a3119c2265c2668be102ca037c00b8a010dde2b742aa87290669005e0358cb708ba02344648b7f01de0a5407881bb0bde08b44fa8dc7026202ec5bb8b3507e22dbc48c8ad50e7e2d6400b408d800a35f463483af08ba314c1f5810f147615443b48a3314ea35a400586ff011a32dc5188a11138238d430c8db5021a379c3e9800919c22dfc5f0806b155623240dd844d13ea265c41f8907015e044439f86db07c6028c1f88ad501f222144aa8dc71b95044651d8a111c6a18646da810d1bce2b8c5ac80a307e22b541a480f9110a25546e38dca80030004664880719a1027e004809f02de043c51d80051382001c08684ad0fa628c44488997107e242c02e8599022e1e34016409f821e28ec492891d138227cc2a88009021a12b43b4829714660b043178675134e2a6c38c844911ae10f4315804907aa1cdc518853d02be092c13f8553039a0f241448a79013e0eea087c009021a313c518410d942628da083c95f15a2294a075ca9b0381037600483971796011c2fd89d706de11fc09e823b04b608d408e40af8a4e139c090818911ee23bc5d2407d947600242568a2f0d1229e4039c26f009e306a01ac009095a0e9c1d4803480e324744f987691466285c3a68404800b28dc509800900e2152c14a80e301de00142118c4701ba0a3c0398a3b14620e5c03e832f0656013c01a8c1b03aa04b409a826b053e0d04140407d81ba00241cb8a11188e11fc2384073942603740048c4f146101c651b80dd00e201cc0048999131e28ec2a8828f0ed202bc518837f00fa03dc3ac84cb0a3501f606e800500e201cc03e80af14620dfc3b480091332263c51d8551188e0a3c0908b8906da132c53c80c901960cac3c8865302aa1a64073c127180502be06e800503b2002203eca13146d01ce0048993000a311c06e828f072e1f9451a8a37142201f405780e706560cb41d0807281cf002423f8240815f01c451d8455050601f4004828f188e001406e83970fca28dc5098a35132602bc197832b009e306c137871f146200d40ea8135022102be00480dd146e284423f824080fb00241478c4700e228ec00280dd072e1f9451b8a110ed228d44c789971326154432b89f309be1f344a8807d058a317a03ec79d14760024211828f050612cc3e58a2105fa2b4419787d7061901ce00489c3015e096a01ac009051e1f543e1804f006901c651b8009142204ba002cc4701ba00241478a330eea26244c989971332001414a854b00e2002406e8073142628da039cc4f146101c651d810f118228c451b837f141a283c2208a35016e041c086807101ee16142c3895100e60d4c662815d12ea12341cb826f13020ac40a08221059d01c607880e3146228dc0778a3b146600242208a3502ea03743ba854b016e0434147837f020e230414a8a7502ee00fc1cb80e702820a7c1b684cb14f2032c19587c30f2201c44778a330eea27b444784d112ea225c2de40718e3e09bc16a82d318360f2c22d841b00e2)) (q (ReplayFast.packedGroup 6 0x1f6401c8a31017e2764225877d0502094c02585b8800f28f4256800680af28f42568a3714761f9c19083a70752284c0824007800e28f2022ca3d00ae12b40408045146626b41908a3b065e27043e98a33095a28dc3f788170cea2054428884f084e22dc0ad88bf09d2283c3b14057947a12b402b800d052e0dac1a880c71069011651e8085146a108c0b789c1047201142568057001a02043e984c100be1e6c2cc8117167a11640b187a4810b28f4045847f0109022e1cb8a3c810b28f4256846b08d202044e38a3d065e125c3f78a030fa6264c28140818b3a03d203eca130cfe252c5188059006a311c1b5837300fa21d44368c4717f501f60608073138e01e423f80710746283c3e981cd0fde231443283531216205c626881310a2213c42680b318962834496855508d615cc50180fd0c7e256426c88bf032a1f8c09e81bc80f31fbc4058a13102e311c51340738fde203c40b890b188e0dc2038ca11146d01be22c808104f901ae1bd8b4c80d3371c30c8ae880bb242c48184f480b30cb4042400d807e003400980c51949015e5098a3680a70724612404982e6031c4794047843a022c518824b013a1294461852f0b6d00fe256800480730dac13e8915007602a201bc3b5059500d648a82af055a10ca016c02d02761f8a019c8a70825005e00b8000805b01e464f40038002000a00fc25b01562be200bc01f146d001652782c5146e28440024007872e2cf2002c001000624740028a35146e00040198003000e28c4016850101ca038c00b8a3b062227243e98009006a00dc14483a902060cfc4928a0f02aa25444ae86990eca039a01aca37000a28d400080330006001c518802d01ca038c00b8a3b062227243e98009052e2c3c4928a13141e038401a8a7905e20dd45018ad10a561d94275827e805b005c51d8001000607340048297123a284c62f803508aa00e4197832b065a00dc6198103005a055413783350e3e123462e4039802e28ec50980350002000c48e8c5f039a026c492837f0012108c3e98297161e29e41a782f107720dd406580c914061714596890f0a560554439844300a6040c3f6859f04de18dc13282d9059d00de004804f1611005e0e680090fce0e9c1d4806f1461001e5e585f90002328c1748ce1000a119416d88a716fe000c51a8a6b0a7632dc4018a870e0227243e980330c42319c71a8a370aee28cc62983690e9a19543348acd08de001c51d8db50c3203441168a31123a284c5078c5f1bce28346e3888107e20fd439f8017065e00dc07885ef01622f8447a82dd1ad22d641b08dcb09621b344aa876f01f100de22a8001000628d40e689c90066253448784b313f620bc41585d709a21144074401786fe1dac00482970002000c5878a79069e0dd406580c9182a166456882f0800f073400487e7074e0ea40378a30800b10d40038a37000a0f6c50080010006247400482970fa627044928b2b178e05145078b1b02aa254414280e118ea15340238a3302de040c22c839700d22e42002ca31002e0014004889117de00fa002c0070002000c4928a3714661dac33a89a7007200040018017000e28dc5188005001228cc33a891d1382269c31587d3065a0cac1978297006e03c40588427054a1dcc32e850c808f0004001876b09c228342be85b2807f1fcc22c4039887a2d9442e4037849600040e68003001200e43ce8283006e2b4451083a9170500e600081cd00061e7414187b5020d005e004800b88fe0902003ca37142228ec1908899001100160048a13189d000651b8c47000228441624001802e28ec01c80171476000400287d3001228dc50885850b0e001c51a89c9072e155401f8007146e00042c2840d0012043414b8ce1146a0e5c33f8a1101ee371c00b8a3b0aa21f4c4858c41157e132c005804f183609bc664868b12a22284295403f884e11fc0e68533031a11b464a83bf0bb1002e00b8a3b0002001451a81571c4a04346f386191b6a2f2c633800b08ca11745bf8417084227d465b8be10b0e16145198c5302ba029432a80b70262015c5fb85ef0b2a21e2003c001146e16145088009000a1f4c00389c1008e242c41f898b0fee167c23f803f0481011e0048397021a28c400b8a3b000203dc14b8c4106a62a3c195832d183609bc15e8cc9187e2e7201fc289000216143b48a3100120cac1968bcf173a28cc02483b2802f28dc15a800101ee043400484ad08e9000651b8001034e28f2000c009095a000450882c48003043c0008ce11796319c0058465146a28ec2a886191b6a002408684ad0ed20a5c6f380050bf2017465b88cb16fe28c45088997082e2f8400b8a3318aa13fc0dd822d072e147401f8e2513ea011c07780f10bde0164197804f1b8e306c137826b0fba2d2447a813080b30024508847f0481011e51d86191796319c00585f908ca232c0028ce116fe105c6da8a3317c2315427f81bb045a04346f389f5001228441cb8cb71c6a28d425682970a4e1cfc03580f31126011c0278dc71836220413583f117022b54176805901f101ae51d861918ce002c2fc8465119600146708b7f082e36d45198be118aa13fc0dd822d021a379c4fa85270e7e00241cb8a35095a35f40b48d691192025c05183f115aa03e444289551b8e372a023c009142211fc120403f800a1da40878a3b0aa2000451a8009132e) (ReplayFast.packedGroup 6 0x6c079400b802a19fc6b48029002200140078577188e00240148a33010e18646e38d6915b235f46708c6719460d343a48b7f155612fc3bb81cd1bce2f8c6da842108fe002c5f28881004a01a45ac88c901ca1b645f04011802a002456c8d7d19c200140078c6719460d343a48b7f155612fc3bb853b00b2379c2bb8cb71386021c14d89150abe311c5198c550906371c6da861908422f8436c8be9100603940c088c91102018c0348024801f005423f8a37000a002400a801718da311c0e68a13004200b41b5800f05f60a3400f84250082031c01d805b122e066c0cc82f50836019461582371541003e00a8a1319c2005c0028ca30012311c01080130086314c4b382e90e922dfc6b48087039a18646e38de718da32dc29d82f91afa105c555801900920024010803b14260dac14c87a11386311c00a8005002e07343e980c7017e29a41938db5010e004c008800f160e029c1a98c6d003235f46708ca30086314c4b382e90e922dfc6b484bf005a18646e38de7015238d45188be1008e0e0c07682810456039401c8c59078602c2024c097011e11646da8053084208745448b6f17ca2204012806916b2232407280ed17c10106146836b002600b40e689f9012e011422c849500a608a452a87a10122034c06681e68033311c00a8005039a1f4c004836b002600b44e180190092066402680c7053202fc1a980410b860c54424884113221aac2e2806b146101366238015039a1f4c043800913f2011457a8a03003901260e6804913f2025c622845880930a6466c4043802e073411c8431011a06d4216803900fe031c0b6804d1855007600e8a31049603042258050805700242798085146624bc1174021802a002403e8c47142600245628a30803f0dac17d801708fe31b40e68b8b003e321c2c18237047e31640298021092a124455080d109b6245c134806e804311fc0e6804b004227e41da89cc803f2e2c17d80f2802b31bc51b4005800a2cbc51b4005802a001448d8008800b311c51b80f500be1e0c33f884714de00240438a3101821f4c50086491386007c03d80050002033c1bf8a7103fe32ec2aa8a970126238c30f80a70985007e0148005839a021c00a8a33146e1e0c33f800908fe04f40458201000a03a4512401580561fdc004836b0ff60a6c00f8a370c92270c0438a010fa628c406086b114e2155410280151636238c0a08054805728dc23b89c3146e19fc015899b125a24bc62387830c92021c004855514021f4c2218561146229c460e88b10182242c45e8bed00be32ec022402b930619240458b2a803f284c51b400b8046006c0304001988e005c0148a35003e002c51b807d0001009e71a80b6803f31bc51b400b946200ac0058027002e28d400f80290fde23140628017146a28dc065802909761c5c021401f8056005c51b8049146a0a8401487ef004e28ec506867f138e000406080b5141e20141cb804f1086205c02f890b01fe007c225404f8052214442780df098e13bc1c480d6809300a400b8a3500561fbc4628a37004e28344e387d3141e020402e8851109e037c0058a3b0a9e03c4014807b146e283400b8a350cfe0004060804f065a0cac06280e113da13bc20f877b0092017c34e84d10d9e077c0c586fd026a155c3b8810104f901261cb848d018a0cac0278001009211643c88afd01ce3174101820705be0c7202ec0290fde009c51d8017146a231422a89c70002210c40b892300be012402e8459018a2fbc14481d501c22eac073855710f501763e98a3b002e28d4014800100ba0aa42088197013e2fcc29580eb1755020600b8a350052271c0008081110500ae5cb8a36804f28dc6378a370052005c51a867f0fde036c190800106ce28c462380a514f2312c4d8842f017a028c01580270309039665b89d0810f03946378a3680cf00241b3832100ce270404340f7947e02ba07aca350cfe20e2079c1cd149903be44887f308b103661e2803e80d70e0c03540158cd207d2009c013002a0cb4082402d86ee0362001c02d000503ae08d802881d3142c50440e7888a2e52003c007007d016602c803e80930aac02440b5816a00a203fc07f007d03961b9803e81c3102401440df893600a2038c39f00e21e3a06ec10909a9032e46c8028807f00fc00440a7865e1dfa002c47f0c9228c40028ab30fa628944978045014e07e4104805308b20a14287855512de03ea002c0cb069600140608a3081b310a411f847a81a3034c11b823f043102de56a80af8e7e02bc24080b70225032e6378a368193074422c40c5865e1dfa05fc90b11c20d4a05dcc69146a005c66140b998d228d400b8ca3069900a60148000816f01c4139400780e2001a005c071001502ce038811e816301c406c40af80e20a72012c071004902ae03883ee815301c416240a780e2061a052c07105cd028e038816a813f01c41be409d80e22cf204dc0711721025e0388834812701c454e408f80e22cfa046c07117a9022e03883a2810b01c43f3405780e22a72025c07108d5011603884bc801b01c434d4007947a001c0228a31095a108c1b582970a3200a411c8c8b05e603041a98383094e227a003ca37142628f41cb8a3d000e0cac19784ad001a1f4c02b8081146e28cc33a804500520bcc14b836b08fe107421384bd181622dc4458495117a230c20c805308b2))) (q (q (ReplayFast.packedGroup 5 0xc05c80010e922dfc65b8c69146a004429d800d1b6a328c6be8007146e00fc0dd80e5000a270417580771ad219d42af8bdf15561d7c07780988007001c0014013800e021c30c8dc7001a36d40008ca3146e284c6f38ce10066229c2108b7f13ea06ec07b4011988e001c51b8005000228c401f80c1146e284c009836b13f22ae401682990076245c1a98383045631641d88036800f001c01f851915b228c2003c1cd000d003651b803f039a284c6238321014a015c009839f073a1184583400b81da2f82004c0051462002450980c1188e31bc043802906d611fc00580a7039a0874029807f017e000c3e980471469002e0388351122a074c0414005810e01ec0018a350012246c0058c6f19c22bbc6238003146a005c65180b918d2002429d81cd001a02842b08557196e1d245188be116fe030412580770e0a03940198215000a08bc566892f00ea03bc04e400d801a31bc509800915b228c2007ce2501522dbc013400d801631bc6708003017228d400b80c3001a27743a48b7f039a021c43986191b8e284c6f38aef188e328c05d8c69001235f420b894b045e389449780a90056011471a8db514062c4421088b314622f8448589f511820304125807714fe0394532803101ed0036043800b018603541d2400588de021c30c8dc71426379c5778c47000628d400b8d7d011210e44a588811c4a0fc401589f5015636d4002400b988e31bc5098a3100120b5c56c8003146a002448d822f0aaa0a142728c6f129626b4625847f0fde270450980090182283c043836b0fa6002c053832d08b2032401a8137001a01cc05f80790fc6280c410815b116e0f7c4be884f10a2025445f895b0ec6059c34f400b8782026a002c0dd00d1000e5188a370016284c00c8011010e18646e38de7002a338400480c11c4a003c6338005196e35a40148ad9178a01fc6518d7d073e04dc29d847f01160d345f08003009615c463c8e350db208740fb81f316fe03940198a891556022446489f5037222041f88ad5015e2dbc085802f0a4a242c02f8bd880330044623801500122b64670800f06d6030404386191b8e002c0458e351bce2d3c1a98be3070636d400c86d917c1006600a8009005a00140078c670052328c1a6874916fe35f46b484bf039a389407280b30162390c72283ff01c607bc3a94011802a002456c807c801719fc0078c67002a001465b8087001224742bb894b142635a40148de715b212fc65180c11afa14ec1a68ce10e922dfc3bb8dc70c32002c50580671b6a10845f086d9100603940c78881004a00f456680ad0472021c30c8dc71bce002419888c9110200940348b590046) (ReplayFast.packedGroup 3 0x8045188be1026e04f41b5891b018201dc03f8c530d622fa46248a6502f201b4009400b807e001c0438a31018228dc1b5891d0fa627045098675134e157c3cf829b18721ac45384005988e001c0438619001a36d46e380030176338405c80010e922dfc20b8421146a00440e68d7d146e284c6f38009007e003c00380870c3200346da8dc7000602ec67080b900021d245bf8417084228d400881cd194635f451b8a131bce002401f8015110215dc012806908fe0274605832d151200145ac8d690086232462980e50015003e7128af5008a11fc60589f514062a2400287d31ad22aac5f2888107e2003c00e401599c2)) (q (ReplayFast.packedGroup 1 0x338401f81cd0022000c51a8c69017200140068005000628d40088a37142600fc51880c1001628cc3f98891188e0362006ce25011611fc71a804b0fa6) (ReplayFast.packedGroup 0 0x28dc637803f000228dc5098ad9146100060008ca3146e001c5098009010e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000880008080000000000060000000000000200840200004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000880008080000000000060000000000000200840200004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000880008080000000000060000000000000200840200004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 77, 86, 91, 101, 157, 158, 207, 215, 231, 235, 251] 0x8000880008080000000000060000000000000200840200004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

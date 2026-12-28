import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17aeee2a4)) (leaf 0x1ea2d452835)) (.fork (leaf 0xee17c2c857) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x14224447889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ba3446684d)) (.fork (leaf 0xf61bc3582b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x107145) (leaf 0x1e634c59873)) (.fork (leaf 0x15629c51883) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023045e8b1)) (.fork (leaf 0xc21742d855) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x104a07) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x6704e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xb215c2a819) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13225c4a889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762bc568ab) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x10d1c7)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1d239464869)) (.fork (leaf 0x17e27c4781f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2444688b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc56831) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 57 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x188f0a2ac)) (leaf 0x1722d454839)) (.fork (leaf 0xee17c2b817) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x13a2644a893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1bc35867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ba1742a81d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x13224444809) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x15222414809)) (.fork (leaf 0x17e2bc5388f) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2b44e83d)) (.fork (leaf 0x108159) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1b62744d88b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e234467851)) (.fork (leaf 0xee1cc33857) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023f47c881)) (.fork (leaf 0x1da2b45588d) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b6334658c3)) (.fork (leaf 0xee19c31827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23bc738af)) (.fork (leaf 0x1c22844f899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f23646a899)) (.fork (leaf 0x19e2444788b) (leaf 0x131832))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x720dc1a833)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x181efc2a8)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xbe15c29817) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1c23746689d)) (.fork (leaf 0x340580a012223846010) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1da1b43584d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee39c638a7)) (.fork (leaf 0x13a2544681d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba354698c5)) (.fork (leaf 0x20220438841) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc5582f) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b21e42c857) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ce394718a3)) (.fork (leaf 0x13e2744d893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x110a1f)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b234464889)) (.fork (leaf 0xd619c31843) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3946686d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c457831) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2b7)) (leaf 0x17e2ec598ab)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2644b893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be33c6584f)) (.fork (leaf 0xde19c2782f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1d22a453889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xc217c2b81f) (leaf 0x120890))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x15623445883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214426849) (leaf 0xde13c1780f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf617c2d81b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e43a869) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x85)) (.fork (leaf 0x1da2c45688d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da374668cb)) (.fork (leaf 0xe21a433829) (leaf 0x124898))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4778ed)) (.fork (leaf 0x1822844e891) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762dc598a3) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e6f52a6)) (leaf 0x17e2dc59837)) (.fork (leaf 0xb215c23817) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1a224446889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba3346284d)) (.fork (leaf 0xe21b43582d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a631c61883)) (.fork (leaf 0xba16c2a81d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239c53867)) (.fork (leaf 0x17a2844e88d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e636c698c3)) (.fork (leaf 0x2022043f841) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b21842c857) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023846f8d1)) (.fork (leaf 0x1b22644a889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1762b45582b) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d232463889)) (.fork (leaf 0x1021842e859) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2b44688b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1422741081d)) (.fork (leaf 0x1822c457891) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x18c7112ae)) (leaf 0x10e1b9)) (.fork (leaf 0x1ae15c23817) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16a2744c895) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12789e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x10e1c5)) (.fork (leaf 0xc217c2d857) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19226444809) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x11b806))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1b627c4d893) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e234466851)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023e460881)) (.fork (leaf 0x1622b45288d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3943a86d0ce19832c4504a)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1de39c678af)) (.fork (leaf 0x14227c48821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15e27c4788b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba15426845)) (.fork (leaf 0x1762d459893) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 62 7 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 101 [102, 103, 109, 117, 69, 37] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x185703604)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ae15c29847) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a625c49883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc35867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x10f1a5) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca31461845)) (.fork (leaf 0xfa1742a84d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2744681d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1aa34c4a855)) (.fork (leaf 0x18622c41803) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c45782f) (leaf 0x15b6af55c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xf21642a849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e2744d81b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1a233c66851)) (.fork (leaf 0x108175) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b45582d) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x19e334658c3)) (.fork (leaf 0x1ce1a433863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1822844f89d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1c23646a899)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622b448831) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x2bf)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1be36c6789f)) (.fork (leaf 0x16e27c4b893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021c428831) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22c454889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c54869)) (.fork (leaf 0x1be2fc4f897) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be35c69857)) (.fork (leaf 0x19626c45883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1b616c2981b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d239c718c7)) (.fork (leaf 0x17a2744d895) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b635469853)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x5602c)) (.fork (leaf 0x1da2b45282d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x19a32c4684d)) (.fork (leaf 0xf61bc3686b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1c22844e821) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62dc59893) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(start h 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1538f6)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1ae17c2c857) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x14224446889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1da3446684d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19631461883)) (.fork (leaf 0xba16c2a84d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ba2844e895) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x7506a)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc21642b849) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1722644b889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61ec39833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1762b4558a3) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a232463889)) (.fork (leaf 0x1021842f85d) (leaf 0xce595242))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2744688b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1578fe)) (leaf 0x1722d44c839)) (.fork (leaf 0x1ae17c2b817) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa2744a893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac3382f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca35462845)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19224444809) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2fc5788f) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b61742d853) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1762744d81b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc2b837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023e478881)) (.fork (leaf 0x1da2b45582d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b633c658c3)) (.fork (leaf 0xce18c23827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844f891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b23544c859)) (.fork (leaf 0x19e27c4888f) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x184f022aa)) (leaf 0x1722dc5a839)) (.fork (leaf 0xee15c29847) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a625449883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2b452825) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca334628c3)) (.fork (leaf 0xc21742a81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1aa34c62895)) (.fork (leaf 0x12622c41803) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc5382f) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xc21642a849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e6394718c3)) (.fork (leaf 0x17627c4e89b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e2344678cd)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1622b4558a5) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d236464889)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4e899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744680d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee19c1b827)) (.fork (leaf 0x1622b454831) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2bb)) (leaf 0x1762cc5589b)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16e27c4c897) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c436851) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722a452889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe17c2d857) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ee3646b897)) (.fork (leaf 0x15623c45883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13a2540e815)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf616c2981b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422744d895) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e42c839) (leaf 0x12b826))) (.fork (.fork (leaf 0xde14427847) (leaf 0x87)) (.fork (leaf 0x17a2b45288d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3346588d)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c4748b1)) (.fork (leaf 0x14227448821) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e27c4780f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(start h 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1548f8)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1a228448889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b43582d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ba1742d84d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x17a2844e81d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235469895)) (.fork (leaf 0x2022043c841) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc558a7) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b21642b849) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22844c889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ea1d439835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc5588b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b232462889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x122894))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2744888d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7a0d416825)) (.fork (leaf 0x1e22c457891) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2b3)) (leaf 0x17a2ec598ab)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19e32c6388f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15229c52889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae324638c3)) (.fork (leaf 0xc217c2d81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c72869)) (.fork (leaf 0x17e2844f897) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b235c69857)) (.fork (leaf 0x11e23445883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf617c2d853) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x20238460881)) (.fork (leaf 0x17a2c45688d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a23346584d)) (.fork (leaf 0x1ce19c23827) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de39c5786f)) (.fork (leaf 0x1c22844e899) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be36c6985b)) (.fork (leaf 0x13e23c4580f) (leaf 0x106605408))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xde19c27847)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(start h 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1568fc)) (leaf 0x1822e45a899)) (.fork (leaf 0x1ae15c29817) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a62cc49883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21bc3582f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x107147) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x18624c41803) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12222408809)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0xf21642a819) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1d2394718c5)) (.fork (leaf 0x1b62744d893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c234467891)) (.fork (leaf 0xf21dc33837) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x19e3346588b)) (.fork (leaf 0x1ce1dc34867) (leaf 0x123896))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1121ed)) (.fork (leaf 0x14227c4e821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x13e2444788b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1622b41882d)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xb215c2a849) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x128820))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ce33c63847)) (.fork (leaf 0xbe15c2781f) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23a472869)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622bc56891) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023045f8b9)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3a4738c7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e635469893)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x5d03a)) (.fork (leaf 0x1da2f45682d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a23346284d)) (.fork (leaf 0xf61b43582b) (leaf 0x12581a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15629451883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x11018f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec59893) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x153876)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xbe1642b817) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1a224447889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3446688d)) (.fork (leaf 0xf61ac3182b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x109145) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c62ac51883) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xc21742d81d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17a2844e895) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b635c69893)) (.fork (leaf 0x1021f43d875) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b21642b855) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61dc39863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x112a23)) (.fork (leaf 0x15e2b45588b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19231c62889)) (.fork (leaf 0x10aa13) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d239454869)) (.fork (leaf 0x1be27c4781f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2444688b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xae15429843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822c4578a9) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 58 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x15787e)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x10e1dd)) (.fork (leaf 0x16a2744a893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de37c688cf)) (.fork (leaf 0xde1ac3384f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ca33462845)) (.fork (leaf 0xfa1742681d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15224444809) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe214427849) (leaf 0x19222424809)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf617c2e85b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc2b837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023f470881)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c4c821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f23646a859)) (.fork (leaf 0x15e27c4888f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1722d41c835)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1558fa)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ae17c2b853) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16625449883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1da1b42682d) (leaf 0x12681c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1aa334628c3)) (.fork (leaf 0xc21742a84d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee39c63867)) (.fork (leaf 0x17a2744a81d) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba35469855)) (.fork (leaf 0x20220430841) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1b21642b819) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ce39471863)) (.fork (leaf 0x13e2744d88b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ea1d42a835) (leaf 0x129822))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x10f1ab) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d234464889)) (.fork (leaf 0xd619c31823) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1da3945686d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744680d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2b9)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de33c6588f)) (.fork (leaf 0x108a0f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622a452889) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17e2844f81f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be3646b857)) (.fork (leaf 0x19623445883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e43a859) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7)) (.fork (leaf 0x1da2c45682d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21a433829) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023c4768d1)) (.fork (leaf 0x1c22844e891) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15e27c4780f) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762dc59893) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(start h 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x154878)) (leaf 0x17e2dc53837)) (.fork (leaf 0x1ae1642b847) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16228448889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1b43584d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a632c61883)) (.fork (leaf 0xba16c2681d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1422744681d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e636c69893)) (.fork (leaf 0x2022043e841) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xf21642b849) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722844c889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xea1cc2a835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762bc558a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a232462889)) (.fork (leaf 0x1021842c851) (leaf 0x122814))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15a2744888d) (leaf 0x130830))) (.fork (.fork (leaf 0xb615429843) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c457831) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 59 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x18ff1862e)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19e324638c3)) (.fork (leaf 0xc217c2d84f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4d897) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235c69897)) (.fork (leaf 0x1922a444809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xda1341680d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b61742d81b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea394628a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233448851)) (.fork (leaf 0x106a0b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023c470881)) (.fork (leaf 0x1622b45282d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x10d1cb)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1de39c6786f)) (.fork (leaf 0x1822844e899) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19e27c4788b) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbe15c27847)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 63 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x15687c)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1a626c49883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21bc3584f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1111a5) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1aa334648c5)) (.fork (leaf 0xba1542681d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1aa3144a855)) (.fork (leaf 0x14624c41803) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x18620c21803)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45689d)) (.fork (leaf 0x1b21642a849) (leaf 0x11a804))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e639c718a3)) (.fork (leaf 0x1762744d893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a233c64851)) (.fork (leaf 0xf21dc33857) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ce1bc34867) (leaf 0x123816))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x10e1ed)) (.fork (leaf 0x1c22844f89d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23646a859)) (.fork (leaf 0x10e18d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c456831) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x63e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc21642b855) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d22e454889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ae34c63857)) (.fork (leaf 0x1962ac45883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ba2744d895) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x5702e)) (.fork (leaf 0x1da2f45688d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da344668c5)) (.fork (leaf 0xf61b435863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x14e29451883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23746d89d)) (.fork (leaf 0x10d18f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1b235c2c857)) (.fork (leaf 0x1e62ec598a3) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(finish h)⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17def42a6)) (leaf 0x1722dc53837)) (.fork (leaf 0xee1642b847) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16224446889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1a23344684d)) (.fork (leaf 0xe21b43584d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a631461883)) (.fork (leaf 0xfa1742d855) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422744a81d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e635c69893)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x79072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21642b819) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023846f8d9)) (.fork (leaf 0x1422644a889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61cc31833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1762b45588b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b232463889)) (.fork (leaf 0x1021842f821) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2744688b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xae15429813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc54831) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 58 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x18bf102ae)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12781e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x10815d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15226444809) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc214427811) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf61742d81b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d2394628a5)) (.fork (leaf 0x17627c4d893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c234466851)) (.fork (leaf 0xee19c2b837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023e470881)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce19c31847) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1c22844f891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be3746d85b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x20230440841)) (.fork (leaf 0x1762d4598a3) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 62 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1857032aa)) (leaf 0x1722dc54839)) (.fork (leaf 0xae14c23817) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba3546685d)) (.fork (leaf 0x16625c49883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x10616d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ca354628c3)) (.fork (leaf 0xc21742681d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2744681d) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1aa34c62855)) (.fork (leaf 0x14622c41803) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12620c09803)) (.fork (leaf 0x1de2fc588af) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2ec5683d)) (.fork (leaf 0xc21642a819) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233c66891)) (.fork (leaf 0x103175) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023f4768bd)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10a163) (leaf 0xd259d338))) (.fork (.fork (leaf 0x10413f) (leaf 0x1da3345686d)) (.fork (leaf 0x14227c4e891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2b44680d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c456831) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x2bd)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c434851) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d22a452889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1d239c64869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ee3646b857)) (.fork (leaf 0x19623c45883) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1541a815)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1b61ec2d853) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b635469893)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x4f01e)) (.fork (leaf 0x17a2b45282d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3346584d)) (.fork (leaf 0x107169) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844e821) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(start h 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1816fb2a8)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1ae1642b817) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a22c448889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x19a324628c3)) (.fork (leaf 0xfa1742d81d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17a2744a88d) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235469855)) (.fork (leaf 0x20220438861) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xf21642b819) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22e44c889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21d42a835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x10ea1b)) (.fork (leaf 0x1762bc5582b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d232462889)) (.fork (leaf 0xe61ac33863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da394668ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc48831) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2b5)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1c237c6789f)) (.fork (leaf 0x1aa2744a815) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19e32c6384f)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622a453889) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ce324638c3)) (.fork (leaf 0xc217c2b84f) (leaf 0x120810))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17e2844f88f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x13623445883) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1b617c2d853) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e43b839) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x124818))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1422744c821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be36c6585b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xee19c2b847)) (.fork (leaf 0x1e62d459893) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(start h 2 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1887092ac)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xbe15c23817) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be344678c7)) (.fork (leaf 0xe21bc3384f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1742a81d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x18628c41803) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1322240c809)) (.fork (leaf 0x1de2bc5582f) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1762744d88b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c234467851)) (.fork (leaf 0xf21dc2b837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x19e3346584b)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1822844f899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1b235464859)) (.fork (leaf 0x15e2444788b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1101b1) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xf21642b855) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1be17c2b84f) (leaf 0x121892))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23a472869)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be35c63857)) (.fork (leaf 0x13a2444688b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xee15c1b817)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023045f8a1)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3a473867)) (.fork (leaf 0x17a2744d81d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61cc3585b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x6604c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da374688cd)) (.fork (leaf 0xf61bc35863) (leaf 0x12589a))) (.fork (.fork (leaf 0x105145) (leaf 0x1e638c698b3)) (.fork (leaf 0x16629451883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x12223c46889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf61cc35863)) (.fork (leaf 0x1ea2f45a835) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c2c0eb88d9112a244219cc2ff04b90cc63fa883e865f26240eb432d97020cac5f6838c86570e445c043298fea2e1a193c1f30aed0c9612e8b86864715245c34321940e198c34f431f86720ccc0ea42eb868a0baa18dc16f050d0c66220843d03b10c1621f855f08610c0e0048ae5166a2d7a180cb0b170d0bfe52c8a5b03ad0bf64ab895103b90bee59c8b8685f328945198b9285df270c17742db85b6268c177c9c703b90bae19e81d485d31c9452d870485cf1ed461287ae85cb049c09481d885c72aa453842df850e2f5414142dd92922e0216dcb83133e067c4d142d9879a0f2c0ea42d7872e0e740ec42d5a05640ea119c2331d010b4e1198e7e859f08cc73e42c7846639ea162c2331cf108161028d90857308146c742b7840a3632159c2051b150aa61028d88841308246c142a3841235fa150c2091af90a7e1048d7a853b08246bc420d841a357a14cc20d1ab90a5e1068d5a84f708346ac4279841a355a13bc00b1a9d09d611a8cf884e708d467b4271846a33d2136c23519e5099e0a28cd2845b08b46614265845a3302117c22f196908e61178cb28417329411c820b192d098611c8c9284bf2dcc18d417f96e605fa034cb7300d1097659c88bb152d096e5bb80ad097a046212ccb39160509561eb81d4848f1c7c3d942459702148c18b83888487227455488d6848304745bb423f9d323a6c11ec8bd06322e02119ce75000239da015cb77023200ac08f403796fe0da401b837084570f0c21e8307086908a66658ccd013718bc04d8b82841b354c0f48d54841335d46bb872a840f35845e78d62840b36140f68d86840719945be41479a7e34f45e48d128017002c69c8d28801708f40a3823519f6083c676823319b208b46648207040a082410682290406002c81c903718b1002e0058c668407080c63a4229845231fa106c20d191908261048c9c840b08146564207845632ea0a3c235041e0514116822f1a1e344467e8cff19f233a46758cdb19aa330c65a823f0416081c64a8c97192232140a38c82847f329464f810316ed08f611a820f028a348c6928d130476342c67c8ceb19a6332c5da8ccc8477344c67e8bc519fd08e611c8c8103be320a11cc207190908d667781eb19e1083e0a2823319ad051611a8239041e082c1038ca71952328464a8c97192232140a28c82847308bc65b4235845a3312119c233045e08ac65c4233845a331a117ccaf000632c2116ccbd03c232fa115c205041e32aa102c209040a326a104c20d0412322a106c229041a31f2114c229045640dc81a8c568457002c6324229840631ca107c20504163262102c209040a3222104c20d041231ea106c20d041e40d48198c54841f002c631420d840631c2105c205040e321a102c209040a31e2104c209041640cc8188c528417002c6304209840631ba103c20518ee081c104902f205a313a104c00b18b9081e1018c6a840b08141039031205e3142103c00b18bd0816636820396e631a2005cb6f18b500260048c07001508060048c05001507ce0048c03001507c60048c01001507be0048bfd0015001e0048be7001500160028ba3000d07b60028ba1000d07ae0028b9f000d000e0028b9d000d00060008b9b000507a60008b99000507860008b970005077e0008b95000507765ba8b71171d07665b98b6f1719075e5b88b75171507565b78b73171107460058b6d0011073e0058b6b001107360058b67001106f60058b63001106ee5ad800a83732bd400541b79492002a0daca47001506ce46a80068363234c00341af91a2001a0d5c8cf000d067e4668006832b232c00341939192001a0c8c8c7000d063e4628006831b230c003418b9116000a0c4c8870005061e3978006830b193400341838c92001a0bec647000d05de30e800282e3186c001416d8c26000a0b4c60f000d056e306800682b3182400341578c0a001a0aac603000d054e3008006829b17fc003414b8b72000a0a4c5b30005051e2d78002828b16b40014143800e16ac0024141800e16a4002413f800e169c0024135800e16940024117800e168c0024115800e168400241138006167c000411180061674000410f8006166c000410d80061664000410b8006165c00041098006165400041058012164c00541018012164400540ff8012163400540fb8012162c00540f98012162400540f38aea0022078c5390011038629a800881bf132c00440dd8992002206dc4c500110366196800481af0ca400240d1864e0012066c3250009030e191800481830c8400240bf863e001205ec2e9000102ee171800081730b7400440b785b6002205ac195000902ce0c9800481630644002409f831e001204cc18d0009021e0c5800481030624002407f830e001203ec185000901ee0c1800480f3055c00040778186001203ac0c1000901ce05f800480e302f4002406f81720012033c0b50009018e059800480bf02c4002405381020012028c07f000900e603e8004806f01ec002403580f20012019c077000900be03a8004805b01cc002402b80e20012014c06f0009009e0178000804b00b40004023804a0002010c0230001007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d00560028017000d004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x16ee4878b7e8b731e045bc45b792222dfa100c20116b116d648a8b7e87270e4c5c045b387122e022d8cb07170d16be5858b86801300245af45ad96062e1a2d5c83f16f916a65868b868b4f2c245c345a5960a2e1a08dc11b16ed046608c8b76852f078430f427190762df2025c83716f90126025804916fe175c5bc422f852e09c46a381471a9234a46968d17045e33f41018cfe84e309c469444639e82118c7a145a396fa20e4616883c88e32df44298470838307045bc45a186920d440ea459f970e2cec3fa84f48b3b035406981d48b372ddc166805b023116666e587c11b99047e08f8b768b2f077c46e85ef0b79091e3dc8246871b2e041c4838d061601440ec45778aee328a138c2711a6115be2b790008b2b15bc7ff42298452333a057c0af19bd164e0d081a304a916465bf804500a60daa2c7c0ad059a09f22c6c91316fd162e45089a68b133bbc1cf8ef08ab707841e6855a8b0f387c40a8e208b0b3d044e48f428b07175448b458180560762068cb7f06d203441b545798f9e08740ee852d800a076222dce5b04ce3962215ce2d1c5e387c7108e1317ca382a1d7ceef12b23bc21b6c36d16fd0e3e2968aeb170109de5c08335097213ca139c0ad0ace09f2133cb7d10e508ee39487aa846b2de40b382bb0381083e22d89c9170508361c78b808413077c2de416782ce1c545bc420788563cb2102c97712e6075a0a2c43f08762e4207bceef075e3bc2005c2070af20814104822d1ae6083413982670016051410782351a9e354411d80f719fe34fc33a8ccc81ef334c675827719fa34f466d80f716ed09de67c8ce519ee343468f8d291a69099e1338d0704ee051c68d427384ee051c1398d1f1a6e002c6a84579834a367a103cdb51b6615e46d082071b4515e61168d6f05460ae414cc1a51b3908b614c857904e234dc11682731a4115e66a682711a6234a2138c22d1a3a346c11d822f8416340a116c20b04ce3422105c2710af21604116822f0aee082a2c0c22919a115e60578ce08aef2ddc64f8065194115d673380071cd115ce75380051d5115c675a85711d6a0d0c75b457196fe15c475a834f1d6d15c65c088df1d6d13065bb8f7709823dd2289c5131faa2b447e9451396fe144c7e98ad31fa9144e5bc8fd30a263f522b7cffd09c63fea2b6d01b0402407213ad02300124092139c2671a1a09d4057820f19d1099e139856d0452099a2b6c0af19c906966c981a51b262df43a48d94834b2de46ca81a517090d9e5c38367065e2c0a057ccdb015e33722b5cd3d1a7e1bd437781dc8ac33ba477e8eff1dde3bc47718bf71db1156e04780848ab32e0c1e182f307f9155e2e2869e8aab2dfc4718a070b8e24422a9c1dd03d607622a6cb7f140e2dfc2e888e1122115265c38b1f0fca2c2a2a3cb8712ea137a2a0c5cb0f1114e638f87b08a6f25f4312861e877b0ef44ac8b7e830f1ebc0c3816903b914d65398c3b14e914be4ce8b82830f1eac0c387ae8a530efc1da81d88a07159c281851780fe145605281d88a0705cc24f44fd9e823d0c20789e3170513de10e81be89eb2e1c5818c45161509561e9825489e72e0416b81d900ae0cb2061c42d018610ca277c78316f113ae5c084bd09cb01741c444e3964215345c344e18442088c0ea44df963a293458644db90ae0afc5bc44d98a0e142c5c844d7976e094226acb79033a2de40b281f7038d133e146816504a5132e07a8853008e2de2264c17904f9131e1118084898b0a34110816104a512fe284850d172112ee4b2896b03b912d65c188a113fa25d458e84a8895f2e0c4d18c3b134912ae16b836a8953267c5c1449f851a0a1203fc27d050601fc24cc28f03b1125637886f31725124e5558aa7154a2aa40ee86eb0dda2e4a248cfb9155a3eea247c9df13ca0772243c24d17660942032c0650bee2e02241c30f089a10ba23cc6f70df22e4a23ac6250d3d0cbe4c5832e88e32df43a287fb107111be47081d688db0fbc550411da00615a4802402380460084019846d02422ddc5dc811c888b148c222446d896e2dda233c8531071118e4ea89d103b911665578ab317250f461e88b7e88af0d94581445585fa244a228c38d1701112e6e88de68893387c1498e20888b0c5c1ca412182422dda211cb7d0e822102210c9a7170506265bf81890316244220fc8bb15d22a8a1bccb3106f1107654d8c3d153d106e3a284178e161c12209cfe703e23fa2208c8b9152d103e7a084431e85102e7dc8fbb156e2ae40ee412382462dda204cb31166e0d82203cb7717720472202cf131e51100e7c081ef1f050ffe80383fe863b14cc18e4401970214ac1c641f383e640421ffc1f3201d0fc65538aa517250fbe59a8b2d17250fb65bf81ab0362243a1f5cb7f031a063c48743e99532313454e419f830607745bf819f035e243a1edc7e70e09067e0c1819e87a3077417e88d9111e24521c8c7bb0f7e2e4a1c3cb7f1222310448741f3a01607cc806437d8e522a5a1bdc7fd0ff6075a1b2c98706c90de659b8b9286cf1fe43fb81d686b3281c1ac417182e2075a198cb7d10a61d041984365930a075a1b1c7ab18521eb21b0c95312aa2e4a1afcb790f0230a43bf419f833e07721aecb81128a31044a1432190a60c821acca15143e2e0c1abc3c108fd0d364508b1d14dd0d1e610834685b70b6c5c1434796fe) (ReplayFast.packedGroup 6 0x1af60eb86af04111aee3a088428d731d3c02546b7809630ac2f546b58b8e0822359c4db0bd51ac6146816f0cf11abe3a6874b03ad1ab60d081d48d57124c34185cb03891aa63a3874503ad1a7617387bf0f760fba34bc5c90411137e0ea84e10d29033e1eb80cf09bd1a560b1819902b91a4614780a505011a363a284168d1729dc53a889d0e220772344ca4f14a2075a343c8950be519be527866e8d0b158c2b485ac8d072aa455581dc8cff2de40fd8045038519ee5db83fa8cf30a145df82868ceb152c27185a48cdf225c2ff466d85e60bb2335c1f703f60c62334c1f703f6076226fc0ab0116137a333cb790576058c0e04665807a06a42eb44a18942285c5c1435386a60d540ea465d94aa295c0eb465994aa22d42f946578cae280c24e8b828caf28245bf46559e9e3d442078f351e2e3c82329cb8313fa12a2309cb7d0e82212c2d5461196fa1d34339804a8c1f25941cf8b7e8c1b3e747d742b79f223db415b460b9e8e3d62304cf1d1e6d181e78e8f308c0b3bd4785423f847e3b7a301cec91dbd15c67648ee488b7116c2b846019c4a38e22bcce251c7d15d614e8e0e8ae737ec707456f9bf6385213cc2791bcd00c60188dc28adb369c6e14553806236f2299cda71b79144e26186131e91130e16286111e650b16162860f1e3d0b1613d860d1e1909ee13085751ded098611f85731dc108fe11f826104f60b14745423f847e3b2a130c31f04c2182c728431f863e182471d431f8552181c71342a9853a1814708429d853a180c6fe429d84f218046f44279834a0aa46e941a580620a746df403184f206946d4400d801e00340ef805d063e00c21dfc3bf12b6258c1da855288371f1c10a857887b71d2c52881e90e4a1c341ed42a383d2295c3fd841a80db130c036406b8a6601aa105c20b054508a61058d2d045215b46a24279841609e42898d2e8827104c2b746198826186230ac6150c3119467db8fc48c9f3ed47e2464d9f6e3f0a325cfb51f8519267cb8fa88c8f3e5c7d346459eca0b3a321cf3f1ea9190679e8f548c7f3cfc7a9463d9e7a3d4a31dcf131e5518e678a8f2a8c6f3bac78046359dda3c02318ceed1e0518be1598ed48467391411946299c8e08ca313ce1d1c61188e70d8e308c3f3874719461d9be6381a005c00b1bbd0ae60058ddc854734b413c420b8546082c68242a39a02346213ad01304e90a668099016845b08b46e34239845a3712005c22d00163722117c2391b5508b630e829905720a8c117822d1ae1187611c8db08c3708e46d64275a02a09d20f9d00903e515be7fc856e8c333fdc2b745959fea165230bcff30b29104e7e884128c2b3f3c20945779f9a15da260cfcb0aed0b4e7e482d2859f3dcc16742c79ee20b1a201cf6f080613047bd440388063e1a309cf2f0c233c6c307cf090c1b3bcc2bacedd0ae708fc76342b39d2a0aca150ce9105410a7e746829e8ae33a2413d423f858a15c42b98e87047e3a722b9c5731d5515c62b88eb88467395c119426d9caa09b2132ce5304c9116e7278260858b182c16285751c9a116c72e45758aea39aa305ce370c13388c303ce0d0c0b37e4301cde50c03373c154cdbb053b06946d242799a8608a20d2c56d034a0aa414e8d651a8209e20d2c1a51b2d15b669585139a023452057cc91015d0b5664780ae84eb0b5413a856d204109d613a902885ab0b54289856d203d144e13a90268827104c7f285131fb5104e2098fee8aef15dc7f185131fb115de2098fec85a70b4c7f085131fad0b4e2098fea859f0b3c2608f7e859f100c7c542c7858e13047be42c788063e2215bc2b709823de215bc4031f090ace15982b7047e3a9215bc5731d650ace2b88ec085430a84159823f1d450ace2b98eb0854315c475f429f853e0a8411f8ea0854315cc757429f8ae23af213dc27b053e08fc74f429f8ae63ab213dc5711d7508ce119827b08b6399213dc5751ce509b6169826d08b6398a136c5751ce10996167826508b63982132c5751cdd0986163826108b6397a130c5751cd908e611c82b7045e35ac1504239834a366a114c22905660a7c13d8d66845306946cc40af84da02bc1148265047209842bb44c79fba0e3c7ef40a783c2029c26345ff8002239445b888c8a832e0c31589d9134514e63dc8538818f2de43de8540810b078406380a7010914de0f0853689af0a340b284d7099d13de5bc804509ed105e0f4841689bf0784263449f89be2e1a24ac16f093d124e5528aa7092a124a2fec1e1011a0f1c04244758cb611d2121c00504850ba60f482e88bf710cc5f784348bf310dc5dd8430838b1a8460a86a683872de40e18bcd0389101e20381208bef20ec5be40c583d603122fac78916f10fd61fa8b828be7000444645f183e22bda2f6c943170117ae41e8b7c8bd320e45be45e593422e0a181ca37060505fe395817e85db000417645e392322dfa2eec91716fd13364a28b8082bb07a40ae43f387e62e0a1fbc3f717050fe61fc8b8287fb0ff45c141ef83de13321fdc3fb1705176e0f6873c8bb30784042436986d22dfa2ebc1df0061065e0f681968a7707c429d41c983922de22e6c1c316f1020e0018082837f06fc5bc45c1838a2de20e3c1c716f114162828b8485c307a43824007800e0b821c5c38b17010dc61b88b7e86df0dbc5bf436b86d62dfa2dec78716f1))) (q (q (ReplayFast.packedGroup 6 0x2c9c100483784e230cc2f443b99db60e1476c43ad9dde0eb477843a99de23bbc1d483b90c172e041d78b7e877b3bbc5fb8ef0875b0ef41d68b80856f182c15b471596fa1d0443485aa8c1b3e847d986511f36185430681f31f82130438a483596fa09c42f4826718660a0a237c8e308dd20c65be8863109217aa417c48517050d3e5be804b183a16aa1a1c34f06862e0446f8b7e879f3c1c1e78f048e67384c71445618ac21cca36ec2e50db912661468498905b1c3c537482992fe260c0eb482797020cdc1224825949a1a0c54f4823970208345f5845090432ce424f437385e60dca40fc5ef0e871d0c40ec5c50411206e3a185969033281c2e886a08993159c264481782c6072a1b6cb7f06da2fa41b54497892e2e4240ac0d10b220762409cf611f620b1c408c7751f45203e0568430901b2de40d087c8900f213c5658200900b2fa41fc48038c560772338c6730ce2075a329c0970136194a3ffc1191782046a3e9cb7d0ce61f4a3fcc625112e075a218c43317d610c217bc2f711462dfa233cb7d0d52119a3e9c10d02121f4c5be47f380c210023f7c23d062e1fb65508c2515351f9605684328fc3015c20347df963a29343e847dd815a2dda3edc85302c62de23ebc84d0c5a1a7a3e4cb790a1e1f223c2c78516f91f56228832b071e08f454b47d390961aa42f447d194e2308453b47cd8fea2cec58747cb800611340ec47c9808e0702255cb7f066e12aa3e2c161051a121a3dfc05702411eee3a08b788f6f01540ec47a7917217ca3caca550f0d1e3e1428bb905011e360b182bb04951e1e470868684372df43f5884b0b45085e10b821b02890b0e161824a81c3099c434878681bf037c0708b908f132ba412e4787815a09f2190c5d106411e1643486108f07293459c8b0e89b72de426d816300691df604a83f8848309040318118831719cc19741718efa00ac06181d88297052c0c581708f033b645c08ef91df606be1d78ec50c0505662f18159035e07723bfcb3b0b591df65bb81270146047a3bdcdcb1b9a085410e81d88e3312f433dc0ad085915661e182f30cf61562043c1c1010e1732384cb7f05ea0dc22fec12b025a2e421f9c3c3062a19b2055c0ab0bf90c765c183f317f20fd212fc1ed03b901ae035831d00d2004412f435797ea0d5a36ccb830e121792322cb7d0cc6168a16ac7190c890ade36c8719056d0b4e16a82d288071c64201461b898e186a22dc6d308b50a7e369829e85431b4c150462f8da618ba11cc4c7047108be263822e806302bc2638030845b131c11642c5815e1b4c26382c51e61098626386d3015e098211fc0af098e1b4c11f4575898e02bc2ba42a9898e02bc15444c3815e1b4c26384c284f702bc26386d304f63c2a2a9c0af098e154a18fc4c7015e0c7a13cc4c7015e09e20d2c4c7015e06920a3c4c7015e051a14ec4c7015e0a7470a461d8016187230ac2d50c29104e16a84128c330b5430c457785aa15da260c2d50981192636c86488c8f1b6432342c78e320b1a167c7191ece0b3a3bbc6d91f251dd636c8f948ee7196c32f81d68ee32874100476f82f205723b6c1d504aa0c542164035838200d40e347639706075c3b488930951172e2248e2c818f2de406385cb0f7a1d8a3b5c1dd0d0622c454e46df916e1b7a3b4c97b12fa075a3b3cb3b0dfb2c7437e476596ee032c08f45f596f217d43b1cc2109dd0efe77783bf1de11d86223844f17211d7e5bf839d00860dba3aec33b068207523adcb870fea2cf42d6475997063c6420782288eaf159c0bd827e8eab29343418a748ea712447df4751913e07723a4c0af098e069422585988e8b0dac39ec39907362e4239dc8e70e7328c44fa4737970a143c0ce85048e6b024414782528e673b6c5c08efd1dfe1cc62c48ee30e5f3b0c766435789120d5a396c1f30e2b185c1ff87168573236446e81d68017131c15c872d1b6e1c6c38a800a8e5b08e4005471b83fe368236ccf8d14a63e3a263cd6102ce358a16ac4c7170902be36c80af0ba60b5236ccb790db202bc2ea82d48db32dfc16a804d015d1b4e36986d916fd1c667b5849d1ed11c5e80c82748e2b08bc11645f98b32368a06ec9e50a5d036e06e80db08650c3e187843d0bf11bfe37f8a9e8e1b017401d85d68e133054210470596fe17742f185d515a20702381c8bb15450d7e5bc8acf0e260d7a0cac58d032a16da380c31305d912763808a1f093a2dfa380ca1b17051bfe0c98a968dfb29342d846d78dae178a37dc3a503b1023604680848def1ee40ee42299e42082e79a8f4a828f082c0a382288de73be4378cecd1dc51bb66e587d51b9907fe6e581ff1b991bae7a084531e851ba62b38317085a2fec21c46e783be0752372cb77015a0462371cdcb0f9e3732370cdf71bfd123e7a0848f1e85060e210818309511b7e44985f28dbb028406246db9b961f1c6e646d99d06228c74246d7981a177236ac2e103ad05a679c8f4e82ab05a40aa87b4830f04d408a8155030d1b4e74182f71d091b467d88fbe841f083c0ec46cf8e7e1d0c0eb46cd9bfe384a2e1c5c3041105662db81590bc51b2e5c188a1165612a2364cb7f0ba22b3c2db46bb90a61aea363c56702f6163a0adc15b02b21a82345c6830d150bde45282f717051b164fd8a0b07e11b0e44c85fe8d832dfc287804706d11afe1408bd10505) (ReplayFast.packedGroup 6 0x238c3f788b10c1d250e5c08ae91162239c4a0c5ef05b924fe24c81d9012a094a307c66104122ddc03280ad097a10d4195860f06311f4655487d0927b059c17145dd9312063c0c685dd06f62df20d8c435177e10da0c7c18f03621fb2307c60f073a177249ac91d0b322de43bd883b108124ae6fb84491bfe1cca0d9c91d044e3784002892b0896372c6e6859917be2de46db877b107609e46944191832206cc3f6493397ea11fa498c4b9125b032c23f492b921614cc6db8b77125608f44588b8100c212f44928b8492571fb40a081350d05241e3318906924f075c41485f2905f050409a890b0a6636dc5bb81930d061fb20f2c3d9130225bc417847e83270b341138005047a22c40c98b810966018419a806f06560e240f2839d0e52126433c4925970214ac1a585b292473fc45c38f270c7e212c325861503e61c5c1ff861709823efc7d8881110c63d3c79c8f3b1e5a3c844b78f18923f1264143490b9216247667e820319fd06ae7008e1311ad06360c681ab0fd9246671e8ef904ca1bc248bc7111dcd24565c18a150c5a14ba489c871172524462fe8406921f21c457380088fd315fc5c243238ac60f142a58bff06451f9e3f387e903ad243616b82a70e79242e0a38d288bbb2dfc2e388e3140e1772484cb8313fa1082483c85304e124162e385dc8ff32e0c36c87f9095d07be54e8c3f153d04de09b83b703dd097e22689df04bd19ee2b3867a8d6b198435a4903862e159c38c48ff8882028c2fd48fd96fa21342d148fb96fa1fac2d145299dde14a477848f9815a144a47bc2651c5238f2440ceef11023bc2479c039005a046a1e1c3c303a91b4e0b582808a2710b45fc842e898f23cc2d644038eb220f21fec319061e10cc05181d880e30fd403883fc815f1dd420184c70da602bc2898f5e84cb1dd4132445b8eea116a136c77504d918a63ba862884671dd411942618eea098211fc775047d09ee3ba827a91eb11cc23b842c91e730c42d4425f84be0762176c3c3060e0bb2478c07d00f6071a477c0d500b6175a1e4c3c912f22e0a476ca150ba21a7a2b0cee90ac123ae5c389810b5923a62c28f2c8dc338b421585870dc121462f388508f871c7c3e187b28fb3372c3ec8dcc91bf3bbc4b18ef091af112471448d591ce17bc2f645118a222b445bf48d3952e312454c46fb9dde3bc407b86fa91a32c743c14847908e21545c943398e4a0ce23d7c5e70f7a1eba467c65713fa1b0216dc2db1705233604880f490071444287875116f10b6e40182da91532df43fa88a88dbb024436e473f8216043c39f870b0e4622d220bca57082d232e148828b1721048e050812291930a340b9878e841b2e041c98baf0419211642288650b55231e77784bb1de114c65c08531094701842d944978946125a462c3d90b59230e05684b708591dd672582bf1c9108b63ba822d11823702116c22d1bb123066e58dcd17be36da45fcf0707b23c1245ec65f0d6922d632e86d48edf138c58e83f88a7b138c29e85ae89a70884269876e8497025c15d824b115f2f8412448ad805a00a40e448ab871e148c54f48a996fa21a43a7804a8fab2e1c52687d486130c2417645c391c6170a380c1a30e0101ce5388c3914e901be5c08061097216ca02fc1d909320254037807300be0312453cb77096e00aa452cdd50b32228e6d1856d16f237546eb81ff1b6e14ca246c48d16fd226644982050be508565bc8165042a071a448cf4b1e9a16147968606911f2de43dc870f0b7901960328b76910f082435a88868eab2dfc44a86c88ea32c7434187550fbe1c3c3a8488d9f7a15da445c251176e094a313c9750c4d22265c183fb176e0ff2443c04d16fd189e58e87d48c3f189c30f8e1f1c42385c5f28e0a910b2c7c537488393fa25d44fa417d8d4205f434f48618022004c12a8311096610b23eacb870b4a30d42d44745840617a2324ceef1de216244b48b7e8c8f2dfc26c87448b032ddc12a84b70186160216ac2d50c910b3e1678648853f0b3c323426584ca0a7a11cc2391bb11dd61168dda8c931dd432447778eea3e92159c4031e8e3d7a150c2a10da60acc76b476785423b4a388c2a11da1100e2018776858f3d8c16342bf857e21845bc432d865a1f521c4c41d17022a7c54d8aed047a0e22386c1170e211c06064870c8dbf236436f46fd8dfa2e1a361c767170d199652786c28cb3261432c4583970e2c745268b04868b0d1433244d18b062dfa1f9c3490e010cf619e84d107e522064ad852912c6097a3cac9890f29206e2e4881a8d6f1adc5be466f92e619ba2b6c61b0ad921fe1e1843890fb2ddc050811e90f72ce42d44879967a169a43bc4d109a6075243ac7eb0b4921ce58e8b8690df228459589a890db198c35dc8690fea1aea435c8a116fd219e5c3896f16721bf2380c4d10e01218e7b082c690b706540ee485792de2e1a388c6830e2229c2428c7bd0f61048602e8120909f2ddc08f8bad0241212e16a864690873b1476643a987520eb45c84841834a09e422581ff1b6d048e5bb811f175e048a02fc05f00ce093a41fcf4b107b1ddc7ae8402906f214c41b413382662dda039c07100ee093a037c06f00e6093a352c6a318121a9237bc7bd0ded1b7600e801b002a126436e483b9a7e34f40998b768ea73e6c7cf8fb30ca218540f9871707fe185c3a984c09073)) (q (ReplayFast.packedGroup 6 0x247414e461d83661872005c1b3001637cc70441f3823a07ca1ffc11d07fd20be45f8f0e905706cc6f74803836637aa3f9c8bf1e211b2e50a86ca8fd322ec550404f809e175a0f7c71f155607ba396c1d50b3a00fc00647178142046a368c03f01aa0032367c2030bd51b0601f88ee8d1f0b24097887c84f72dfc24586c084c306cc45f891d04c2181425d827a8c73047430c872c8c1b138c18e85e5963a025c5c145798af209922e5c72b0f5514be5c38b1f10e913de2d38c4b1189057e450890882bb057c0ae44bb9db20ef476d442b9c3210aa205c2fd09762e04291834b062e12cc1c943058fe62e0215ec6a318161a9a158cb870b5e08041f742ad85620ab40ec41b39bc2089c6f141939c16385c2e5418d808a0daa0b6c16d170e15fc5c2417796fa1b3c5bb416d82ee2e0c0b686390ed21fec5be416d970a2df41828639160205b41ec8f0502ee2e0c4b78f2d026a050440187eb0fea382c689818d0322064c29781b305790f3e3f7860e8367026c5c28b7d021a042c3b9874d1c6a063c1e78fc7044e063400282bf1056214c3478b79036624f476282530b2e12645c0839d09ee00d40ce850112320b9a15ece3516fa1fac22482271bc237dc30e87f51c16188c11983051216186c1168def1c06385c7168e4104da0a84086810b0ee61d3409a8177170605040c782bd0c7205b4580896f1e5a0f647828fc71e2e3d5c77881911e8640142058fab0bee17946e686d11d8a171c2cb8edb0c6e10143068da3114620bc6f5844b125615cc71e860104ca116c3b38ecf0ac23b8c7888ef91e1e3e6c49146d19c16344c7828fc7031a1f440d9460d831a1f4222cc1390235064e71a8b7d0fd611241138de11bee18743fa8e0b0c4608cc1828d131216186c1168def1c06385c7168e4104da0a84086810b0ee61d340c782bd0c722c047f88177170625bc79683d91e0a05b47e38f171eae3bc40c88f43200a050409a840b1f56285450c8a0f1d8a1c4431a84050c7a06cc4298b770bee219443884590fda22c40c98edb1b6e3b9c6e08efd114a3c446f58f2512563ce471e8f4f04ca218c76682cf1dc6192c77c86151e1e07cc79087171e6a0ffc7a58617107a13043bb86d0836706447a181771e2e11241138de11bee187431182331216186c1168def1c06385c7168e4104da0a840c78ef10e2218d4202863d1fe20af47ab90051b46228c6f581b3125615cc71e860104ca116c76685710ac23be47888f0f1e4a3c8479c8f351e9e3d2c5548863107a1fb416787770c1a22c415b8edb0c0e180c3024305857a063c5c283cf0c720c140b683d9091611fc0658b768c732e142bf85a8879f0d0c1a58b8115d20f3a0b6c18d0fd23fc47618b7f021605dc78b8b8302da0af40c78ef103223d0c80283d912de3cb448282b902923b6c48a8a150b762df41138de112163eac0a0813508163c147e38f570fea382c71a8638920b05dc5c1818f031a241231ccdf70c3a186c1168def1c06187c2248e171c5a18a43178637080a18f4720826d0e223b9c77e8f111e4a3ce47a78863059e192c30a81f30e2e0ffc30b84c11f7e3ec43bb883d159e18e2482cb7f142a241248cc0650bde208a37fc48b126118e67a588a31e6a37ac790892b12323c3a1e7cb81116225020bbc3c102ee18e424284891a26242c3f48b8716fa38d43f587f51c160f3a31cc2bd060a24cc5c24305896e2dda0bbc18d12920f040bb85630dfe1fb411e88b311862dda0bbc1770c722df4113818d170e1fac49e8b85028204d44a584850782001411e88b311622e04259857b0afa24fc15a8b77015a10d4182843b0c1d24fe28784d7127e0054171494b8d061fb24a4c7d116f11e5e022839d06d91bfe0a081350d050b8e02284aa82ef2e145bb863916fa0f04113818d015a12dc2bf857b0afa2e1c3f582e302ee08f445988b1086a0c145c0843b0c1e0ad4145888a8c7324745be87e9170e1fac3fa8e0b16ee34a406581471a2638d41e7c7e91fe23b0c5bf83cf16fe22c40bb43cf831e3bc42248df7044e378430d822d1bde380c70b8e2d1c8209b43888edb1dce3bf430e8623046618bc31a82bd079e3c4431c8f5703223d0c0c69005028204d42058fab02ee22cc796863d0fa2368c4518deb125606cc71e857304ca1804766845b1dc6180c77c86051e1e3c8c7938f3b1e6a3d3c7a58863107a0b3c3bb864b1f623efc30c81f30e2e0ffc30b8fc7098117963c987970dfd0b8e0b382e282ef063c0c8824282db2df40c8818d02ee05b42f282270ffa2e1c1918b84928f12dc5bb494590223ec24a1c8e511ce075a15ec2bd0fd22e1a3d2c04d06d11b3e0708270857b0af43f485a88d5b068c356466189ae24fa2e9c60108b501362e9804d16f10af615e87eb16f9183e19b873d1722146c1c942bd970a0af430787fb16f9183e1978177131219843678b7d13e2214c2e2820904e21e943d086fe8bbb1984473881e857b06345bc85dd130225d45c1898907b205dc0c78191044e050400281350c1e0afc15a82bd16fa1fd41bd86af0ff619cc138826716ee02b44a18337097a251419b86730d5e143c022839d00ae0db42e388e30b2e1af43d0832c928b126403f82870aca157c395873d0dfe2ba41c783930d061fba307c22716fa0dec357894316f2143c49e800509ae24fc0228337073a0db455482430b8e) (ReplayFast.packedGroup 6 0x291e2ba82c6948b15ac0d24a438d5e170a520ca870f5928fe3b38ee6947701040e14a399e9a0b1a502ca05118d1b5635786d48f0f1a243c381d683371c5c0cd44799a7e11e469e44d38342134a51bc717153928d676d8b811d9e21047718ec30b1227423f2c5630fc908ee35781d70bde21a411d427b96fe0cfc13d43dd87ba0f9421947e996721fa24bcc72912f11c863908134945f2df43f5884d0c8928b616680ad096e255a1dacec516fe27444178eef1de20ed43014a298c4a12a23ebca150b8e1f5a511c1470a65286677389e79dfa200a4cdcec31081260e185842e8f9b29343e64979968222ec469493580ae020a491c82b133524366fb8dff0ade279a46acf3b1e9d226625b80ad109d166e2ce859a8433372c10c8dcc908315c44e8882f075e3b6c30142d39f7a0b4a1dbcdf7055211242e943b191960edc1d842a5921a0a9439e47f7803a028403f441b8836372a3f9cfb9155a3eea3e3cdcb0f8e3732035c065047a01aa39fc8e102262262314c1130fee1cfa150c629054108ce11982a08c5f18a43174299846618ba0f9c1f3053118ee3f9863a90571fcc79348038fe63c9211cc239105508b6116882a84db390c13647f19bae200a307c60f1701132e15f84ca8fc324d45c147c3949e248a3cbc98317051d963cb8b7e89ef13dc5c3432386462e1a393c50f16fe144445083868e1b23545c04627827e1c322acc627170d03262ac8b82801b032400646cb8d962e0a35ac8e30d690bb617882ec8d1b1fc452887270d1915d6420875888b715d422d45fd92f204621a0cb770bfa1d9215ecb7702521f82045c8650f85021604580848337124c341862b057906661a0819a814f023c053409d96f206643334089813a0222360ca191071066e0cd86c094430254062471790b221241f8413396ee04cc38b4009967e002250fc26700951a3e71485788b0f1a3c5bb41ab8b0e06aa1d8c3b10931286e24c824c91a30dec4684601889615ba114cf17045115d62ba84490c01283e4088f9f1f623eb47df8fbd09820b4a105c20b058d17060e38ba50b811ba625986e89147228c4014a0993b60fba417cefb105d267e434834e8b0f161c714491d89062472379c3c10b2b121423f44138de6267a1ffcd3f027234f2169c41305a607cc2ca829907fe09d24cbcd3d0276265a502c1ed0df5273e4e78b768b0f161c70541b38366116a3ffc7ff16ed280e55488b115410dd61ba898e925b12dc49649d5896e1f9209ac143026a05043b54229845220f24afc7771f61256e777895f1de10ed64ad83b508b617640d9c9bb0c0100166898da313aa112c00281b291bf3b145bf8b811db616244b8487d8db60efa3c0ceef1de2237c43e415782ae1a7a1dec82f077a1e024f7cee313a1279e2248e2893c70f040a285fa93c307b40ec49dd9c8209b212fc45304bd27666ea880293ab344c6d18b7908961d4c36d856a93a70e5c384441b883637324e8cef9105d273e166825a87630ec446549cd8a66112a4e5c06700ee10c24e4cf211e69271e5f0827e938708840ba858e849b09345e6824e9383112c70049bd8d7e030c24c49bb889615ca4dcc3c112cf0c6421b46499dde3bc43248967172526b67a08f430dd6097a4d5c603110218124d3cecf1dc5097e4f2825e8b9718ac4f284ae8503172c14049a58ae6174a4d1cee31e6a268677c899f905e3c824cec03503b10e9677783a51de124d658e89348bb3372c6e6877b03d61f1a28acf35107d10de21b843306161452132ce3d04c9022604485d893373ce432186551096218c32588111f623efc2608638932f04f45c84995815a166a4c7c98f16fd264e11e832a93231bcc417498f86e22eac1b7431f863e116a4c6c0ad11960b2413f498391422c740c140e184ce21a40708be1015a09fa420cf231e6a22444208f4a868b028c427403d80b603241a2400d807a00323ffc0ad0ffd25e6133804a8b87177c2e14977847e098430289738b123b0a4b8c6030c0925963ff8b7690eb2e1c5918874801321c4004471596fa1fd438a49638d62145a4b0c0a103b1257659685a8888f028c098844701891c8e3fb82e18e460b823f3cb7d0fce23f2390cc270e4124f66db893c82af055c3514959914e255e061807e929b12a444b87728de73b6c5c08b7f1d8a1624379493d8aa624f24a5c5ef041115de2bb86388d9718b436549498dd6076449fcf41089a3d0a468c96f11a124f622585f90ea51c8609a81410e4122367df8fad111a18e23e5cf411e861bac3e5848e82bb05ac0ae4935914212a2498c16303a9248e44b88b70be5037631580dc923b114c0ec49198ad2158c24f47c78f8e1f3c0ee44d382c6134a48ac8970db10ab670f82ad1c411c863418aa1083a22c439081dc920b07ac0ee48c582e6065a45fca150ec5013e011804e914b08fc30247ab8bde1eaa443cf231e6921f64ad81dc9083103c78b47758bde221a30bc61707fd01a60328068836706cc49a47538366247442040af917e06cc48e80ae823b04743a94749836624743a44605917e181231dc8bf0c75101645f84048063247401842c5917e24740d98775058908fe48e81b3047d15d648e81b30ae90aa648e81b30551130e45f81b3123a1dd42614553923a154a18fc91d03660c7a13cc91d036609e20d2c91d0349051e48e8146889706cc225429d8366)))) (q (q (ReplayFast.packedGroup 6 0xb34453478d89c62c7c2f2878c95af0cbc56b40bf970610f444480bf08692d1e18c81b0908b21145be4b43872600bc2d948a796ee02b44534367970e2cec1b346218d06077445987ec86eb0bcc1ba866c852f188414b468b949a2c7c345499b93362dfa566cacd162e2d0a5a2ca4d10f52b6e56d8b86858f224416349cd83da118a49ec93d139928d651a8b8695272a4c5c34b4390be080238ec20311f51c1e38e87070da92d065be87eb13452996392844b14ca2a7a154c4b9055115de7de8ff10aed1df67cd877c967f0a340fb8196841f3d0c375820e967b1cac412477d9f3e1df23c9c7eb163e16ba3c5c7930f152cde3928b3394ca1c0a446c04d06d51c265c182f50e12036606c88888efb3eac248888c8b6b059c125406f97020d2c295806e84832ddc25c80610481117660585b486db2e0c2a7845d0ef90b2e287836c800f0b2c0978006915f12e44574b3184e230bc0254b2b8406198c23f43f9812a11041fc487990f22e1a592c2270fd6133a063cb7910a61d040634b2396f21d044474b21970e260443cc87918961d6a58dc65d170d2c6658e8a78962b0f644ba88888b632e1c59d85b096172ddc25e811a96130b5c1528b07812a0932582cf3b0c86212c325861503e6185c2608fbf1f6220444318b03881e3d3a2a5c4e30a9616ba580c74f16f927366db8b791b4216644e644b1912a1e9a096cb77025a12c408f4aff95d2234a57ec7fb05d1184e5be87eb0c2506ae0d5826482b32e0c5bf89fd163a2b3c0af879702b10c8604d809706412bde7a6883c95eb02b435f4af391762e02279c17d0ded0eee019802902350ece46484f287630a3414783b107660eec0ec42e396fe143c00a801705c50e861d088ca95e313b43c74a3b94760762442c71311092bbe17f81d7065e17fa36bc5a10dad2bb60b788548f072c7c3c144a3970212f4251478393021e0a568cad10a0920161338aea8e6f149439b444b8e4a1b5203acacd0895018e03a806308651f8e3f182e087ef2e0c40283f68dc337fc0c98e190dc12bae395872904f9285e00d801501460c64219497995d225e2062c4410146049c062448d942e1232462c2550cf50aa65bb81d50b3a0174120429d83b2126446241ab9216186c6e089d91c020a740d582a895cb159c06784d30ed90c5618a867a933f1abc4cf4ae387b2032c24588388c73130431c4adf8afe13d253ccb8712ea1692477c5d1159e1e2a1a2cb77024e0d122e0c5c116f118ce0ea835311dd11d650a847487173b0c53c42978c660a5a195cb8107162fcc1954687916e1a1a3bdc77b16f21662040c0b5010209fa3bfcb870fea1dfa56ec569015a030a56dc7f50b592b6611387eb049926965c38b3911d5243603e80b104fd0b764aa8ae305b920e64ba84b712650b166fb8e0b08920b1211fcdf71c16112411f45799bee382c22489a4889727fc41c42a99216186c6e089d90a66112c4868df7055211242bc4277802a005c00c82768b9f173c2fa4133869604ca2dbcb7f159e16da122c4bd04892a465c38b1d15212b5e1bd8684952319742d2496b91be181a059c0b3010207d21cac853152104ce4b5857f16ee01844298b870a5612e44108a8f139e02b4101847115ae2ddc03082cd015a046c55b897d12f61da456485c50d6207140998a8d05ae0e5256bc91913862a6a569c89f0fa12b261138466946b0dec2d2496d872e25b24e2c4050c791b0656686c0872b0c2c1ca42a5872e0e74152496b96fe22845678ab710a628542e883870b762ddc03084bd060a25ac2bf8b870ea205f410189ce874f12641d388ca90ab067433481f48daf1c040ea453590aa1b5a155c70f155614d2152c2ab054925b61858392874b099c4b240f793a228d41d280f7055a174a416c96d164a27140af42c3857e0b0a0accb7f11422c742db81590b9219744164ac38e56234a560c23d117601ba55fc16f051a09fa55ec4b300c202b4166859d02492aee5c387eb16462a4a546cb7702662a3255cca150ba20e1a509c85314250d36567870b14ae0d3243ccb870fea21e2509c7730bd1272e02c84508daf284c36b48af8b3a11fa161c8af058520865c3896f10411b5e58c82008be708f42f94295939607620d4c2950e79069e0d481a6855f1b5c5bf42ab855e0aac0ec4ab796ee01841668ab0956b3f1c26040918122132a355c6ab092618ac35247339bfe1ccc1324ab385fe1e9a091cb77024e048a558cb77097a1ffa507cf2d0aea195441e82c7141d2abe02c8aa3873a208a54dc8610b39069e0d381d49533296436f4a938b4e31342d24a918cc617a2547cb87149a167a136ce2904d928663888a1886bb01941ae47d78cbe1f5a546c13903b121ae485886a84eb3cd47678274871f0e3c5c249239dfa18ea0d7cecf0ac23b8c31d892313a206bc4174a8b875e3b12435c56d13b116de43585b69513228448d47c996f20aec3e44a8793e6012a53fc23d153929e65c08ed9075e25c253ac115091d226e5bf8a150b8e0e1a208c74d0d5e0bfc20842db91360b6a539cb811db616244f74a6f896e0d5a2d8c7f50b61022604481d49137226c36c4a6d896e032c49949a38ee623f23e7cecd134509d677189a083e707cc13a47ad8f9e1eb23f2c3d50fc9265e4cb8d3e94cf17bc45e4a5f847a22ec46147e5896e1f92525cf4b058d29265628aa514ed) (q (ReplayFast.packedGroup 6 0x6fa5dec57f1709226e5bb80a300c6046a1e6c50f0a222dfc450889a87170e2c5bf40a7879a029a428cae910a12eee39287889437026c50d4bb78e4a0a8a5c7cb8f170103d60b281d905ca03d25dac57f170914b641d83ff0a5a15aa05ac0b5090d1d663ac883c91231824448423b95d208ea2dac5b516f1273e5bb8061139d2ece18580d7085d2ec62bf8aba8d6f099c35b4baf97060f045a54bad85ee228413d4b0d89660d5a559c11306ca2aca3accf2d0eb11a2e78c8b830c122c32313cb1f149a1a2c0ee8c390c4d29ce2e8817c89b313641b543bd94e60ef44e84a21851e110451043a391b62624343408997020e8c1c9405184aa0222017c02f00a2101a427cb770146018c4274aff8e522bfa301c9d1105e12ec3014023804607525d5cb87130e21e2404c22704ce202428b4b31963a292253ec5bf166120de5be8663106d290653e8a4085572b3c1554ba99a7e34f441d86ef11012e9e5bb84b7023d2e967a089db1e851d8676d8b810c6218dc4b98710843f087c3b04ba387460e825d0c12901eb010407a490597061f8458e8904919b049c4664905920a12a2060cb8100de0d2c25c8061018210025cecb7f008e143c245833f01a10f261e48975173a06c25cfc3c912ea10d42208b8286932e0418883490b6514866db8599168d13ce37089dc89df13cc277433986722bba28cc5190a422e4221bc31912ce15a421b43f786320fdc0ec47498e9215ca5cec43d1705019e052806705052b0e5b98b84886f10dc0d88bbf047a0c2c561891e8a87294c2b4854310bd2e6e424885917252e66032845088db0fc423649cd9172249a107c9cd041d17165bc85c50be91c365c088bb15d21c3231ac98107b2240a318c6310c6a12ec7734b8f80c214ac2d94b71921614ca268cb7109a1235e46b826493c320ec1ff89e10ad52d1e6e089d88e0f042c08781130ff61c1a573ca4d134927fe58f8a4d03e90a0635f828093df0f5452f47d986962e123e0c7c116f10d0616483408f77080c15d87bb15cd183670b8e2c80ef2e0476c83af13dd019e0338077086513de58e860c878b0f641e284f68ddb1f6437649f787822d1a4cec9ff13ee0e42478c8f113391dc642c877091e32e3c4788678972f1fd42d743f589c617941fa4b9582222b5a3b2c76512cd07ee555871f07d107d62b485630b5d06462cc8b78831f22cc0c8818f0485016602c81fb03e92e3e04c80b1038d14c65bf84d70a1e0b8c4e981d886272e04189853094072934501469582ea1a52414c1d708de20a25c6c70f11dd2e2e5c387fb1349263e17a898e937315a4550431b851a0c6a0e5c07d039514f625989b888b315a429e405596ee015422c4b0589921db20e0cff1160901362e2804d03812e260568b7696f7250c51885ec96eb075c15c8a6696e72dfc28783370ec92dc661c858c96df25d42c1476d8ace1db2382cb7916fe00fc38288150b992db6133825a8ccf199c5bc430d803a007c5c0833705ae0c34291820c8c0b1814545826094a3075c0b38a510da913b62768faa95732ae45bf490585ee09ea2dbc5c90b6d14be5c38a4d0a5d0d7e5bc85d106bd1ef63de85df0f611bb637689050ef52dae2318003041d2da625b86f296c72d8c5c34829905212c25b3cb8712f62a425b2cb8712de2a421aac355009d2d8e32e8b1f15a922165678884895b197c32d865c890312b424089328a77030429d4b61815a247a5afcb8712ea2a425aecb7f0a1e011c068453f89c614fc2d74b5b9a7e2a3469e4b5987b20f043618b8296af2e0425e83170a612cc62f082088e77260451888e716621cec4fa488d80360efa39dcae90bde2cc439d8b7f11ce2d5c5c2833f0cae22ec5188209111a143c2e28b7896af2df43a64b5597060f041fc49c7938e09f2446cb7f0bda253c104839f11192cc63398b7c960b3c845824b27907a2c362078f4a8e772df44c08673140e1cea34bc7470d2d28860528a2095fb0c5c25e8438951328542e88acf151116e603181d8854f2de435485b8840328545938acb10b20802003c2a7000d2b9e15f85f695bb15fc5c34a65859a01840fa45e38226043c0b388b488bb2dfc22e85e2928f080c4a38932927b01345bf4913928e2caa43ac5630d0a1e961978b868ea72e1c3b488748e7f08f452c873e8e93242c49e47098e921d4c5bc408b8e82091c04589128e0b2de401f8086894b2dfc19b87a4891b042c53242398472372c116822f1b4636845ee8dcc86eb2e0c24684a486670ccc1ba444b8216112a16dcb83142a0b6a157c2af0e090aa61548b768c671c245bf4279834e18ca0d5c2790355267e4cf8b7c81ef03dc5c04a1394262df2559c1111565268e4d18b7c87f30fe45c14a4f96722b7216ec2dd17011cde39b8b848d0f293c34344b1949e12c241cc3d9107125b64b68b80848b09145c04395872a2df2533c74d14cd2abe5578b8080132b9c004415f82be2e0a56acb870b5e311c2d24a9996622df242fcb0d170d03163a58afc8127024c062453595aa14d2416c82d17051b0642f86c08e0325ec54c4085844602121a8c3510e011cfe086873e841f083c7a043f7812a0fda43dc87b170d115e0868113170e2ce422b4b538afe2e125a8c019002a1dea00dc01f00361dea5a7c567085d2d36270891e8ccf011c3334b4b97060bd421e8888932b26545bb4b4996ee) (ReplayFast.packedGroup 6 0x2f645c24407805a00e42034941805200cc203488d89f2174c7628b7f12e222341304557821604342ab493d87b6268a495cbbd151d17ce6db86510aa617ca48fcbbd09e9072e0b281ca8367382c22481b2921b288c694490b93ce1cc431d473388921cca447ce130fff112447b43c79bee1ec20d1c3c7107904665bb84b70ffd009e42f8a630fd900960d18b0116f2009c0128b7716fa241c25b826716ee02b408c45cf96f22b3c44786f70b9e0772344c5851e5a3cd221cc26710d20a0a10fc319078210e210ccdcb1b9a086410f877a8ae73b342b9444b821e042c344844a8ab72dc44dd85d31db22e044b88ba904c111565bf8a7308a902a6054855a81b7281c06d48f99d9e15c21becb3b06f9224638b85f68d172cec57f43c791221a2a1e1c3c7078523c627c89bb1076106a184cb8115d2250216cc1d505b20c22463c8950cb11f864b0891e8f0328543f0442388462df233fcb79033a143c33f45759e5a15d237dcb8706ca21e2305c8c70f022dfc2c48b808a531bec294860a8eb72e1c4c2875a91c3248c435861a917f13b42908da2915b0c5c2b384bd11f1228e2cc8a23137522761478b068ca336dc32846ed8dda26ea449c9e70c7621ae25d8ee2857b2ddc25c82bc80572ddc056802a90bb2ddc02e825a905f2e0c4be8a288fe3158c1ea84328d3f089c41a412196ee035409045f3938217e427944af821e04443fe8a128947099c1384205970608142574415857e0aec34f41a7859a0f045c18b7d07aa2e1c1ec81a70fea1b0a0d3cb8507822e0c5be813316f20f5c1e981a706960f545c383d900c212f442e87f1105e035402781990ffa1fec2518b7f05720304492841512c5128e5c283c117062df40998b790a560d2c1ea8b8707b20f5c1e987fd0fe2077c0cc837b05fe2dfc44987010be6128a42ec227105d1d5e05686c717c21d5a417c3c117060f541ec85828fe3075448c89c28bab175449e44ed89da27643f888c116e120ae5268b53170d201e3fd837b06ca047a401c89d0fa11f6e2e9877b13751ec6300844911ed1e4e4ec871b028d04763bb811c8efb12cc00c830b13ed1bce25983350de51d9e4fc89f4824b0b3405680cb02491ce653d8a830f6516de2db8b7e8847214c21145578ee6214c2ab4711949a2b745c243a187420eac24c43a793ba1d821d0c3a1074d1c262b6819289cb2e042d084e503a90d7e42e835e8e0f2dc44dd46f995d222ec4a746959c161124709826c8d0f22fc5c14147828e27643f888c1144519460338dc10fe214846d18a228c872de46d0859910d501ae30e806a80f315842b6861f032601e2246c113091900c603380308c773bfc40146319dfe20aa30dceff0c75181677e882a8bc71d9c31845b18ece3ba22bcc7110c6115ce3888ee884cb38ac13242398472380a2b7c2391c09002e11c800a845b08b4701456d845a38122b0c22d001514ce384856e89f31c242b944f38e123802276c90b0ad91346485861a828f051c2b640518b3a01421fbc3f717050cce1998b7e898f158c4f744b18216178a253c663128d112e089844a88c3296c5dd445f93022e7a1e4c981079111465a28b86882f13445bf43f595ce2e1a1e6cb19170d0ee63c98b8686eb2c741fa435593a62dfa158cb29100d08fe1ea8b58846704445b341d396de2e1a0dcc56915e903de07b8990820b040408280fb01f22632053c0d3014d06be0868ab28303131c5c3417f94ae1c1a0a8c2210d29053e06a8354823f236434340f391ba299a06fc8e112fe12c206dc8db0e71020652685b080d7187c035407993ba08ca035c4f3046501a670584490c45019e0a3861a80c7382c224860c8043134c3b64005988a01b45bb897b12fa2df4357834f01c21cac0028417142500165bb897516fa25bc4be897b0d5e0d3c07083d9133e02b4061842d0af6099c5bc800501aa068c4ca804f1266046408f80db07ba0174010806303b224340b981c300d6143c2538374800b25ec4ba897d133e2df43578bbd188a25bc1ec814f109a242c451897b12ea2ddc4be899f0c3608b470281931c16002c22486231c6a2774150892b04ca1d9c3188da307b225bc056842d16fa1abc1a780e109da030c1338d29177a3fc47ab8f2d183a001415f8b7907b225bc06184330af615f40f481a100f21f6c3b4895700ce0a0c47888ad01e60a2c1e684f901be1142002c15116ee034c15f890b1146186c1168e050326382c00584490c462774150892b04ca1d9c3188da3015a10b427680c31a523cb42ce876d10c22e0476c800516f21cac5bb80ad018606740f181d302de226c08d81d90066070c0e483cd14a100166db8533000a15e476785611dc601a4689890b1146186c1168e050326382c005862313ba0a8449582650ece18c431d8df71b462ddc6948b5107fe08fc4178605105615d479c883d0c86195443182cf0eee3ec4328877c80d301a4040817e82a3229c2fe811f12ae0ee40f1806309c236dc0ec88610a6602045c080050af205fa0a7cb7716fa0d3c070872b015a10b411e80c30866219413387450b4624cc4538119023e1dcc24e80db07ba255c03281e300c607a411184e10eda21840358b81018a296c0a8846115d20fa43d881b914c20ac437c89db029e03fc22f417f9f723f1c7cd81ae80db29340fa406983b205fc44d818100da01a2479c3bb11e6))) (q (q (ReplayFast.packedGroup 6 0x3b645c08637151615e21eacb7f1d860f52408c6231e6a212c30f88078c96218c30a89450fef07cc3bbcfbf0982185a057c4c31e9a02ba159cf4b056519363bb864c8fa71ddc7d94781902219323bec8111f65190679d8f508c473ce4320461f9e723d4230ec61d0c4515862b0861e8017002c30f47678c3a187a30acff10c2918667f886188c2f3fc430b448d821e12323aec9cd03ad166e008859a8897112c5bf47578f022e0a1d0cba3074114ce4838b7c803f007c3be44af895e2df219dc3cb067500e601c8b8689e713cc2994233821a08ca1dcc3b9086113ce27684f285b31d7416c4125896e049239bc773103900c601889d88e2728943b34595880a18fa24ec49d091616da29dcb7f1d86201a29bcb7b17010f5676680771e410ef65c387eb16c50d5e2308b74866b15fc08d4243866a16520e4cb7f090a263a0b8cd290f9a156a074cba909f1016e02d8854819b033429d40e593a21fdc1de4099916225441214069801601a2002cb85000a2ddc04c80ad059a032c5d384b706ae2e0c1ea80ed14d9026604c8b77015a0b3442780e50fd61f4c29b89ff0e2614bc4c589890e6d03962bf8b8481331d5c5bb800501962e1425b8357170602b41668ba7109e2c7c5bc819d0fd601b449583d502e229b40b781f701d2039413f809903911d5e42787eb0ead21ae7618b7f17023b641d78a18909f2e142bf8b8690273b1437846ed8dda174a403cecd00ed1d5e33188fc8eab3efc32a8812800b2ddc0028639170a15fc346471d893a12143aa88d916fd18e61668756800b2e14002833f111a1fac426863917060f0424289130b4518e64468639111a1fac42685a28c732ddc49580ad100e12dc1ea87eb149a247c527856904062d244278abf03b100164468a4d16fe001444288950fd624f2002c88f111a38d42688da309da01e4761870913ba15e44358b8516fe12447cd8fab1eae3cb42bf8ff10c722e142bf852f17ea1fac5bb84b7000918e65c18f19081e101431e884b0c961c745c08ed9075e245c4f38f391e9e218c4088fb11f7e3f1c31c471d911a21344e7871c911f1a342bf8b84911b2e142bf8b8690d721ac5c38a2e903b075c354881c90d715fc5c241a983520b5a32acf2d0caa20f479c485b9e5a190431e8f39081e3c5c173483d8c0a21ac31846f59a7e1bd469e459b96ee02b425b859a8153034c05447f79a521fda3acced9170222341d788a488633b645c08a3f0eb1029605284410861201e1668b7687ab0f541ec8aba8fef2ea418f47f19d9e3b8c1de47e7951622923f2c3c1096e0ff23e6ce210526387a3c9c01f003a14a23c1c115022e182a0a1c1410286182a00bc015002e14a23acc9e715160b9a39bc6a9116a1cac4e3408181022e1a346cb871676046a2b8cec3133615c431845378d1a14da2bac57510791c9e69381468d4f180c79046a39b821e4a336c7eb170d189e5bb82cd0dc90d0e70583428a6f0cbc58f87cc8a2f1fac3c1450d95da076224ac9d10c61112e50889530b19036e33180da885711bc42d4421940a25c219dc33b0cd9101e4f586a2877328fc48542e79d9a0b9a1a1c9c1111d054e4e08600829b054c0a6432383da14a2173c5b1112504767f88f1917063c8479d8b0310c60b3c08e8b630eb10b2e5c38769157506b65c288770e6d06ae2ce8b688337162450c414d829a1a9a08dcb87149a0ee201cc225064500d608b813f0286189a019c569092a145a016c0150fed00a65c2819b0afe00e45bb8b7d16f200b40228b7f006600a401a8b77080e2de4016804516fa2dfc07980d304061ab4000837b0d72099c05683ba806b00d4284850d089602b41e0811b05920b440a284330ad2098c12b8a4d05cd066e2bf8b8680a72364463403996f200b40228b77080e2df406985d504062dfc5c18a150e4e00d4356800101e600e41bd86b904ce02b41dd402d805a00e65c3857f170900b60cd83431f8e2e146d1822f1a52051c2b68b51002a2de400c89410cd236dc51189c1085600e4029802d080e158430f8b7707fe032c6898b7d1c6a080c0d589dd0542178c0d688d911ba0dec3f383b71d9e16c447088db1eae108429b83cb05963b0c4cd8491089615c43188f2d062a02b42078f391f56046c31f8f4f04ce0b4443186b9059e00d4325850d1f36283c10b87e5071514de210819b035a23642038b7704062de44a088dd0fce03540698b85007200b435684e1006a222c286844b015a0f0408d82d104ae14da3f2c311036114de10b843288432ddc20380cb16fa080c0cd81ad11b223741bd85a310b221241a18b85170628540028b8306f623445268b1d1142160c3f28b0f1492282421042cb8a1e12141b941ad970a2de45bf850f035a00d2157c2cb16fd080629b8625136a26a20cdcb8516f206b401a850f16fe112c5bc8b85035a00d4287850d0a22250401c802d080e2ddc056811b16fa293410182d1015a2dfc00180cb01e61fc45268b7f0e022c744508a1504020dec1578a77123e254c59a819a8fe32e0c1e082170fe210cc2b4826304ae0b9a225cb7d01e62ba459c8a4d100e15fc2d68ad506ca2cdc22540db9302036a173c3b9111506b62038b8516f22df410181a1160225040d68015003219a410e8b770b3a000405688f304ce012c17385ef06f525065bc81c9037e2f645c2440796f2250420381c9037e) (ReplayFast.packedGroup 6 0xdec32288591092236c5038a4d15d2198c181834f0e960cbc56b89f514be289c236871705ba1e6c1f44003949a2e045748b831462260423087e904ba2ddc38688bb1672243c24280030e561e840708b950a6d000e1b6800311ca2d2c1bd83c480072e0457488bb00061d0425785330f4214da001cb79167228c4487870d13022934331836d11ca250c1bd829704b219d43598683044a135c001805e86db2e0457486630bda27d43cd89fb112108465bb828b020a2df409b8b8104210d9e37d855a8423159c5c48b83067a0cfc2428baf0afa029c1e084b706ce2de428784d30af61ab42ce81d5029e00fc24c81c30422070c5bc8b8301b60abc1b480f105ee0db4472865886db036c0ef8b830af612dc1e0837b0c8a0afc382809506da161c1f142118fca10cc109821102890f8e2238b9086cf214c3a085330c8a099c11384c90a060d5e2ce88a6866322043fb428b96fa04dc43487f50c220d3c3a5832f0afe0926526877e820b2df409b86631e322e0c76c8b811bee22fc6ff84d1045a1b842b08db716fe3b0c1d78a0711b6036c31786371f8e3cb4202840f0c7a06545bc8da316e238d44ee886b02d22ddc6948105170204dc5be87f516fe03cc434834f0e9615fc52683a306cd041670586fb1712384c1c587ff0c0e14ec7908a471e6a09241e0856709a612dc33d83150bf610ec21f857b08f615f405386ad03aa053c18c8173020a146425f84e70a09092616782b31f56257c248857f0c9906565bf88530e8217445678a7308aa065437b8b8c826f15fc2688df7045a22fc37085611bfe09245be835717060f0424284a706621a541508e0b1c26112471a88f709223eac7ab81371f8e3e6c46841379e3237dc45f8dff09a208b437082490ac22df41ab833f17060f0424284a706621a547058e1308922e0471a88f708620a8440e8405169612445268ae91f563d5c6db825d05d23f1c3958b77096e02b42bd857d07c6089c1fc88530e82128c0bb867916c2157c206828b07620eec09b84d887f3368c5b881911e423e6c48343e39db237dc68988bf1bfe0924268822d0ac21b845be835717060f0424284a70662382c7098449170238d447b82e91d8a3b347718a4d1f8e2ce478c869508620a8440e8405169612447d58f571b6e152c2d183f910a63e6c3bd8da3120e0394790433197060f042428b4b149a2e045748f5716fa3c6476c8df7117e37fc268822d0dc236dc4bc87210d762de46d185d916e2180471a87ff00d627747e38a3f08622074458833086af2e0c2688df7045a158445f86e11bfe2df41248f571e323b645c08b7f1d860ebc3178637080a38d44ee886b081e2dfc1748f2d02d218f443182cf1c6a2e047e384911f560cc470584491c2623dc29d8f211e6a20fc4af857f0c990cc62488fab0d160bf42638b7685fb3e6c42142e997022ba452681ef0fd22aa445d846101e6014c1b2837b06ae1dcc14b81dd05fa179c2668a3d14561c5c2d1424996fa2e0c12482e904922df45fa886906622de45c1833d16ee2da4269859c85d30f845bb42b782d2218c1678607056e3cd441f82e887c30f0424284a7067a2fd45b480ad01aa167427084d309922de4429874109450ed676c8ec5117e37fc70988f71d9a3b8c5c08db713a20ed45d4855282e336dc6898e0b1c6a37dc2cc817083233b647628ecd1dc611247058b811bee1fc41da819103650a8e3fa8879130a0a8a174cfa10fa6124432642a39756267a124cb771eae2e0c20782491c6a0ba4796856707822df45c08b7f1f8e15fc25b80ad061e285c3bd82a30bf60c540538da109a61ab43b6859d029e24cc24c83e307c22b646d1871d05390a8e78c84491bee22fc6ff8e0b1c2623dc29d8f211e6a20fc6db8b7103660e2c30382a285d32df45c08b7f01e615fc029837b15d2293459c825915aa261c1b286af0e4a2ccc1744259949a096237dc4491c1637dc68981b30ba61b6e36d84f911e205042b542a389a237dc11688bf0dc227744358dff1c2623dc29d8f211e6a1904035881d080a188c43182cf056e3e843f987e6853b214c3a085d1159e0d3c50982a30e161e2a124cb7717062df45c08b7f01e615fc43487f5069e1d2c37d83c116020cc45bc857d0af612dc47f856709a602b40538315061e17ec0ea859d029e24cc3f2849907c60f840b28249056a278c278821305391fde20d81b312e101de76c8ee3170201dc1da455b9b6e1fdc00d855a8fef3b645c08db712e221f42ad47e78fa6193632687f684c33b645c087e704c1251e248878092832ba41be493d8e8221a41a7491f907e2bdc37589ab0c0d1eb62f387ac920f22945c148bf89a222fa468cf191706207446848dd8ade064a46ccfbf1f3e3eb42bb48d18862101442148c7907a210a2bbc7810aed22d678b886a90873cb420788428eef192c3038615056607cc4af8776868b2ddc25b8344909f1fc429d48438c7a213a403cec31e5a2e0429d8ecd0c0a238432a8623100d1c6e30b81f285a725147df84c10c7e20fc4258f9f0c9a3eb41694425884a3cb214dc71b09d906a614d81a885e30bc40ec46058c0a210c41e48b192462384421c3af1085213e425884e857b2ddc06582bc914b103c449c63f11aa201e14f88068fef18543fb471b8e362d1a447cf350f062682446c1470e3600c2427c169100d1df67cf877c903b)) (q (ReplayFast.packedGroup 6 0x134411686e10d2a382c224836d147e1584150881d11623f1c574825d07c6022c7628f570c7a38d40b881911e46181415b83e11e2d091e3a08532809b08a45c284d300ee2df42b387fd1702000c574804d1eae19bc2a3837b0d5e2a5414587aa809b3b646fb8d13117e37fc268822d0dc21a545c0800316fa2e14705844900ee0db451f856105422074458825d1d8a216c57482290ace089c464833d1e2e10c471a84d31e5a1fec7e3804d1b46214c3a086c11a520a2c1da87af048e09c479087cb077e197c15b876912e2127c2e98b350e920fe41ab404d9db237dc45f8dff09a208b437086951702000c5be8e0b089201dc1b68a3f04ba3b147668e351b6e2dc40c886550ac20a8440e88b110b63cb402682cf09223f1c198864d0fa63e6c7cf43f98cee34fa19ec0ad096e029c19e87e500421ab40a742299bee2e040018b7d1c16112403b836d1b6e09741fc8da116e208a471a81908453000c5be8b8115d201dc41083f9018e2de442986c101160f8c7ab8da11bee382c224836d04ba3b147668ed9117e37fc268822d0dc21a5451f856105422074458885b1e5a12447d58fc70caa218c167864b0c2a07cc30b84c11f7e257c114840f107e05c4443408b96f22e9427e848f16462b1c04543f99a2637dc5c0800316fa382c224807706da09747628ecd1db222fc6ff84d1045a1b8434a8a3f0ac20a8440e88b11042216c2488fab1f8e38d41fc8da31a520ed432a83e31eae218c167864b0c2a07cc30b84c11f7e3e6c4a243f99702000c5be8e3500ee20846fb8e0b08920db412e8ec51d9a3b6445f8dff09a208b43708695147e1584150881d1162216c79684911f563f1c6db8b710322195402682cf0c9618540f9861709823efc7cd894487c719bc2ee837a866337dc7908f35107e2bdc7a08f430dd6181c4f28330809b38d4523804d1a510db645f8dff1c2638d447b436796f236842cc870680ef293403b4363942a1e5c2e74077970a15fc03b43578e822c745748247176e2a5459683630f6617bc1c887f913ae15040ee4297963a0d3c11982970b4901de0018b7d00ee0c7a09bc0f3142a2284380813685df37dc0b4861f1e823d0c3758f3513ca106c1778f20863f08cc2c1834f052f25f4357407780ee15fc5c2407796fa000c58e80770ace03840bc829680ef000c4338f2d09222e045748fab16fa0f347ab8b1d1a52344c2688df7045a22fc37085611bfe1a54150881d1c16384c2248fc71db207d42d280e107b21cac52f813503f615ac3a4868f147e22c41ab8ed91bee344c45f8dff09a208b437086950892382c7098b7d1a522e045748003163a07d4070872b026a16941ec8a5f03f615ac3a4868f147e1584150881d116236dc2a988671e5a12447d583cd1eae30b47e386e3018e21446d18e350eb20c7c76780770c0a3c8c7cd881086af123c31e8f9b100e212c32586151c6a07cc2e986171d9e1fc43aa84c08607213c79042ef83661fc216ec56904fd0b6e2b380ad096e23245a78513123a1b62169c5690ac613d2145c2271192099c58e84b7015a0b4c1ec83c107a6095414581df10120dec241891485a702b425b83150516255a14bc26715aa16941ec84b7015a038418a80c302e6167445385b9174d0a2e05684c906ad09763fd87fd0e022dd212ccb751d8908462e281d6826f20bc0eb41059f3e1f9a078c64110c6204447482d281cb0bbc16d40af96fe22845678ab880072e14001857f170d000e0018b8480bf344c36d89ba8007000c5bb404d9b6e344c5b884491c1637dc1b34003820a017c76280e50a1e04dc5c0828b04222e245268b83067e12140538baf0782000c00089890afe17fc33288b7004e22241b480370ad200fc24c831909c21b4c0ea400397062df409b810505160844001840f1e5a3c646fb8d13117e37fc268822d0dc21a542248e0b1c2638d447b843102d21584150881d080a18f402f8db7009a0dec32288531b462dc40c88f211e6a292c1678ec501ca12447d58d290df6156c30382b312be3f1c2bf864c809b2e0c02f8ec501ca15ec0828b7d026e0a2c1088003090a2ebc053833f0a1e103c7968f191bee344c45f8dff09a208b437086950892382c7098e3511ee10c40b4856105422074202863d17022e242488ae91f56198c76c8db703be1d3447385dd0eea252c6d182af06d22dc47cd82f303220a7c35684e103aa3c840e181631e6a1644078804d1496126415f82b5128a20d47df85690abe158c2b28d290aee280c1d489971f5a17640578f9e81cb3b6414584491bee344c45f8dff1c16384c71a88f71d9a3b8c5c18b7d026e04141088003081e3cb478c84d1045a1b8434a843102d21584150881d080a18f42488fab170236dc5bc8da10b3205c47e380e50c0e291c790857f059e3cd4159825880bf04dc5c0821107462df4079837b0c8a0a747e38a070cc6041446d84b717060f045268ae9090a2ebc02f826710e230b412e832f15ae27d40708a5f144e1cac51b425d97062df409b810505160844001840f1e5a3c646fb8d13117e37fc268822d0dc21a542248e0b1c2638d447b843102d21584150881d080a18f476c8b791a52368c6db8b710df61fc47908f3514960b3c2878645057e2e045c48491149a2ba47d5817f0e4a12c409a88f30ad617643308759044a1dda12cc95f0c99017e5c083a301e6) (ReplayFast.packedGroup 6 0xc29181891706285458e88a112de20bc2c589b70dd2217c14580f30cb9062618b8567119202b425b857b0afa2fd41e0821f15fa015c21d843f088a0eac1d08b9105920b7a0c3c57d0851056e5c08da316f22dc40d28db710760ffc295806101820b34286415589a6029c1a9411385462e1a062cb87163e1fac56a84ad11f9022e5c38a4d167207e4079805315d2022c1bd80c50e4a2ccc56a40e5970e2ce45268b1d12de217a069cb7d0b0e2e1c5bf85d110a62b3c3a08b77096e03940aa8b8101e602bc5c183c117ea133420c84af0626044c38e80ad094e11fc13884a301a60354582818e82ab2df43a08b7f10a60d1c56785d10b0e2e1c0e08b83142a04cc23a8b1d114216ec0ad865f0626044c0c482330ec6162c419819f02aa30940c3415b96fe2e0c50a8acf0ba222842dd88ed14e6056c2f4840b033e07742c583eb07da293457d87ec83830d2c0728f2d16ee12dc5be874116fe2b3c2e88f570b0e2e1c76184d1081e0f0471a8d29099a382c05689031f5612445db8fc70382080c5958773139e0d6438e81891b6e22fc76d852f11ba01e46fb89dd089237fc2bc89171c2623dc7668483056e195431e8863059e17b4201891907b907065be87410b0e2e1c2578b77078203942668903176e2dfc7e38a4d09223eac70584191a5238d42078853068e2b3c2e88f571d86134413888fb10e221946fb8449045a140c306829913ba15e40c78edb122e0ef476184d11bee08b430689dd1db6245c28182990af22e1c52684911f563cb47ab8b7f142a284478c83f1080a18f40e0836d1d9a120c2f943bd8d4229cc249860b0382248c1b68ecd09063e6c46341c180de1ea43d18a7e831f21944388a4d16fe2ba415c8b750896225445b846d12aa1172072cb7f16fa214c1a38acf0ba2161c5c380e50cf62df43a08587170e13347058e35095e2dfc5bb8d291eae3b0c268840f031e080c32f89cf06260ef46db88bf00a637dc46e8dff00f23b6c3308fc7089227747098fab0af2245c47b849110423b3424182b71e3220f47908676831f2df43a08587170e13347058e35095e2dfc5bb8d290b32214c1a38f571d86344c13888fb08e2022c3308fab0922293459c8821031e19642b58fc71b6e154c7cd81c08cf72e04079805306f60a72072cb7f1706285407246779f36224a330c0ad069612dc18b85230ace2d0c464821e81cb2df42c38b8716fe2e0c0728475163a22844b785bb0b16056c4db865f0cba217a189c37b05390aa629184b906960184060831302f60aa442a465986961ea429587a315822a5a072cb8312de2c7407242a790a62dfc2e882030cb6197c1ac82a68c230acc2f6454d96fe2b3c44a854c87e7312c2d343cb87960fca20cca1d15990a2e20c828a8b172e0c58e858a8be719542f94387870e07ac29445f390c6100c2f94605862e2d0a300c5750bf3218c2f9c2cf0bdb257c32645e793ce0b9c3c981430bb20d0a2e7c3430de116e65c187690d9504161a1810482db05b418045918d52075c15c88bc8b0f15fc5c2420b9e5a103c105441b9a2622fc2f989c11a7e34f441d86ef08350d7e1af8b788aef1824593455b881e23522a0c40f0c7d105e0b28b3e81bb03745c143bf8baa105a1c3c4bd0f06281434180a308821fbc21a43478f721c3c3a088ee83df0e3c0f742a796fe2de45678387068e2254153401d802a00743488bd112c509960cc805081d303a42e941f98ffa261c2d6400783f20ad400340f79db63b0c2828ecd1dc634a46fb8d1301ee099441d84f884cb37dc68984ed1bfe384c7618b7f170209944e884f902860efa082c3b9020914de3e688f688532e041a584b30a5624944118429084e0e8435f42659db6099437880f68a333cd400b89a08a0b37dc69481471bfe384c3e688f687930c2c1e442438972090a1bec4cd0f3e0df2281c22d0ac113f62c986d1004111e633188530d3e0e520f8c47903e2265a273c0650f69136615f8853038d13363fa8869069d041676681691dc6218c4e889c9020907066fb84d1045a22fc3708dff0c02013476d89171e3215841508761080a2e0c00187b109060ed40e044c990da382a263c7291c1510ae2e88b7d10a6281c257847114e610aa09ccb7700ae04e458544c196fa1fd4434877f0c22012c3a5832e8963029c37344839d9a0c8a22ac8b906f50c8e76d8ee306450efe1df8a04888f12e418b88c488670f644b7890286af37dc4cd835713a110365a883ff12ed0fe649b892f13e90d5e3c9814306ad0f8e5128a330cc60be45cd88650bed0f86589895c877f04fc2b542299b6e08a21dac9e712161e4c00b82ad11ed0d9e6db836680bf36dc5bc8da316e2017a082c63f107e212c08243239bee344c4e880f702861d242b5883b06450d5e2ec81b2867b144c185807e866337dc375893f0f9a1f6a15bc92311c21624397422992e21e4c00b81430bb20ab41148976851713ac12a42299a7e34f441d86ef140906462ce885c8007000c5c3857f1709017e4dd85f900bd03c61338b77096e02b42ce8958809b1124136400380062df4495804d16ed01de7968f3501e1013603b804c82e328f400440778afe2e12026cb7d00ee000c5c0817100062084026417184ba2dfa045c05316e901366db804d1b422dc45be807700062de43608853018e3cb41148b8517023b646fb88bf1bfe))))) (q (q (q (ReplayFast.packedGroup 6 0x1fec59a846f110606d4162823d06161cfc3c386af0b8e1ad42aa828b03f90b1605688f4819b2e0476c8003075e236c06d80f3122e0b3449181951f8e1ac46d184b7015a1b1c2828fab0a76216c24883a306f6074c5c18f190af6103c1e0817307161bec0d283ff019a157c4de428b958a2e6a144cb7f170e281c5c189750b1612d43128b1d0cc60a245c1866316fe12d431287fb08de220c50389750b16228406e882d135e1e541bd86af0aaa2b141f1428996be169c47189b11105097642d8172843f25c40b941fd80ca09c4350826710e21e842498139071215a403f41f1970e1ff45bf87fb08de293406e8663140e26044148b3908a227d42e3874d0d6a2c441f18065158a2b84552858d154225a44c941c196ee1984014cb7d00b2198c5bf8587170e2ddc25e81a7140e236c06d80f3032a06245268ae907460dec32282bf09ae00a42b4806d091a21d2014c0ad0782029c43089670d5a053c498802882e73c8c79682e702d205ca0d3cb7f0b0e2e1c5be80590cc62de40638853159e0d1c3a0842a819b12dc2be883b07fe265c4fb81d903fa147428480cc833f043c0848ad682e7291c3038609059e184208ec2c50c7a05a479a829f14720acc0c341138e0211d45ba40d385a60f72054c74b059501662c38b7d00b202a45c18b870fea293459d8ade8153161c5c38b7d00b202a459d83348153161c5c38059015229342488fab16fa1fd408984d101a6368c276856d0ac23b0c5bf8df70dc218bc08e8b811db20ebc31b8e3513ba245c4918869052e3f1c7ab8f1910d60bf208ecec309a2034c6d184ed0ada15846fb86e10c5e37fc5bb84b70b0e2e1c02c80a9167629342488fab07822df43fa811316f23d5c71a89dd0af221a47e3817300b22df44348587170e29343fa811d052e3c6208ec0a900b21ca45bb84b70b0e2e1c59d8a4d069601841c48aab155215ac0698b7903fe3b0c68984d11b4613b42b685611bee1b843178e3513ba15e46ff8113080a047417383c7034a34a20b9cdb716e2055476685b1056e0a5c78c82e71f36210a0aac3c7149a2d4400d831903620c2c3f78aa90bb104767e384911f563d5c17e40a981a62ddc08980a916f103c61198b40815302a42bd84b7078223fc2b384d3015a15f418a815500420c3c4ea859d0d5a013c0ec849902e6059414482c9028a084c278819681bb2c5c565877080b32df42c38b8716fe016406e8b8101e603c41ed85b881e30f042078b770b0e2e1c5bf8b7d0226016400280dd17023f1c76c8ec309a2034c6d184ed0ada1584384862f075e18dc0798db716e21fac7968b791eae38d44ee8917124618f407880a7078202b425b856709a60c543b688c90d5a053c1fe40f19f5612441ed80f11d9a14ec32a8863059e17b42018a150c5a1da443786fd088615a44ea40f19c6a382c46b8e13083634a206ecb7d00b2161c5c38b1f16fe03747618d1309a2034c6d184ed0ada1584384862f16fa38d44ee857900b2044c0028b7707b6161c5c3801f0782103c259834b1b6e2dc458f87eb1c163cb45bc8f5716fe15ec2be833500da2a4c47e8b41165a2cd440782030cb6197c694897b087e08641ac8f1906860ac420282e71d9a18f47e3811d133607c422d40dd97061b2c31687d712fa0f6c34340599d8613440698da309da15b42b087090c5e382c08985871bee11246ff86951c2615e45bb8e3511ee087c08980d31b4613b426887091bee37fc34a84491c16384c5bc8b771c6a23dc7618ecd0b6215b42b0862f0af2238442d80ad1e5a3d5c5be8587170e2dfc0c48fab092203742bd857d16fa161c5c38b7f02262ddc526834b015a12dc29582cd034e018435880f116ee0b3435881a70af615f45be8587170e2dfc0698b790226062452684911f560d2c76184491c16368c2768df71bfe384c71a88f71d9a134438486950b6215b42b0862f0af2238425b8f571f8e067c05382cd0d62069c295819d170e2dfc0c48a4d09223eac05684b71eae3b0c0798ae9086e053c02c817503aa3e6c000886110860dec2b482e715be3c620cfcedb060a3b8c1d081b9070e274441e82fc81e32e0c50a8b1d114220bc078830506920e840dc828715be127c0ba87fb12f62af40eb838d03be014206ecdb716e203746db8b7109223eac27684d10e1237dc6ff86950892382c7098e3511ee3b0c76685b10ada1584317857911c202b47ab8b7d0b0e2dfc1e08fc7033e070476d8ee306ae20f47cd884281bb2e0c78b8a15163a22847e380dd170e2c7452680f303821c041ec8a3481bb3b6c771835701b9087e00186c71eae3eac7618ecd0b6212447e38f9b100d037632a8f2110c63cd416785ed01ba15d20e0cb87163a2934079870101e225f451a419f9d863c641738f9b108503c65c38a4d01e6097438081d7063e0b4c0f4886101e1037641f8f410dd60cc406e8420831f1bec6944189920622b4269831707b2164c12a8b83029e2c7445082da830f3e7c3e984910c99046e0b784168227161c5be811309a2034c6d184ed0ada15847618e35053215ec5be8b791eae161c5c38b7f1c161c244ee857903123eac2488b3901ca046c5c18f191bee10142248dff1c2623dc76682e701160ba47e38edb1dc62ddc0c78061030d063e6db8b7106ae3c847cd88a483132fd40698b7916fa161c5c38b7f018a134c5bb80ad0d8e) (q (ReplayFast.packedGroup 6 0xcba018c031023a2e1a018cb7d170a016c58e8a4d00622e040458029044e08941108b77015a0a5c0fa826710c20644270405b81162e0c1e08f1916fa00c45c0805b149a12cc2488fab1eae13446fb8503045a00a41138ec31c6a0a645bb857f00ee2cec7e3813500de08f41be41359b6e22fc6ff86e113ba15e4202893d16f2368c5b8815505ce0bf203bc08b170600c45c0857f09a237dc2818ec31c6a0a642078f191db6016c2488fab1eae3cb41168e0b00c611244ee8579122e101431e8077117e37fc70988f7076a3b340b48fc70bf2100c1918d2880ef00c45c0802904422ddc037831109c2166a018cb85006215fc5c3403180622df44958031015e2de45be8077000607fc5bf83af1d86344c2688df70a0608b46d184ed0dc218bc76c863700b62ba40798a4d1bfe3eac7ab808b0052089c7058695044a384c48b8923030e0a5c2c187a30ed234a409a817f148901de0188b7d12562dfc7e3805b00623b0c2688df70a0608b40578da309da1b843178dff16f212447d58f57011600a47058695044a112470985791c6a23dc76685b111c207c46db8b711a521bec420857100ee022c014822700622ddc0568221170a0d2c2598a4d163a0f040e040779e2e3c847cd807683e3022c0188029044208945be8a4d163a089c5bb8061015a0a5c0368a9b16d9070603680d310c222ba0c3cec31db2245c2488e0b044a11244dd8e3511ee174c7e38ecd0a76216c1c586550c0100c65c280310afe2e1a018c0290116016c5c18b77096e0f0405680310d1608f4137842c80632dfc5be8fc700b62ba45bb808b015a2e0c2078f2d1e320ebc0c38ed91a2613446fb85031d8600a471a82990c6e101431e800309223eac7ab822d1c16018c0e0822517c2112416689dd118221ac0b485f9080614ec47b8e131bfe13b46d18d2910a600c41a3852d0ad605bc16e8a028383022c5c1840f1e5a3c645bf83af030e3b6476184d11bee140c116800305361b843178637080a18f46ff805b09223eac7ab80291c161a5411284491c2621ac71a88f702d214ec2018fc70bf1061e02d808b16ee12dc5c183c10052061c056868b047a09bc21641879a2613446fb85031d862e0c5be808b00b62dfc71a8299081e3c642488fab1eae3cb41168029044e382c0318225089227742bc84050c7a3f1c0c388bf1bfe384c47b8ecd05ce05a42fc84031336174c694874900be34fc69e86f50ba2214c56786ef068e0f4414e418796fa2e0c0458b8516ee02b40148221069612dc1e082270a5601841668187033a096c2ce831110c206c4134866b14c9061e5bf8b79054e1744429874108461e642fa405b970a022c014805b17020c5c291834b16ee13ac110844680b7022c56e8b7d0052089c2a28b7700b62a3c0c386390005016e0458b77096e2df4014822717060f0447f81c10006149431c80ad127a17ec5bc843d059a09ac18a805b09c107060458b83115a2dda0c3cb7f1142285456e80f3163a22b4219882f1521022e0148b85044e022c2bf83f4823b15fc5c2408b970a15fc5be8b8705462dfc5be811d01162e0208ec029170a3f1c68984d11bee140c7618e35053208b403189dd0af2382c5bf8b7d170e03747ab822716ee07c452680e516722e0c78c8405030e3eac1008edb122e070422b8ad503f2368c58886af09da0d3c6ff887110ca384c69480f70c920ed40ad86fb1e4215044b8855b023908060458b7e830f13446fb85031d8638d414c822d00c627742bc8b7d01ca3c642028b83170e2ce452681f116ee00a41108223170a3f1c7058b7f01ba3d5c11381c11f36022c22b8ad503f2368c76d82010d5e2c4427689171b6e0d3c5b8887110ca179c69480f70c92150437d8f2112e2212c2ad857710c6061a100c2cd055107f65c38a1512de2c744508b65034e196c10041f180522df41138b7f16f207065c38a4d08ae0a720d3cb8707e616b20c4c40f149504762bb811c805300a45c2411d892217e202cc6fb12e100a65be80590b0e00a43318b870fd623f2066c249170d00a602c8b7d0b0e2e1c0148663149a1302014cd291a2613446fb8503045a2ddc0d38b7d00b2198c2c38b8716fe281c7618e0b00c618bc71a89dd0af203340d38b7716fe161c5c38b7d01ba01643318a07097a0d2c0c48ec31a2613446fb8503045a018c31781a716ee38d44ee85791c1634a42c38b8716fa01645bf80291db607047d58491149a3f1c1448b7d16fe01640e08fc709223eac7618d1309a237dc1168063034e2ddc71a89dd00523b6c48b834b0b0e2e1c25e85030c5e15e47058d2903e2103c1e0811d13121e542a6823d1b46056c38c8b8f01ee141437d891904520adc78c825c823b2ddc2c38b7d00b2069c3318b7f170e12f41a58029038207c405683c1081e007c3fe8fc7149a12447d58ec31a2613446fb822d00c638d44ee8edb122e140c31785791c1634a406e8a0706f61abc0ef85c70d6a07f415f885309ae368c0ad80f70a0a1bec76682b70ae2216c08e85690a8e0e1c78c821e823b0afc26b80ad081e3cb40538e350a7a21845a8801707fe07544b889c31f363c8c6db811c85130fd40e986451e5a007c78c82bf10a6103c1e0840509ae368c0ad863d01ee141437d817312e208a400b8387059a00ca0c4cb83096a25d445086250b160a240c480ad149a074c24f83e11232) (ReplayFast.packedGroup 6 0xa4c0dc437d919606e2089c5d102250de679a883f06b10d5e1ab81f28147028c22f435992be193c11b835903e50db67d5834686bf016442588630c96251411b835e86c70d0c5c38b8500522df4517884d16ee23ec19f836286bf0d7c0f9436384062da21afc25d0c2d05b600d85d90a7a15a40b643598c2e124412e43578606185a14dcf1705463cd414d434792be3e6c24888d8868715fc5c24323840a25b403f431596f2011410e81c2840b2e0402b8aa2830b198c500862b0aae1a940c2820483a317741bd8644837b07440de81dc861f218c181c94504b909d60b4861f066209d2005c23900150c062b7800a84d709ac2b742fd84d215ba17cc1530ffd005e3c9801705590ba6796840f054e162410f41898c12156c0c4426f82d2156c2c2826e85bf1ac421b42dd859a1e4c00b87830a5200cc3f081eb16790b6e0b7831b138e089c036429b9e2e0a6a004ca3300110b6676d8f2d1d8a112470588f70f9e3cb441f8af7058b0cc44b542b7889a126214bc86302d2187c198829685671e8c46942a993c2154a153ced91702086410f828995161bc2142ced91702269c14441a985ae05bc0d48284854b12f438c837f0ec901761d683c100ba0ea214ec8f90d4d08a62e789a08427084c474822881d303a44d0429b853a04fc14d42a39db20c0a14ecf17170620fc53a829b9db2247c5c0429791f21a9c79a428b9702147c1cd83928513125454582008503268454586a684df3c644d0418d89320ec40c641bd837a2e0a026c153009907462e58b82837b227c4ef86d8815306f40e880a884d7134414d88be84d3194403386a284c33efc30c425d9f7e2ad2124cecf0b6108de7e386148463248c31142298c36188a111c4050c45087e491863c8433186c31e42138c3618fa100c6030c6107fe3018f2283f3274479141f1857e17a20f3c26703ce139a0f7c97704c1071e1b18b82838313bc5bc41a588f22df20cac2f505b1064644c8b76830f148c0f7417f90a60d1a0b9c1f9170d056e1f08b8682ab003c2cd414f854220720a5c9dd00d6207209ac2a5161205941284121970e2c4459785a8823b0284147810588720a0207bc4c3081e0aca069c9430e6d031635680b7814e1cb2059cbaf07ed02a617c89fb13e902665c3898514aa217a045c2f30795013e44688be806b240c1eb84bd015a13f2018c4d503b100a60188b87044a00a2018c03516722df40188335170900d6018803506be2dfa01acb5316fe00c45c38035009d01be38f8ae9027e045c0fd88250ad2297a027cb8716fa2dfc0278b81006203cc0458b7d170e00c40028029044e2ddc0568a2f096e2dfc0278b8101e6213447d865b05fe2e141d78ed909a222fc2b685611d8638d414c86371eae36dc1e084a700de00c45be8b87109a23ec5178b850782129c2078b77015a12dc694857b0afa3d5c71a85fb087a110c1f282191e322dfc0278b81075e3b6468984d100622df400288bf0ada158476182990c6e10146db8f2d1f36124434680991f8e23742b589dd0aa60412037cfab01a601bc78c88dd080a27744358f9b09223f1c421408b87b616e203bc865172501be1378a5f128101760a2855f13a9013e027857f1709013e027805d00622df45c3896f1575017602e857f170901760188b7d16fe013c3eb8029044e2e1c47e82030cb62ddc05680a905fe0d3c169826710c22174270404f970a15fc02740599e5a103c0b4404f809e2e1c0188a2e809f2e1c018834b170600a45bf8231046e0d7c2bd8b7d109a0f6c062857d066a23ec1e0852f168215a45bb82030296000444a84b3101e02b41ac848104461ab427086c9087e04840a7885d016e0c6425f8b910426071a018cb85006215fc5c34031809e00c40148227044a074a027cb7d00b221a40278b8116fe03cc01880dd0cc6236c0018a070052089c418834f0e961e7c3c8832f13ea289c2a28b7f034e0de42048ac50be2117452e8a630b4901660188b7f009e2e0446d8b7d0116198c5038029044e2ddc25b8b83081e3cb478c83af1db23b0c68984d11bee140c11681951b4613b4370862f0c6e101431e8dff00062de40ff8fc701e60f0470586390d2a08945f08449015a0b347098fab1c6a23dc2488ae91a5214ec02d81730ad2293c1c5827f036605bc0f18b5b0349013e0188029044e013c11289750b05013e0378edb1d8638d42248df716fa00c43318029044e168c4298da309da37fc03b8a4d044a13047058e1311ee3b347718b7f170a088411185a11f8e022c5bb80ad09223eac5c1840f1e5a3c642688503053208b437089dd0af2101431e8b79109203741e0801f00b215a459a8b2d10c2029432486ad0b3a13843bd89d100ba013c0b981d912e206cc5b88db70a560b34059811a80b338d42248df71a262df401886630052089c2d188531b4613b46ff8077149a08942608e0b1c2623dc5bf8fc709223eac0458b83081e3cb478c84d10a063b0c14c822d0dc227742bc84050c7a2de4424806f1db603745c28b770602069c58889ed121e34a407b864902b601640b9407781162ddc4568b8280df00c45be866316fe2ddc5c18a07011600a411388db032a0f045bc85a3109222b457482270fb202b45bf80f311b603745c28a07044a088c110805b0ad22cd459688c310c20d841c286ad0b3a13841df85d680b7293418081a7091a))) (q (q (ReplayFast.packedGroup 6 0x293419f892b0b5e2e0c2718485014e02cc489802102360154556880b083901565c2802916f2143c33f8b83090a152c35984d5016500165be805f00522e1419f80e9078212144898b77059a029442980050d62089c2d14005814a2df402f800500aa3c6471a84491c1637dc08f86cd11ee1344116806313ba03a42078f2d1eae2ddc31c8fab170a00a419f8491078212144898343170e214c28182a10bc6271402e8f9b1096192c11b81f30c2e09744a2886302d20b9c7628acf0ba203740308baf015a12dc1668a4d16162a343508a1112022ba43a085a301e609c41bd886510e21e6445b83f10be211b202ecf190c723eac1a184311f360d7a02ac0a500be2df45c2813309a22df402f80051bee140c11680631c6a27740a78ed906862e1c074802916ee2e1419f83c1090a244c05284710af618e47d580ad059a103c2be84491c1612447ab8f2d163a0b6c08986cd11ee28fc087805500ba03fc1c340559f36212c325823703e6185c12e894510c605a424a80551025047e5be80a510a60d0c5c380e900522ddc02f8639059a2e1419f83c1090a244c08986b1044e168a089cd131a5201bc296804e821f3b6451f82a6814b2e1401480e916ee0d0c5c3805f0c7212dc1668485078229345bc867f021e007c29580610a1a110404a80a50ede07d41138ae905bd043e2688b7d00be00146fb822d00c6140c71a89dd054211247058da309da1b3447b85e3005203a45bb86391f560d0c2488f571db228fc174810f005213445be805f000a37dc11680630a0638d44ee82a10892382c6d184ed0d9a23dc2f180e91db228fc1748b850cfe2ddc2bd86391f560d0c5c380ad059a0f04207857d149a12447ab8f2d163a0b6c18c89d512320b4c2af897d12f61fec1c38f9b1096192c11b81f30c2e09744a2886302d212543788258821f3c642188f9b00b2212c431864b128a09840f9825d0c2d01565be8853015a017c31c84b7059a0d0c5c38a4d142a1c042e884750ee62b240be81c505721aa40eb859100aa2a2453e8929124228b434189b881d32df402f8343170e2e0c58e8a4d170a00a45bb82cd096e02b416d80e90216043c3fd8bb715220c7c27a806d0cfe0f6452780e103b2078c44d40e980be2ddc31c8fab16fa001424882cd06862e1c5c18b1d015a0b6c5c2802901d204cc33f89491e5a3c5c0898ec51c6a13446fb822d00c627742248e0b1b4613b436688f705ce05a428182a10af227147ab8863059e192c7cd894504c207cc12e861681d338d468984d116fa017c0028df7045a018c4ee8343170e044c7628ed9122e140c150857916ee18e47d582cd17062c7405682db15d23c5c2248e0b09223d5c7968f9b1a5203a43a0811f044e0b740dc89e7009e088c366884b11ee192c3788237134207cc79a86170c820c3a074cd291f3638d468984d116fa017c0028df7045a018c4ee8ed9122e140c15085790c723eac78b84491c163d5c1a18f2d170a00a46d1867f0a0a252417386f1054e05a44258863068e20fc14d80e91e69017e5c2802906862e1c5be805f0fea21a419f813717060f04242891308462de42878729167629345bb84b7015a0d8c00188a90d6622b4345841d047a24e45208435062a085418c413796fa2e1c3fa8b3b170a04dc52d8ade826f2df45c387f50d8625f44bd823a823f08cc509411397062c7409b405f9c6a344c45f8db704d6064c4ee844909a201e47058f5716fa0d0c5c38f2d00523e6c2488a4d071a16245bb8113081e0d8c379801f115a37dc7d586cd11ee178c02f8f19138a212c325814310a61d043a28d29046e07cc30b825d128a218c0b489e705ce092476285d301e60c4c3a4811f112a278457c87d082872ddc1c68113115a3eac2488f9b1eae103c7968e35117e134403c8db704d6064c4ee84491c160d8c6fb86cd11ee178c02f8f19138a212c3258029068616245bc8da316e208dc0f9861704ba2514431816913ce063c124405f9c6a344c45f84d100f236dc135819313ba11247058b7702260d8c6fb86cd11ee178c1c688ad1f5600a400f8343170e103c2c48a4d09223e6c7ab8f2d163a050c762857305d2212c325823703e6185c12e894510c605a424a88f90ba634a402f874915a627820a1cb7d06862e1c01480ad170a0cfc38080f3146a0dec3b482d303d221840d5411386862e1c5268b83163a0e145698b7d176e1d0442983a11e2e2ddc1c684b31f363d5c2578113062e10cc2b3849f0b062a1411387df112e1dcc0eb817703be05e4462411386862e1c5be8bb710a6044c7628d290e8238d468988bf09a201e46db826b032627742248e0b1bee1b3447b85e309222ba47968fab052e154c0a1856a870b00a45c28b77071a2de401a8fab1b6e368c5b88e35117e134403c826b032627742248e0b074237dc36688f70bc60d0c5c38b83163a3c5c5be80ad096629342488f9b1eae3cb414b8ec5142a1c0445080f3105e28d41bd8b7507b20c7c16981e90e32099c430859d070a1b9214bc2e70446212c325823703e6185c12e829712890e861a18b8301e32df41ed80f0871b0d0c5be800307b60d8c5c180f196fa2e1c3f580f0828714e449c81fa802f1e4c0a180170dd90e260aa8a2d138609521c3c529075204bc51041b99a7e34f437a852d0dde1c7c3dc870f155620940dc85da86ff22dc01385fe8373) (ReplayFast.packedGroup 6 0x17a062c0a51b6e368c5b88b79000a3b6c71a826b117e2ddc01a83631bee1b844ee8e0b0d9a112447b8a3f06862e1c5268b81005222b405684bd0b120ee424a8f19134e25d40d9891916a20f7404a40b79b6e368c5b88b791e5a00d420780051db600a45c085891c6a09ac45f8b7706c637dc03586370dc2277470586cd089223dc51f821f06862e1c5268491115a3e6c059ca3f1f56103c5c38f2d128a097430b81f3046e192c1678169003e0ee424a8f19134e2c740d98b5102d9017e02f853c812b007c1e08b87003605b43bd8319012a1dba052cdb71b462dc45bc8f2d006a103c0028edb00522e042c48e3504d622fc5bb83631bee01ac31b86e113ba382c366844911ee28fc10f8491068622b47d58f571f36212c325823700a2218c0b48495031e269a01acb8316fa24ac5c28029170600145c0803516fa04cc5bc8b77097a01842958349066e25b455782cd0a1a016e05682cd033213845a6817504c900d65c18343170e293402d8559006901e678b8274806b2e0c1a18b8700b625d45008b1d149a2ddc0148b85000a2e0419b80ad16fa198c53c885f0ff6089c2b48b35006a2b4c42987410d82061437b86ab0a6606940bb87df04ce0a4c395889700ba28d41c787bd0b8a1d440ee87790bb500d679680051db600a45c08589117e134471a80790c6e3c5c6db826b032627741a18b8700b628bc2248e0b1bee1b3447b83b904463e6c5bc8b831b462dc4177829f163a29344ba8b7d10be2cb459a856914f21ff43fd866316ee02b45008491170a00d47d5864b046e014403788a116620374484846f13ea06d45cd83ef10ca09c4357873f11e901be78b8edb1d8a1bc44d08f3514960b1451c405d815a2e0425e832280b72e0c1a18b87149a016c2cf8b7c80b73d5c7cd8db704d622fc78b8029000a2e042c48edb1e5a134470581931c6a01e44ee8637089201746fb86cd11ee0ee4111884b00de3d5c02d805d1f363cb40028edb00522e042c48d13117e134471a80790c6e3c5c6db826b032627742248e0b1bee1b3447b83b90446212c1a18b87170634a45be8bb70e82214c5268b1d15a6166424885d105562854567856b0aa606cc4d389a11e6a187c4318781046e01440e381c10cbe1da2037c44911ee3d5c2488f9b1e2e00a40028b810b123b6c1a18f2d1d8a1bc44d08f350c3e218c3c0823700a207cc6d0861716e2097416c877c80bb0d0c0788b8280b711240028edb00522e042c488bf09a238d403c86371b6e09ac0c989dd1c163d5c5c1834309223e6c78b8b771e5a2e145bc8da3006a2dc47d5805b17060d0c078405b9bee1b3447b83b905de088c14f88630c962514130805180522ddc5c28005170200d47d58f9b128a12441a1825d0e3500b627188028047103c796849500b2218c16789a106f100867cd8356800b2df41a18b87000a0084066898b13121fd44cf4021805a2ddc00283430042008c31c856900b5008e0168b77059a02b44e3816f138601445c18005170a12dc1e080a7142e030c0ec8023002211f42c04023804609e202dcb7d10a62e1c52681d113120dfa02ac0ad097a0cf2028c02d16ee18e41a18b8716fa0014331802108e2214c50089750a8e074c33786c102aa246459a82270ffa270c2c786ab01a6250c12a872b13ea297c49d83e8805b2df4010885306862e1c0028a2f149a2e1401480030e8207445c48645066e2ddc2998989116e19bc1d186650bfe089c25e8267170622b40138569034a00b419e828d05ae00ac1dd846b06dd00860108b77059a01545c18b85005219fc5bc848503322ebc02d82270d622d8418c81d902ea0324028405b805200845bb8b7900aa2e1433f850f06862e1c0028a4d00ba135402d405d970612141e080b3063211644ea405b857e2df433185a280ab2e1401480210cfe0d0c5c3800512ea074c48c822707122dda010c029170a0d0c5c38005145e000c19b8b7d17122de4287866316ee00840148b8506862e1c0028a2f00062ddc01a833716fa2e24574850f0cc628044ba81d30cde2c741fc8919044e1fec3fe837b16ea07ec4a186af0bde1dd453e8105023a0a3416b84ab055e11940de89d480432e0c242857b003e008411387fb0ffa250c02e8ac30932015426b82b500be15942af873d055e0dc42ea82f715de1d344a5405586862e1c5be800500ba1ff43fd8b8300aa2df41a18b870ffa1fec1e08005145e000c5c280290a1e15a457d8a5f054a03cc3c3405586862e1c0148b85000a28bc001803515d2280c4a18b83078201bc00f857b090a12cc19b850f149a2df43318ac30eca02cc0ec85650abe138c0f58a21025e04c4323885f03ba17544c4832f0bc21af2010c029170612145c28343170e0014517800316f200d45be8b8915d2143c52686630b460afc05284d70442008400082f310c215a4342819f00b627c435785ef01e60152052cb7d06862e1c00286630b462e0c05383c100522e14517800316f200d42598b8915d2143c05280f300b615a443089670d5a136c05b40a580522e0c24283c106862e1c0028a2f000612cc5c283370a1e2934561876508b202ca02fc8610f1e05ac010405d8ffa1fec1d18b7480ab12941044021814e2e140628028800b00145be802110a60d0c5c38714804300a402f8b7716f206645c2867f015a12dc0028b7d06862e1c3fa823f1676)) (q (ReplayFast.packedGroup 6 0x2e1c3fa8b3b12ea069a09ec8690fea2cec09e8b85000a0d3c3a5874d06ca15fc0d3413d970a056459d87f50286059409e824a82872de43a088690fea012c0a182031619056652681590afe2e120accb3b0a91050e0a18b850fea2cec2bf878502ab19744c581a682872e143fa8b3b02aa050c59d87f50a9605643a08b7902ca092a0acc7f50f0a050c04b8b3b0a9621a42d58bb515b60cbc391816705850556002857f11d5050e3fa8b3b025a06043c285af1312262c19788010d5e1f8a09eca4d0a9500d60a38db70b3200d2026cdf700ce08b432886e11b6e2de46d085991446013209dc7410e9e1f2205acb790a1e011c0df40519d863b647968f1710d6088c425864b046e07cc30b825d128a218c29b805080ab2de415d8b7f008e143c333808700aa070a04fc09f016904e604b82c10aa2093a098c0050d061fb445c86af16f2214c098413796fa04dc5c3800516720cd45c241378afe2e12099c029170a0cdc0028a3112861dd42f786f9073e0aba098cb79000a04bc3f687b911720842097c621000904b62bf8b84823b269c08e411f877212ec4f3411d892a25cc1004113843e1cc410c40a59b6e0292082c673103500e6082803907b22df45d88b84820b2e0c1e0803881e31eb43b540e980b2014201ccb8516fe00e45be857f170e2aec5718b7680a31bc4796805080732e145c18039170628bc5bf849b14da2dda06ec9a7053a25cc4d04083843a020a069c16b0f1d03265c18f1913420622028c051022e0252062cf2d02d2187c375893f1e6a1dec11440b78a36149c1c18381122102ce056812c814b2de46d088a2808704a402140959e5a3c5c5c181690c3e14644d6405f81860a52021c043073a24d202dc49104b90156175881480a33c5c17386f1008b3c5c5c181690c3e223c247403594460be2019c71906221b5a016c523062e0832011cf2d081e1452010cb7f170625d41a6846f02b1007e46a86890c8100160148343170e00145c0803500422df43fa802316ee00d41a18b8700522df40108b3b0fea0f145c280051702007c2958337155e12f44b6892b149a152c1fb850f033a07dc0b284d90c8a1bcc367886880472de4429886d0de6080c2d14021800a2e040148b8516ee12f419b801f004600841668b57171e08f4295896d155e2df442986450e82089c29980330f520aca011c00500522e045bb801f097a2e1419b8b8f06222de42958aaf12da0184166805b0a1900865bb80ad003e0b340028b8100522e1425e8337060a0e6c1cc8b8f062200d437981ab0afa15ec06a817511961384143401f806a103c5bb8029000a2e042c48edb06862e1c7968db7117e09ac5be88ad1f5638d41b18df70dc201ac2488a4d13ba18dc00f8b3b0fea21a449580cd0a960d3c78c87410e961d344e28da3065e2dc47ab8485175e2d543bd82f90772016443182cf0c9608dc0f9861704ba3e6c4a2401f800a3b6c0148b810b1238d46db826b117e2ddc01a83631bee01ac31b86e113ba12441a188ad1f56103c7968e0b08921b3447b8a3f043e008401a8b7716fa01143a080230a66099c3318853015a00145c08b85003e2dcc09c8818803f2ddc01a836300a2007c5be8343170e00d401480450e82008c29988710cc6214c0028edb1c6a36dc13588bf06c637dc37089dd1c161b3422488f7147e29345c085890772125478c86f114022c743608ec50d562b3c4508a76803f01640028b81003e082c1a18b8700522df40228741004614cc13388530c8a089c69485991c6a344c45f8df71c161b3422488f7149a36dc2c48edb00aa12642b485471e32268437889a71d8a06cc0bf83210aa615ac016824c80a32df45bb803506c601141a18b8700521d04011853304ce214c32282271a523cb420780051db62e042c48e351a2636dc13588bf1bee01ac31b86e113ba382c366844911ee28fc10f8a4d09222e1445684bd003e15ec7cd80b30aa634fc69e83ff13c204ec09e8055155215a42b2855f079d00861b385d3134e125402c802116fa0d0c5c3803516ee00a40228741004614cc438826710a619141138663149a00145c08b85115a02b425e8337140225d436086ab1232144c02e8aeb047a0e3c54e40219e32268410582cf0c9608dc0104023868601146948b7d0e82214c7968035081e001476d80291702162471a8d131b6e09ac45f8b7706c637dc03586370dc2277470586cd089223dc51f821f115a3eac0568f570de6007c3a28203044e128c0118035000a2e0400f8f5706862e1c0228d290b323cb42078edb0052162471a8d131b6e09ac45f8b7706c637dc03586370dc2277470586cd089223dc51f821f149a12444568fab1f36212c325823700a2218c0b483b9092a3c644d38b1d15a60aa40d940239b420d9c2e989a7092a016443182d500460d6478c883f1e6a07e446f840d11da01fc4cc8918808b38d445f8b77006a0d8c6fb8e0b0d9a112447b8343170e00a46db8b85000a2e0419b85891db62de46d1850f16e2029405b80c500b2082c1e08485014e15ec02f8b51040a0e7402281b30a4e0dcc4d386ad1342070c78c821712ea2464407405f806a00145c080b7018a016400f8029090a082c0528db71b462dc45bc8e35117e2ddc1b18df71c161b3422488f706862e1c52688ad015a162476d8095093206cc4d389a11e3225d40e98919044e) (ReplayFast.packedGroup 6 0x2e0429186048023099c0154003815a035c25b8003019615fc5c382bb0022004c5c184890782025c5d080b101a626244c0898b13e61abc05f85a3150e1264133886901262e9c05981d9025601b405d40d38afe035c54940bb81960aec2448097174212dc2be83c1019e1ab4056895713aa138421f803b097e214c04340b19706025c15d80ad170e2c9418c86dd03b200dc05f40338e820e52009c003019e004435682bb01962e1c23d8975152604243fa87fb0ffa004c0588b87096e000c067801112ea2aec549810900261ff43fd82bb015a032c237865300661c0452c87a7170216a436b873f0ad2058c21788c30a26094c232890917420ada019cb8712ea12dc00180cf00222aec54981090026194c3fe87fb057602b41bd86710d5e077c0ea816304a602ec079803281771264410891901860f042e389090b2e11344c18b8081632dfc287848b008e23340588b7f008e143c0848b87021a296457785a9170215a436b84ab051a034a058c37b03be075440b881500fa02c40ae85430f1d004e5d680028023000c5c3847b07a600444ba8a9301ea026c04b8013175a000a009c4a9119e02ec41089191185004600983d30006033c15d80ad096e032c5c38b830912025c5d08115170600440008981131627cc11586af093203dc3f589ff08722a6208aca93164a0c6436e82f107f503d64ba800100060aec065847b0ff61ff4592837b0ce21abc07a82bb015a12dc065848917420c6436e81d905da0c1c2a1887e81eb03d45d0848b16fe2dd401940f592ea000c25b80f512ea0f4c0018b9d060e27f423785c30b16220c12f89b3036103d60ec86dd175a114c36c4033857a2e02009c3d30026000400180cf015a12dc0658b87044e00cc5c38975021100ce5c1806d021226044c589ed13e6144c01986af047a02ec5c085fd04f62ba41ae40d7800615fc5c384e301962c7c2f28b1d17060aec24483c104962d5406b80f48213089c1128a9281ef094c2678163063227dc0ea80bb1111036e15d819d09aa28ea047c1ab158100de0c28b86800700a40028137067e15fc5c38a4d167226040018b7d01ca0fd442f8b83044e138c242889d006e023c295819d0a1e036c17183550cd207640b78a6516ed023e5bb852b067e12e4060830500c20b341ce850c806f15fc5c38a4d000a2ce44c08b7d10be138c0728b83026e0fd41138b21113a00a424280030a1e0cfc5c0873b01b60dec0008665006e0da401f808f000a15fc07283c11705023e31981d916ee05bc16680ad1699000e5be8137000615fc5c3800500520fd43fd87fd01ca2e0c07b84d30116023c41484b116ed023e09b8003005200142bf80e5170603dc04584d307ea089c5c38b39130229342d484e3090a143c19f82e306aa1264126808f0d5a07543688b7681ef00142bf80e5170604dc1fa8227170e2ce44c08a4d0b52138c44e8b17005212143fe87fb0cc60024001850f067e03dc08680df11720b8c1aa8531004e1fb424c815681ef00142bf80e5170604dc1fa8227170e2ce44c08a4d0b52138c44e8029090a1ff409a8003067e0dec39d86af16ee03dc25c82bf09ae14c416b8b990d6903de2bf8b87000a0fd41bd813701ca1ff43578b39130229342d48b1709c600a45c18485044e198c00480030a1e0cfc0a481370006195c50382e300520cfc2878a0117060d54002857f07ea089c4f4845109c622740ec81ed13d6198c5c38b39149a04bc09f81410ad604dc0018657140e0b8c014833f0a1e28045c1835503d607643bd8005022a118c09a810b0212198c3a6813316ee12e46fb8d1309a208b445f86e10ac23b1431785891db618dc1568f1913d600246db8a4d167204f470586cd1c6a09c413688f710ca34a417386f10d8a1d242ca89a10fda174c46a823d11be16cc064860900ca0b3c3a18da301ee15fc1b6412f825e177c0de414984e221940a6889d11c6052417183550a62286c20a414d93ea28941f889bf0fd904d609b800300520cfc002838f0a46149c5be80090cc615fc23e846908ee11cc2bd850109fe20ac4108b8707ea05340d781e51716061c5c18b39044e1ff4097837b0d5e11445bb81eb0e76138c58b80a702fa198c004813482fb09c40e0886502fa077c014850f0baa171c2558333038505f635e817d0f421b1454f41c382ba075209ac2bf109204d42988a0708de1ad44fa8065144a0cac1f8823d0fd907064f5814902f906be09b80030a462df400280e517060fd41138b8713022ce452685a909c6227458b8029090a15ec3fe87fb0cc60024293850f067e043406f88b906aa14c40c680270fda055e15f824d124e124c04d8406829b04dc001852316fa00140728b8307ea089c5c38981167229342d484e3113a00a4242857b0cc6149c287833f029a2e1c00283f50ffa1fec33180df148620a20a6c3550a62063415f824d0136055c0a689eb037a22e401381ae837b1ff43fd837b0b7e1af20dccb7f066e1d7a04ac059012906d65bf8b81075e3b647618f2d122e087c118840f116906ae2958af281af1dbc06b8374831f2c445c3418993022e1a0c2c98108a106060598b76803b2e1c2d485a5044e15a459d801c802f37dc00b417f826e000a00bc9a1002e03720bbc68f077105660ac8b8682eb2e1c4c587fd0b5905b64f3863b09760a220a5c6e10295056659d8b968287)))) (q (q (q (ReplayFast.packedGroup 6 0x79216fc2a915750b76154882085b70aa454942d985522a3a16ac2a908222e1a0e8c2a903a10b4e15488ea838f0aa40e342cb85521f520e2c2a903890b1e154855883870aa40e1418b8552062a0e0c2a9038106f615481bc84370aa410d41b1855206c20d7c2a9035d0b16154859e85870aa42c142c185522c6a15bc2a90a8d0ad6154849e85670aa43d240f5855203d20c6c2a903190626154818882fb0aa40be416f855205ba158c2a90651057e154815e855f0aa442b415d855205720c7c2a9031d055e1548156829b0aa40a6426f855221ca111c2a90b5d072e15485a8835b0aa42d24199855204d20a9c2a90cd900fe69482a9026e37dc5c2800516ee20845c181cb1a7e34f441d83ff0dea1bbc341803f0552072c37a8d3f16ee34f43778683170a00a419f81371bee055c00282fb04261b34328808f03321fb201fcb791b42190c2cc86cd02a6382c51187291b6e00fc5be8b81018204f40ec4199855200a45bb8199000a20845c18b85067e029c0d642138552055c00282fb1c162df419481730eb6267a0e5c2a9026e37dc68984f3009e368c3668e0b16fa214c0e8403f8552055c00282fb083d00ee01d803f0051068e1098284814b2e0476d80a483372de442985f4816b2de415d80b482ef0e2c0d140a596fe3b140cd404d9db637dc6db800b1e5a013405282a10ec2088c3e68176821b3b645c08b7f1d860ebc378826e81b72de433480da8087072c0ec404180ae010c02087c080b71df44a3805b021900b60168b80803f007c2ad8b82855315fc5c24035806a2de2134cdb704d234a2153c229064a1dcc3d18422854b1dcc21140179bee0be400b41bf9e5a25240b4412990e604ba022cf2d00b20112041c07b00fa06fa020c0410252020a14bc22311d21652144cf9b10c609ae14f80fa835738d46fb824b028e34a207dcfab1f36124407d40f99e5a3b6421880e9044603e20c1cb850afe2e140c18b7d02de0cd20c1cb7d007204dc5c28b7705122e0c152815d07b229b4250826b030619b414b884517020cd441583db035615a43a982b906c2297c18442a596fa0a245c18bb117090a5e5be828917061d343a582ca84df1254137429380063d5a144cb7d052619b4144820311f90a265bb8137170a29bc0018288852b2df401c83db044a19c2149c57f17090a265bc8289043615fc5c2428996ee2e14101813701ae29ba142cf191706103c2ca425f9b422432125ce0b0e6507265c0839d1395036639e854f1611030e5bf8b8305ea03640e44077815a12dc0614075908e01d403b8270846f16f42e28a6b0eb907ce185824b0d0a144a0e7cb790576058c40641cd8e3e2aac3888702833f097c41040f9909603e207dc64b01f503e632580f881f70c0c08640f9861e0432058c0fb01f202c2054c1cd039e02a2088c1110ac6067c5c3412d825a28bc5c3410d83e6043411b406f807201ba05bc0b716ed09fe572800481b7036c5bc427b8afe13345c34247848e2df2089c113054d01b62b1806d170d09e609689ff170d09be137805884eb04b428b8b86829305245c5426b856200e2132c039110a2e1a0c2c18508ad09863098b868437086c5c3411d823a0a1206ec0dd0545097e2bf8b8484b31b8403583a6806b368401a41f384b207ca01cc039026d097609b8df709a208b212cc10d0c2d02fe05f8b86827b04f45c3415582aa2e1a05dc0bb170d093e59d8b868147028c5c3424d8b162e1a125c3c9170d08fe3ab8b8680a7014c5c34233905e2e1a115cbb7170d08a62308b86844b0e8c5c3421f96622e1a10ec339170d086627b8b86842f18d45c341fb83f62e1a10aca03170d084629f8b8684131e245c342058e762e1a100c78d170d07e65718b8683ef2bbc5c341ed90722e1a0f2c535170d07763808b8683a31c545c341c788b22e1a0e2c629170d070e4418b868317062c5c341c18fbe2e1a0dec795170d06c63b48b86835f1a745c341ab965a2e1a0c6c989170d061652c8b86830725f45c3417d93162e1a0b7cb35170d057e3fe8b8682bb25d45c34157949a2e1a0a6cb17170d052652d8b86826b1fec5c3409191920b94056849903b2024441a41338fba10e2097cb870ffa25f4549412b8ca234a201ec33f091600f4092c255125904560728004821b15fc5c24101800a2ce45be8a4d16f21d044298247072a1ea43cc87a3152e171422a40f79c6a00d469440d1949a031c3fe8130817f36840a38df71b6e288c0a98b790d1e132405240bb96fa1fd4434804a816706345bf406581762dda024c99d0305008608080d700062de4086847b0afa2df42bf80bf044e1ff43fd894316ee032c25b82cd01660d145a486270d62019408a802101ee1d1c104869700922dfc0688baf0a0e142c4ba837d093d02fe2bf81d3020229342bf810d16fa04040018b7901ae1adc05f86b1051a05bc5bb80ad04fe15a4342817513122b2205fc57f134a2e0c1e0848908e62ddc05680bf05ca049451087b6822b2ddc06582e503210436080857f16fa1fd40018b791676069c4c4898b0d5220da080c57f170d00862458489004103fe5c382ff10f503de11387f506f61ac40ec866f07462e0c5bf8489175d03d61bd8b8681270a3c36e809308a6057a06bc66316f9034e30482c6802f1bc400b40bb82521efa001cb7d000502c608080ff0681000e0018b768027) (ReplayFast.packedGroup 6 0x9c053800703be21dc2bd857d00c200a4242833f02f601c428780c30166137c01f833a80e32de442982030f32171201ac17f011622bc269817916f2214c251827280632ddc25b8b8500520cfc0308b77022a2e0c2428157000a0a541088173014e001c595847f0b46119c06a82bf16f221dc28784d30b3a065404582f302fe01c433f8030804f055c0028295056205cc181899e801f001400782b110d20d3c0ab829502e60c0c357400f805204545c18b85000e2e040458b770972148c186827700c2121419f8157000a0a540538499011e2ddc5c28029000e0c3413b8137093215f408a8b83090a018419f8b8109722cac0458523000a003c269817904422de43c7803f10a61d0426e855d0b660e4c0138399048615ec25180370c1e1f842718034811f22bc27282d3044e00fa030c11507822e0a01fcb7709d22bc201ac161032e02e4128402796ee041c0818b4c800f00140cf8b830782009c0028007033e3d5c45d82ff16fa01840af8e35026e37dc12e876700c6112401f826d0542382c14a8ae9042a07342b580350bc6055c78c8209045234a4689808f000a0a540ab800711761fb40cf8b8305fe2df45c28029067e009c5bb84850afa15ec7ab8061044e38d409b8df704ba1d9c0318449007e09b41508e0b15d208540e6856b006a178c55682090e563c646948d1300a63b1417382850512007c14e85d30e9213e43d182cd1b42368c28780c30236080c0598b6b16560a1c2128168811f1dcc5ba8ec505ce0a14144801f053a174c3a484f90f46080c6d14027800a001c45d8b7d00c2057c5748157052a062410280270439018609b8df704ba1d9c002800711760bfc0318449007e09b415080350bc6067c1778f57011e0a140638e35089201840608005052a001c5748215039a15ac0ab88bb05fe382c1048d29026e37dc68987490f461e741a740c18ba60302030c005000e22ec17f8e0b052a2ba410a81cd0ad600d409b8449007e0974031826d033e3c646948df702ae344c02780c900c20b9a064c005052a055c00388bb0fda2a945538029033e2e0c2428f19170a0cfc00f89a10782244c4ad85a302e22e6a063c863059e03ea060c005000e0a5401a8157045223e4762805302e62dd2047c005000e22ec17f8e0b052a2ba410a81cd0ad600d409b8449007e0974031826d033e3c646948df702ae344c0b682e7049201867628e3500a6174c3a484f9054e368a027c2810492047c00f4035889200fc71a88f6800f045478c8edb030e38d415480dd026e37dc12e8007117e1b844ee83b9003e269c0148b810b12096451f81a3170a00d41498288806b2df45bc822b022a3c6476d81871a52001c09b8df71c6a00d406e8da110a6074470585991b6e055c002829502e6031c09884491a26050409f856b03de097445f86e113ba0ee44d38029170216240648259147e068c00f82cf01f5001e5be81151e3238d40c38b77170212e401485891db63eac5c2833f1a5200fc09b8df702ae001414a825d1a26023c32c80c10a5601840e484010fda0ab45548aad11ee27844d380dd009e1b8412c89dd147e0ee40d1801f0af615f40b98007000a0a543cf879d05a9001e13d834f059a03445c2857d0af62ddc030852b022a2e0c09b8029069e0b34113811b0a1a001c06c40d1844e034408080c703d63d5c10781d90352218c18d8207059e3cd441f830484072df442987410bed061e0c38aa9155615ac5bb8b8109722e14014833f1a5204dc6fb8157000a0a546898e35040600a408a8b83090a061c554859916f22ebc2ec4203841a36dc32c80c10a56072415685d304262ddc0308b850a562df469481371bee344c42987410bee080c13d82cd1c16090427c850d1b41084e6d1821309f108365be8e351a5204dc6fb8157000a344c2a982a5060606ca0c3cb81170a00a419f8d2916ee04dc6fb8157000a0a5468987ed047a22cc45c808f1b6e38d40c382a500361f1c0f5844905ae174c1068749098e22aa0c3c005116608f45c08b8500520cfc5bb8157030d0a9671a8b7d1a5204dc6fb8d130aa60edc0d98da3038a0ac443482a4830f27842b58397030e08320d1c49503450aa601f844911ed019e031822d00ce34a2153c2a9054d04a61548128825f0aa4097429585520bea0f6c2a903d90456154811483bb0aa40ee413585520a52080c2a902022e1a068c2a9026a03445c340bf855202fa0f9c2a903e504f6154813c803b0aa400e4175855205d201bc2a9006d0566154815882870aa40a14307855200da0aac2a902a903fe15480fe81770aa405d424f8552093a028c2a900a1028e15480a2860b0aa41a341218552048204cc2a90131069e15481a6849b0aa412641fd855207f2066c2a90199039615480e482e70aa40b9415b8552056a040c2a90101009e1548026847f0aa411f40538552014a181c2a90eb508ce154823285ff0aa43458b8684570aa41154229855208a2112c2a90449087e154821e843b0aa410e42f9855224145c3421985520862178c2a908a1085e154821685df0aa41fa42ed85520f320a4c2a9029107ee15481fa842b0aa410a421185520842132c2a904c90826154820883a70aa40e9420585520812100c2a904010616154818485d70aa458a8b8685d30aa442f42e3855221ea0fcc2a903f10986154826083ef0aa40fb41e58552)) (q (ReplayFast.packedGroup 6 0xa842f180111db61bc45bf8b810b12068c7cd84950092011414f8f2d14461d041138b8500260102000c00502a600fc5bc8b77056200240088b7f17022e14006801f01ea00043a08227012e126c0078007051a13140b58679057e035c2514049800a00245bf8b770022012424d8199003e0acc0af80ff004a0862024c2dd1705004606b815f0332250c00f82b3002228c44fa8199003e0acc0af82c1024200fc054800516f21d0442986991416091c2fa887107210046002800916fe122c026800500922ddc25b8b89007e2de43a083c100ee032c12381a500220a34404404d800a007c07a815f05820664159856905d2199410c40498332007c159815f128603d43e18b82808b025408b8044803f00fc5bc819902be19cc00f8b811286207a00fc673007e2de40cc815f003e250c40f401f80122dfc2c4867302a60ac422480211b6e37dc11c80631c1600fc5bc8da1045e1484366826d0b322ddc69480bf1d8a15cc03482a10bc6288c3a082271f362e1476d86f1092a068c00f8f2d01d2004c14f804101f6082c01a88df03fd007e0c4867303be00245bf8153007e00845bc859916ee0ac42248d29017e36dc6d08a230e82089c5c28013003e055c17182dd005a138c0134013800a12f419b8523061a159c18b8827002601741d9828b020e024416882c90dba113c24b4009807e2de402b803f16f2012400488a1056e2a140e040099706055c0af819908de2ddc3a08217115a20a41718121001219cc2e4814d0e26013202bcb81044a041407a4049807e2de4567815f033211bc3a08157009219c407a85c900ae05740e189fd11420adc0ad821f0376246c0db807480af06640248671004200fc5bc80f510363b6c0af846f0b92055c6db82b100d2054c6fb823900c611247058da1045e1484366826d0542166469480bf0bc61d045c18f1907720a1402b81890e260b8c0908009029a013202bcf9b00b20a7c01a80fb01ba082a026c391033501260108153007e2de42cc82b1089234a405f8db71bee08e40318e0b1b4208bc29086cd04da3e6c44a81bd044a037c0248edb17063c641dc804d00b20a7c07d820b006a0372024c2b71502070200fcb83004236dc158806902a637dc11c80630892382c01f8b791b4208bc29086cd04da0a8476285791e2e029414b8f9b0826007c14f826f00820c1c796404196fe2e042c480fb1c6a01ba01fc003170900de0df8288806b2de42cc8df71c6a097c0d94031970a0a4c06b821b16f100b6002849b000d008e105802300b500860028ab7000a2e140108b80805301641444027800a2e0c24d8097063a009c17987c5001d001e0038db7170200d46d0822f16f216645a3856f170a2df419b85891db63e6c0ab803105ae00dc0ae82df05da0b7415a82c71bee3cb42b48e0b00c638d412f80f7005a09644ee81b3147e047411880291e2e01e406e829f1e6a03ec525806f05561f2a01bc0051702009401a803105ae2de45c28b7d04561d045c1803705660bac18c81b910a601042e485f4806f2e040128036805302b425e87410a260c2c014803e806f00145c1809702ae2df401a8b790e8212f4056831d043219d401b82e90ad2144c1858029007f198c4298270806300140038b8517020cdc36e803f000a36dc6d0822f16f216645a383010ade2e145be86dd00620ac4031844902a637dc70586cd04da0a843b0822701420a3c09386eb03d6055c7cd87411db6057416e82b504de3cb42b48ad31c6a097c07b8a2101260a0c3c786f7036628fc0898f171d8a029446f872b03ce037407480d3048a09aa01fc441170500d60018b848063055c1768441170500960028b81170a00345be8157004e00940c4827505ba0bc45c184e305e600c43e2800e8063055c5c28b81001a009c01282dd17060bd4179800505ca0a545c08b85001a0cdc5be84bd015a003c51081cf03b20b5c3a0866300ae214c195832d04e2109c4024027844e138417682f31705009600280ad170212f45c2800d16fa009c01282f505e60b940078a21039e07643a0866300ae214c1d28270804b009c0568b81097a055c17b8007170a2df45c1815d02b60bb415a826f12322ecc0018b790e820094014c00504ce202402b8ab0804f00140ab82f7000e2e145be828d004e2e045c2800d000a2e045c28b7d027a0bcc14680ad097a0bdc19b800f039e05ac0b08265050e1e3c243888b0272099c0148005012e0a345be8267020e03f426580ab03aa07a40e7816b02c209843a0878f090e09c42b484e303160ba2014c55f07be0f9c3dd8029016e10d2014c00517020a3405684bd10460e6c1ad8039027200a416882c9028a1cf42a7855f013e0c9a014c00512c9009e5c1815d02b60ad4163826f123204cc3c7807b00fa04ec05a802582de2e0c0ae81c115a61ce402486f6801b0014012800c801f00140ea83c30119001e5c08ab7000b2df40078157000a0a545c2817302e2001c0c480030cc600dc0a48205128604845bc814d03ee02a4429874114d20e4411b400796ee009c0038005006206141138035022a009c5c28029067e01845bb8b83090a089c0008007097222bc59584d302f22de44298741094609ca01ac6c702fd00c60138b8500520cfc0308b77022a2e0c2428157000a0a540b9800f000e1abc0188227033203d43b98b75006a2e1408a8b8316ee) (ReplayFast.packedGroup 6 0x46c3e5816910d6125478b86f109120f04016402f803a0014012802916f206740ab8151019e0d4c4508a7114ee059c2888ad10b82076a016c24b14da1c9a015c01d004a055c4508525150a2b4453b4029803a02bc007400b801e00745be80530015009e007801d01ca00345bf81dd001e0014012801d16fa07943a080e5001a08ac09482b903ae2ddc2f7881b0b6e127406581ed141a0b6c15a8833035d0096137801d800200145c28b83003a29bc5bb40238022003c0038009134e0a8c027886302ee016a00ec00501962dda009cb7d049e0ac40d3400d800a00040108b8304de122c0ab801316f2143c0238bad003a00140108b83001a2a1415a81f916ed007653882350b2629b45bb401396fa00845c182d9001a004c31c8b768027112400b8005002a2df40088007001200845c182d91c16187400f8e3513ba053c7cd800d1e2e3cb46db826904960ee414b884b0026001454282b503f22dda009c1c111422eb4762803501d20a6c009400d96fa00140078ae900422e0c067848b025209bc0ab8023001a2c043a5874d0e8204ec35781b116f2059c5e688b703ba225c0e5850f008e29c42e681fb00aa2a0c0f5801d01e100360008b7d000a008c0108b8305b209bc2458b77019612dc0f68a6d021224642bd857d004e164c0068024804f005c2248005000e002400a8b7d09162ddc0108b83019607b401182d91c16187400f8e3513ba053c2488fab1e2e36840d5800d1d8a3e6c07c4025800a2ddc24580cb0576011c466850f067e2e741b580b3005e010c3c74023800e112400b8011001200145be802117060b64705861d003e38d44ee814f04de3c5c796848b04ce04645bb8d29019612dc05681ed0056042448c827d00fe078c49f8651138a092c1dc816905110086000800509160f045368b768033003c00c822e803f005c033401b801e34a40a38019815e368a00bcdf7002b001c0c14011800e3b62007cb81000f2df4003400d801e08fa003cb85000a00045bb800704ce0044000800501962c34101822b001900465bc80cb161a00440a9884d07b6005a008c001000a2ddc0658011161a2e0c137800705762eb40ab8019044206840b1801b013603bc0f6823f0029006e002873516ee2ee425c82bd098a094c0ec82570616017c21783d9089a1b6200cc001000a00245bb8351000e2ee425c827f057638d469482cd0ca236dc17e8df70dc2277403580cf01962c3478b8b8306960af412a81250dae1bfc0778861058a3b0c131824b0af20b9c2678297006d005e2f5800d8cbe2e0c0d8800c802300040028b7701962c34008800704ce2e0c13782af002a228450a823f049a08cc00786af136e026200ac00506962ddc0038267057a00543a08203069e06640064015800a2dfc24580cb16f21f2415d8b5d008e059446681d880230014580800704ce0d3c0cc8011000200145bb80cb161900465c182af001a128c101869b0d260be45bc400f800a1a4c33e85f6801b00145c1826f0cfa1a044a64007800200145bb80cb000e2e0c5868b84801703cc07a81fc800f00141378b770196048c25c82bd170a055c1a580ad10ba06045d3800b0162039c07680e301d607a42be81ed0af60b2c5d881ad025e2464262822703b20a0c18582911196191c00386df16e9002e000800516ee032c056812501da2e9a004cf57000300045be40079702146c0444003800a005400c80da8003003c0008003049e050c0d38b8302fa063435780090002000c12781a702fa00840c68007021608ea004c155001a0aca001c003170600040e940038002002c0078b8500060022005c1d3001e00846db800b006a000c5c2400b96ee3c6400780211b6e37dc11c80630016001c00b82a10492178c0b6801b050a004400082ee80233e6c456805900220a8c14f8022803700041778f2d081e00444e28028802f38d44ee401180022e14149803316f1003e0038135170a086c0018b78801b001412781c505c2152c2da400796ee007c0008b8105de12f401080ad001e004428982791b6e37dc11c806302ae07cc34280a30ef6063408886af03ea05340c7800701ae012c095800d10ca21c432440118002001c5c0823d062206f4013801101ae287a008cb81005a009400d8021003e36dc095825b0ade064c1bb8eef001b000400881d31e32003c177840f1e5a3b6c0108db7003e01a40068ec30c5e18dc4e28e0b17023e6c5c28e3513ba245c4f3805905120a7c149803101f62de412f8017041500b60658004804f00140008b850e821d2c3a686af16f20acc0f083510dae0b6c2708200804b001400082ef015a055c0078b81097a07cc1728a2103b2019200fc0cd031a055c12781750d5e198c05d401390c6016a008cb81001e000417788ac801b035c00280010022004c0238b850a1e0aec096815703a62e04006800f005a009c0438083038e038435c401380021d041ca401180022de43a08394800f035c002800716ee003c5bf849b0002009410c82da800f00145c28b7f17022ddc0068011001e00e404b849b00020f640c4817d031a021435781f102ae001c262802703aa071c1888718802300040e9400f8002074c5c1400980422de42cc84491a5202fa000c0d70002054c1588449004236dc6fb823900c6382c01f8b791b4208bc29086cd04da16645bb8d29017e0024762857300d2))) (q (q (ReplayFast.packedGroup 4 0x2df4079800e80430024425401f8012218a00dc3af001d006650a801c8027032c0024003803a03940018b7f0019000e00b8449000a00745be800f000e039406784910056382c30e8e35003e27740a7801903ba000c07a81df10ee004c00e80e50019004e0038009003a3eac7cd81b50512008400d4003802e112400280070012007407280cf092200ac705861d1c6a007c4ee814f00323e6c001802900262dda001cb790006011c01d81b510ee0a247d5801b0043004400b800700123b0c48b8f2d1c16092c366810d00a1000e00c84fb0892007400280250012004400b800705860f6400c8a53044603940368b79033a0aec6d180cf1e5a00ac705861d1c6a007c4ee814f0006027411a84d500e625245428021001e00740128b7d000a0064529822316f2067411a8073150604a40ee81df0da900860ea80bd1186349c0a3824b147e043c14481bf07723c5c086802080572df400e801914a6093c1588ade803300645bf801d01ca0032009c005000200740fc8013007a24644e14019803a0064072800c8033001400e8b77019600640f680ed032100660078b7d004a002400e80070022005c002800100522de40a8819d1b460ebc7618e35003208b42b082990c6e03940ab80811e5a0ba400f80cf13ba0d4c48b81b500560a240178aad1556) (ReplayFast.packedGroup 2 0x440624005800a008c00f8f350012005419840098012016a013c003004d001e001802716f1001600383d4800300045378004802f005c1254035800e06d2012cb7d004a0562019c007002e052a00ec0e500390026004883e8063001c435402f804a08ca016c017047100ae00e8bad000900a600b86e0801f)) (q (ReplayFast.packedGroup 1 0x9c6d18a230ca200b45bb80071c6a00cc01489dd0056004c7cd8b7f1d86006c005800f00323cb401a800100423c5c0178031058200947058017000a) (ReplayFast.packedGroup 0 0x2e14000801d001900060018db71a52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004a0000000000000800060000000080000100880000004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004a0000000000000800060000000080000100880000004a0000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004a0000000000000800060000000080000100880000004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 87, 91, 100, 123, 157, 158, 175, 229, 231, 234, 250] 0x40004a0000000000000800060000000080000100880000004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j7.mp hpred)

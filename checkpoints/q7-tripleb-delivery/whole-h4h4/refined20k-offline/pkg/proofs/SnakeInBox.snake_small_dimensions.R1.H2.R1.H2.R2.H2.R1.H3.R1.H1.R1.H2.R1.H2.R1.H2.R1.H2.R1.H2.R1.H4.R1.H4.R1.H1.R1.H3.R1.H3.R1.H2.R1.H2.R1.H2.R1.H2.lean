import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c2344678c9)) (.fork (leaf 0x1b61742d84b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1de3b4758ab)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xced96242)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21a433829) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ba36c6a8d3)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe7dc838e)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021842e821) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbe16c2784b)) (.fork (leaf 0x14227c4c821) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x114a27)) (.fork (leaf 0x10a177) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xdcdb224a)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1bc3582f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbfd782ee)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x10e18d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf75e725a)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1742d81d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x7e0dc17827)) (.fork (leaf 0x1b62ec4d893) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e23b4728cd)) (.fork (leaf 0xf21dc39837) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd5da4346)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2023846e8d9)) (.fork (leaf 0x1d61ec35863) (leaf 0x12263d272))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb6d66234)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15226444809) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x12b826)) (leaf 0x38c3986b0ce19031c43046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba36c6989b)) (.fork (leaf 0xd219c31827) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf61cc3585b) (leaf 0x148689510))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61d439853) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xc758723e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x73066)) (.fork (leaf 0x1a224446889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12f8ae)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233464851)) (.fork (leaf 0xf616c2581b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xee15c1b817)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf21d439835) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xd259d338)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d61b435863) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb2d5e2ba)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14622c41803) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12a824)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee35c69857)) (.fork (leaf 0xe61ac31843) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xee1cc33863)) (.fork (leaf 0x1141a1) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdfdb824c)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de39c53867)) (.fork (leaf 0x1021c434851) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xc357f2fc)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x85)) (.fork (leaf 0x11218f) (leaf 0x14b866))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfb5ef25c)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b635c69893)) (.fork (leaf 0xfe17c2d857) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xea1cc1a833)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd9dac248)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xbbd702de)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1161f7)) (.fork (leaf 0x15626c45883) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x12c8a8)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x398370680ce18823026) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ca2b452825) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021f43d86d) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0xe5dc4250)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23a472869)) (.fork (leaf 0x1e61dc39853) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xcad8e240)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2644a893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1005f93f0)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(inc h 15 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e234467891)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x131832))) (.fork (.fork (leaf 0xea0d419825) (leaf 0xba1540e815)) (.fork (leaf 0x1422644b889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x140850))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd0d9a244)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xb0d5a2b2)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2022043e871) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe9dcc252)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3544a855)) (.fork (leaf 0xd619c31843) (leaf 0x110619268))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822844f821) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023c4778b1)) (.fork (leaf 0x1021e42c839) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x12689c)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11e80c)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19e27c4788b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xf95eb25a)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 20 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xee1cc33857) (leaf 0x13e675282))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd7da8248)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb8d6a236)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x13623445883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf15db256)) (leaf 0x1151c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ce19c31827) (leaf 0x11562326a))) (.fork (.fork (leaf 0x108139) (leaf 0x1da394568a5)) (.fork (leaf 0x1ca29451825) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe45c124e)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf61dc39833) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x120810)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2402803004003004)) (.fork (leaf 0x1a625c49883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xff5f725e)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1e234466851)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf616c1d81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ea1d439835) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd45a1246)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x116a2b)) (.fork (leaf 0x1d61b43582b) (leaf 0x139842))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb4d62234)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x18628c41803) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xeddd4254)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c64859)) (.fork (leaf 0x107163) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023f44087d)) (.fork (leaf 0x16629c51883) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfe1ec3983b) (leaf 0x144858))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12781e)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13065927a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x11f80e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x5602c)) (.fork (leaf 0x16224447889) (leaf 0x160eba572))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfc5f13e0)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e636c698c3)) (.fork (leaf 0xbe15c2781f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xdbdb024a)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de3a4738c7)) (.fork (leaf 0xe21bc2782f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbdd742e6)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2b44688b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xf55e3258)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21a433849) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe6dc638a)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1d239454869)) (.fork (leaf 0x1e61ec39833) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x109145) (leaf 0x121892)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12222408809)) (.fork (leaf 0x16e27c4c897) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1025fd260)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 15 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a233c64851)) (.fork (leaf 0x1b617c2d853) (leaf 0x103e00260))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0xde13c1780f)) (.fork (leaf 0x16e27c4b817) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13866927e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x122814)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1d21a433849) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1be36c6b8d3)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2022043f861) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1298a2)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba35462855)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1a233c2884f)) (.fork (leaf 0x1c22844f891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021e43a869) (leaf 0x1438d6))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xdd5b324a)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d239c63867)) (.fork (leaf 0xde19c2782f) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc0d7a2f2)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x13e2444788b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xf85e925a)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b635469893)) (.fork (leaf 0xc21742a81d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x620bc1682b)) (.fork (leaf 0x14227c4d897) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da394668ad)) (.fork (leaf 0xf21dc2b837) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd214424809) (leaf 0x124818)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x2023846c8d1)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb7d68236)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1922a444809) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf05d9256)) (leaf 0x1111c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ce1bc33863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf61cc2d83b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe3dc024e)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1d239c728a9)) (.fork (leaf 0xf61dc39863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc7d8830e)) (leaf 0x3642e85b0b416628849032))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x2102202402803004)) (.fork (leaf 0x1a228448889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xfedf625e)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 6 6 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c234466851)) (.fork (leaf 0x1b616c2581b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfa1d439835) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x123816)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11a804)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14624c41803) (leaf 0x1478de))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xecdd2254)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee35c63857)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023c440871)) (.fork (leaf 0x16629451883) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc698b3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x146685286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe05b9370)) (leaf 0x10f1bd)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x10210418821) (leaf 0xc4581300)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x87)) (.fork (leaf 0x12223c46889) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfbdf025c)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 13 6 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e635c698c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xee1cc1b833)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12589a)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21bc3582f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbcd722e2)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15a2444688b) (leaf 0x159eac556))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xf45e1258)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x10f1a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe65c5388)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23a472869)) (.fork (leaf 0x1e61ec39863) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x105145) (leaf 0xcbd9031e)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x14620c11803)) (.fork (leaf 0x13e2644b893) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1308b0)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 19 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1b61ec2d853) (leaf 0x105603262))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722644a889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd1d9c244)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be36c6789f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb1d5c2b6)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1f23dc798b7)) (.fork (leaf 0x20220430841) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xeadce252)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be3646b857)) (.fork (leaf 0xe619c31843) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x20238440861)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x2023c4748d1)) (.fork (leaf 0xfa1ec3986b) (leaf 0x145683286))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xdf5b724c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de39c638a7)) (.fork (leaf 0x108a0f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc2d7e23c)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023f460881)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x12e8ac)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0xc217c2b84f) (leaf 0x133836))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x720dc1a833)) (.fork (leaf 0x1be27c4781f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e23bc758cf)) (.fork (leaf 0xee1cc2b837) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd8daa248)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xe21b43582d) (leaf 0x125643274))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb9d6c236)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1111f7)) (.fork (leaf 0x13623c45883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf25dd256)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13683c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x10617b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x128820)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e23a4728c9)) (.fork (leaf 0xee1cc31853) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xc9d8c240)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xffdf825e)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1742d855) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7a0d416825)) (.fork (leaf 0x17627c4d81b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfa1d42a835) (leaf 0x13be704de))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd55a3246)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023846f8d1)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb5d64234)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15224444809) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xee5d53a8)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be3746d8d3)) (.fork (leaf 0xee1a433863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3345688d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfe1ec3583b) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc658523e)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x5b036)) (.fork (leaf 0x14224446889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfcdf23e2)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1e636c69853)) (.fork (leaf 0xfe17c2b81f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbe15c27847)) (.fork (leaf 0x1822844f899) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x10d1ef)) (.fork (leaf 0x106a0b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xdc5b124a)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de3a473867)) (.fork (leaf 0xde1ac3384f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11d88a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x110a1f)) (.fork (leaf 0x19a2b44680d) (leaf 0x14a864))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x12d82a)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d21c434867) (leaf 0x13783e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ea3946a8c5)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe75c738c)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x10e1e9)) (.fork (leaf 0x1e61cc31833) (leaf 0x13766727e))) (.fork (.fork (leaf 0xae12423843) (leaf 0xcdd94242)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x15222414809)) (.fork (leaf 0x16e27c4b893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x102dfe260)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e2344678c9)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x720d419825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de3b47586b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xcf597242)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1d21e434867) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3cc6a8d3)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14685c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x129822)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea35469855)) (.fork (leaf 0x1021842c851) (leaf 0x134838))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822844f891) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1161ef)) (.fork (leaf 0x1021e43b839) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d239c638a7)) (.fork (leaf 0xde1ac2782f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc05792f0)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x11518d) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xf7de825a)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xde19c17827)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf21dc33857) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd65a5348)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x2023846e8a1)) (.fork (leaf 0xd618c2582b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x11b806)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19226444809) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12b8a6)) (leaf 0x38c3986b0c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba36c6985b)) (.fork (leaf 0xd219c23827) (leaf 0x114621440))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16a2b4528a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf61cc3583b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe35bf37c)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61d439833) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xc758730c)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x79072)) (.fork (leaf 0x16228448889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xfe5f525e)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c234466891)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x4207c0e81b)) (.fork (leaf 0x17627c4d893) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfa1d439855) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd2d9e33a)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61b43584b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb355f2bc)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x18622c41803) (leaf 0x14785e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12a8a4)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be35c63857)) (.fork (leaf 0xe61ac31823) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xf61cc35863)) (.fork (leaf 0x15629451883) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1ec3583b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe05b924c)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1021c434831) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc3d802fe)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x7)) (.fork (leaf 0x11518f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfb5ef3dc)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 13 6 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b635c69853)) (.fork (leaf 0xbe16c2b81f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de3ac738cf)) (.fork (leaf 0xee19c2b837) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12581a)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x10a16d) (leaf 0x126645274))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbc5712e0)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x159eac292))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xf3de0258)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021f43a86d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x104151) (leaf 0xe65c5250)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1e61dc39833) (leaf 0x13f84e))) (.fork (.fork (leaf 0x103145) (leaf 0xcb58f240)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x130830)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233c48851)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0xea1541a815)) (.fork (leaf 0x1722644b889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1408d0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd159b244)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x104169) (leaf 0x138840))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb155b2b4)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x20220438861) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xea5cd252)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xd619c31823) (leaf 0x110619430))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c22844f821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023c4768d1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x144e82502))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xdedb624c)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11e88c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023fc60881)) (.fork (leaf 0x19e27c4780f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x12e82c)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e635469893)) (.fork (leaf 0xc217c2d857) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1622b41882d)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23bc758e7)) (.fork (leaf 0xee1cc33837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd85a9248)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb956b236)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x15623445883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf1ddc256)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x115623444))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x104a07) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe45c1380)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x120890)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x640a813024043084)) (.fork (leaf 0x16626c49883) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xff5f73ec)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 14 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233448851)) (.fork (leaf 0xc21742d81d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3ac728cd)) (.fork (leaf 0xf21d42a835) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd4da2246)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023846f8dd)) (.fork (leaf 0x1d61bc35863) (leaf 0x1398c2))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xb5563234)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13224444809) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xee5d5254)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xde1a433863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023fc4087f)) (.fork (leaf 0x1662ac51883) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3cc698b3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe25bd24e)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61d439863) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x11f88e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x5702e)) (.fork (leaf 0x1a224447889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfcdf225c)) (leaf 0x1de37c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1e636c69893)) (.fork (leaf 0x1be17c2b84f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x20230440841)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xdbdb035e)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1bc35867) (leaf 0x128649276))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x10ea1b)) (.fork (leaf 0x19a2b44888d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xf5de4258)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe21a433829) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da394668c5)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe75c7250)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1e61cc31853) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xcd593242)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1322240c809)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1025fd3f8)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c234467891)) (.fork (leaf 0x1b617c2d84b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x7a0d40e815)) (.fork (leaf 0x13225c4a889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x122894)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1d21a433829) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x2022043e879) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe95cb252)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3746a855)) (.fork (leaf 0xe61ac33863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb215c2a853)) (.fork (leaf 0x14227c48821) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023c4778d1)) (.fork (leaf 0x1021e434859) (leaf 0x144681286))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xdd5b3364)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc157b2f4)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023fc778df)) (.fork (leaf 0x19e27c4888f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xf8dea25a)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b635469853)) (.fork (leaf 0xfa1742a81d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x7e0ec1782b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3946686d)) (.fork (leaf 0xfe1dc39857) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd216424809) (leaf 0x124898)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x13a844))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb8569236)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee39c5b877)) (.fork (leaf 0x11e23445883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf0dda256)) (leaf 0x1131c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be36c6985b)) (.fork (leaf 0x1ce1dc33863) (leaf 0x114e22442))) (.fork (.fork (leaf 0x104139) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe3dc037e)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d239c72869)) (.fork (leaf 0xf61dc39853) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc8589310)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x610a212422843084)) (.fork (leaf 0x1a22c448889) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xfedf63ea)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 14 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 6 7 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e234466891)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17627c4d88b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e23b4758cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa212423809) (leaf 0x123896)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1d61b43584b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb4561234)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x18624c41803) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xb215429845) (leaf 0xed5d3254)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c6a859)) (.fork (leaf 0x105163) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023e440879)) (.fork (leaf 0x15629c51883) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x146685508))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe0dba24c)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xee1d439863) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc4d82302)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x4e01c)) (.fork (leaf 0x14224447889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfbdf03de)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e635c69893)) (.fork (leaf 0xfe17c2b84f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xf61cc1d833)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdb5af24a)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xe21bc3384f) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19a2444688b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf4de2258)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x17e2ec5b8b3)) (leaf 0x1131a5))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021fc3d877) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe6dc6250)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d239464869)) (.fork (leaf 0x1e61ec39853) (leaf 0x13666527e))) (.fork (.fork (leaf 0x107145) (leaf 0x121812)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x18620c21803)) (.fork (leaf 0x16e2644b893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x101dfc260)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(bitC h 17 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1b616c2981b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722844c889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf21d439855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xd1d9c336)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61b435863) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb255d2b8)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x12622c41803) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xeb5cf252)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee35c698c7)) (.fork (leaf 0xe619c31823) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xde1ac33863)) (.fork (leaf 0x1101a1) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfa1ec3983b) (leaf 0x145683504))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xdf5b736c)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de39c63867)) (.fork (leaf 0x1021c436869) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc357f23c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x5)) (.fork (leaf 0x10d18f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xfadee25c)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e23bc738cf)) (.fork (leaf 0xfe1dc33857) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd95ab248)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1b43582d) (leaf 0x125643484))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xba56d236)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x112a23)) (.fork (leaf 0x15623c45883) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12c828)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021f43d875) (leaf 0x14585a))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1288a0)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1e61dc39863) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xca58d240)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2644a893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xffdf83ee)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xba16c2a81d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x15a29416825)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da3ac668ad)) (.fork (leaf 0xf21dc39857) (leaf 0x141852))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd5da4246)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023846f8a1)) (.fork (leaf 0xf61ac3184b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb6565234)) (leaf 0x1622b4558a5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x19224444809) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xeedd63aa)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be3746d85b)) (.fork (leaf 0xd219c31847) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e634c59873)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x148689288))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe2dbe37a)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61d439863) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc6d8623e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x6704e)) (.fork (leaf 0x16224446889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12f82e)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1ba35469855)) (.fork (leaf 0x10aa13) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xee19c2b847)) (.fork (leaf 0x1c22844f899) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1121ef)) (.fork (leaf 0x108177) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xdc5b1360)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xde1ac3382f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbf57723a)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12d8aa)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21a433849) (leaf 0x1378be))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de39c678c7)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1021fc3b83f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe7dc8250)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1101e9)) (.fork (leaf 0x1e61cc29833) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xce12423843) (leaf 0xce595242)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x19222424809)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x102dfe3fa)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14fe0da89da8a7b002449c8993139114ee39384d48a6f1fb453f87f08a4b275c04482a301d913563fe87f70639134e4ee852b012e08f2268c105020e0c6a267c52d0a0112ee28084b787220e3c18b44b58fde277a259c387070a0c5a258ce651ce90ec61d88ca489530ec4651449d8762328224cc3b1193d124e1d88c9c86830d045dd448f86822ee2246c341176d122e1a08bb489130d045d9414d829a2eb2233c14d1755118e0a68ba888bb05345d34459829a2e921a6c34d171d115e1a68b8c88ab0d345c5444b869a2e22221c34d170d11061c98b2e883b0e4c596441187262caa207c393165110361038b0c86e70dcc57e440b86e62bea1bfc37f15dd0e561bf8aec86972b7c1ca834b15a110161ca8acc87f727543d043f393a219ca1f7c9d50b990f1e4e885be85e3273c1784135939e04d2050c9d301410e361c68316878b277c25e83c3861a0d421e0c6430c8a27ba1dfc78511c622ba1dec78511c61ed2053c0a7062d0ed665b8cb9061f1e7c18789de876332640008c9a873f1c3438787110e260c74409881713dd0e5e0d889da829f274c0a5814e870724cc4ed805313bd0dc603f807686df2c140458b06813f181404f89dc869b2e0c1918b84829b2e845d1814b93b6052c0a689dd0d0227821a4cb91143e2e4a1a3cbbd177e0d160c289da86832ebc1938bb081eb03d45ac400b80162da45ac834500160d3c1c98b6906822c7c5978b4100162dac5a48b52868b2ccc50b8b3486832d6458a8a0f162d002e1cb834707262cc41a78b2307062c4c1b98b0306e20d141a4834d06de0d040058e731ce22a4a005c00b15410d061a08aae86df0dbc55c434d869a2b1a1a4c34915ad0d161a28ae686e30dc457a434787260d3c103837306fe2d145a38b35165e2c7c5908b17161e2bf4577839f06960d1c5678ad115962afc1048abc873f2b7c3138ada872f2d245ab4395872a2aec18f8abc872b0d1c55f4393964a0c94593434f840e0e0c588420787260e541a7834b068e2b845718adb159e2b445658abf040e2af21cac37f15e10e4e1b98afe87070e0c1bf837115e50e0e1b98b0086ff2ba40018aea86e72bdc1908af886e30d141a78ae4868b0d241a28ad486930d341a48ac4869b0dbc1a68ab686df0dbc1b88e711cde2a421b8c00b153d0dbe1a08aac869f0d141a58ad2868b0d241a28ac286930d341a48ab4869b0d341a78e6f1cda2a3a1a7c00b15390d361a08aaa86970d141a38ac0868b0d241a28ab286930d241a58e6d1cd62a321a5c00b15350d261a08aa8868f0d145588347069239a47338a888693002c54b434786822a921a2c345068e39ac7348a8a868f002c54c4345954e0d064e98aa28017273c54a40098012296c005433f80122964005433d8012295c005433b801229540054339801229340054007801228ec0054005800a27fc0034327800a27f40034325800a27ec0034003800a27e40034001800227dc0014323800227d40014321800227cc001431f800227c4001431d93aa27444f5431b93a6273c4f4431993a227544f34317939e274c4f243158016273400443118016272c00442f7938a002a17ac9c100150ba64df800a85cf26dc00542e5936a002a171c9b300150b864a5800a85bf251c00542dd928a002a16dc8a500150b66451800a85af228400542d5913e002a169c7b3000d0b463d88006859f1ebc00342cd8f5a001a159c7ab000d0ac63bb8002855b1dbc00542a98eda002a142c76b00150a06346800684ff1a24003427d8d0e001a139c65b000509c632b800284ab183c003423f8c1a001a11dc60b000d08d630480068467181c00342318bd6000a117c5e9000508b62f280068457178c00342298bc2001a113c5dd000d08962ed80068447176400342218bae001a108c5d5000d083e2d88002841b16bc001420b8b56000a104c5a90005081e2d38002840b001c2d2800483df001c2d18004834b001c2d08004832f001c2cf8004832b001c2ce80048327001c2cd8004831f000c2cc8000831b000c2ca800082cb000c2c9800082c7000c2c8800082c3000c2c7800082bf15e4004415d8a9200220adc547001105662a1800882af134c0044155864e00120a9c3250009051e191800482830c84002413b863e0012096c31d000904ae18d8004824f0c640024125862e0012091c315000904861748000823f0b9c000411585c60002087c2e10001040616f800081ff0b4c00440fb859e002207bc2cd001102ee0b280048173058c00240b782c2001205ac15f000902ce0ae80048163056c00240af82b20012056c157000902ae0aa80048153054c00240a7824a0002052c1230001023e09080008103047c000407581760012039c0b9000901c605b800480df02d4002406d81660012034c0b10009019e057800480cb02b4002406381560012030c0a90009017e037800080bb01b4000405b80d2001202cc0670009015e0328004808b018c002404180be001201fc05d000900f602d800480770164002403380ae0012017c02f000100b60168000805700ac000402980520002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1df63f589de8aeb0cfc2ba40ed81da275a308c3250c2114f6445853c8143027c05042eb80020baa29bc53713bd1dde3f989de8eeb1fc44ef47738fda277a3b7c3230251111619c84448d1f0c9c3474755864201da073c0e713ad03c607889d681d303a44eb40eb81d6275a077c0ef13ad00c618f8030836f06dc4ed4329800a0ca2236c46d13c111d623a89e088e711cc4f0447188e227820b3c32702cd06ce0d989da8347068c4ec46b1833a2762035c00300d506660cc89d88d5f067c4ec41a18342276232ec3230cb9090612089dc8487090c4ee4245848a27721a9c35313bd17b635789d88b7b1ac44ec4583867e270a1adc35b13bd0d461a889de801300244e4447f864217b223cc0090b05115623c847f13d90dfe4928519115500e601c85bd13b1031e22a80c716ee2de45b78b6d1692275c0868b5916ba2d341bf84119666187c59a40c788222d643aa89d716922d341bf8b33018e2cd20cdc19b13b11db61968333062d1dae4f0853313c205241a7476993b605fc0a183968ecf277c44687f08abb00242ae85828e171c2c56e441188222d8237ac6f51c711d9637a8e368eab10445b1436f86de2c220dac1b516311d4e70989351c291c56621871518891cfe6ac88571ab51ce63e387c5124a276401c89d68e6f0cbc435473198fe0b0463e472f98a2314c6218c45186e28e4617472d9a121ffc685472b813e026c380c70113b91ca618684748e4f05242394721923a242a372c4d50dca0c7206cc0d90aca0a620dcc1b913b51c76261816f09551c5e2dc87be8ce31a4c34c83188b8326ec2e042c185821d944ee4625854a0a3a2d9c20103fe0c5a20ec6030c5d10364ec8133055e066a1abc35713bd0e4e34d869d06310d3e2628684869b0c7c2d94133826619c44ec434993ba19f43878704868320944108318840f0f8c1ef89ec829b34241b68d0a81eb21b4540886880170d2438b8341029a0dcc5cf834d083a10340058207069e0e4c5bf8b6d17022ccc5a480f516662db458280db13ad03d65868b2101ea2cd45b78625162d03d65978b1d165a2d0c5a980f516c910362068b3d16922d4220ecb49083a2d4c5b3800b17011c5e1a38bc886932f745ed871717960d245e6471786e62e6c233848f08af0d1c5e3437388ae1c5c2088b6706e610745aa471796fa10445b08b5916f62dbc50d8b6c88230dcc5a48b5086ff0d2c59c43738696103459f434b88221c5c38e837306fe1c2c1a5471d86de2c2a38bc1b516351c2e3858ad90b962b6a385c9df13b62b6c02a8ad88dff322c0038c8c8dfb33140028cc68df7364c21d8d948df3382c4938e088deb38d428c8e328de3395419f8e56888339740048e5e883b10345a18441036a0d3c58f440d883a1bc41b7840c8de306d458e43b599720ed44f08313196d08f611e89dc8dd304fc0df81b8808f276c0e180470a7d098e6218263188906d658a809f162d06c66818d171a3234246858cfd148a33ca055c9db036202ac0da46e7860e0cb417546e58f061f1a361c87f10fa27ba35bc7110e1e135235ac80913dd1ace4ef87eb0fe6171c356831d100627ba356c801100e0c72355c14b013e1bf411e46a393ba17e431882550e0d1a366f3847d1bd11a2e4578a7d11611a2634387290af1076e0ed89ec8d0f1cac39784d4871b025418d438987120e32123c24713b91a16186846a8d071acc4ec41e183be078418b468193b205bc33dc9d9026206fc0d04677849a04c410e42f58a36094410c42d983c201da142c2d9050a0bd44f746758192033418b467388a6114418b4669895a12bc4f6466393be10ec1ad465f9022206c18e42358c6608d4317465b849e0c6a32cc08901d1195e6f388e71bd1195648d890a8ca7085c503821a8ca30b0c327c16b0a8511be23a8a2308dd161e29685868c9b20ec31088688c8b1afc36189ee8c87276c4ef85a7098616241a881b1024a18b6055831a8adb20ec2b6460f907221aa306ce3b0a7238f2305c83b10d5182638e871713dd181e51081b68c0b23a447589ee86ab0d544ef45f197f2303a2f5cc4304a631122f4c88d10e5179e2fc87068bc3278433f85e08bcb297c31c457f931a15fa2f1c9db0376288c29f45e193c226642efc8d714fe236a2eec6910bb7199432e45d99c3a0cec70f45d794660a3a2eacd5907ce356a2e6c3790a0916fe1bc85068b6334b46a045af9b420ce46d145a59c7e16922d6c4470a0116ae52485088b531c2c4ee45a793be130c1aa45858b0a39222d2c5851c8d168e47088df13dd10ee44b843b13bd16864c9898b13dd167e2858a310a01167646c89e08b370a44517828c8b33276c2348465036d165e387870a8b2b1f543e0459393be130c1ab45918a2e163e0f185068b1b145c28344cd932227ba0a8c4cd02a1162e4ed853f0b12132c48f89108b13276c261853e8b0f078c28645859c860cf472245818dc61b8418c457f932a27ba051c6df0dba0c6200cc019014506ee0dd89da8afb2234436457b83d20a3a2bcc7f90ff627ba187c30f13c115de3f589de8ae71e244ba88aa8ae320bc44388708adf277436d89990e0115b641c831886b30d644ef454b867a152a2b4c2c3052d156e4ed8149097e0e5a2a9c14908d515464eb82a300fa03b22a4c67f0631151e19186630d2619722a2c1dd052d150e14b8a37052115061f283e10635) (ReplayFast.packedGroup 6 0x1a4634a869106311c662fc87190e051aa635386a9115525262dc834c928f00d432c48bf93ae032c45f4945825e25060b4876e926b02541204929864e1502486c23b04aa18d247fc6910bb5165e4ee867d0b2d1dde18e84d50f261dda47ec8b311621e14336831c85a322c416888aa91e721d443c85a291df1dfc3d348eb8e921a5c3a148e98bf21c4446ec5a914da1c1a0e7c0d1113107260e481cf0a8107ce0f9812891b7238c472831c91b3276c15d855a848f27741228a11048d181e4ed86070a7d235e34b891d12251de63c087788cb3275c157865885770aec16489ec91ab00d4067816d00610c2e18582ea919f1d744ee48c583fa07ec18b48bf93ae0abc03e80e8914f06fc0e18540914b050c3b748a3889e113418b419b833228940cd48a18346227e0df81c30635227634b891f1215226615e82a502d60a62237c46f13c10b6604d807d05b11c8634b87208ff7184c23f47f5866a0cdc18b47f393ae00e443d808901d11fc64eb80f1141203aa3f7c9d702261fb604280ec8fd737ac25447e79b82375a246cdb31b1212323f2cd5f1ae51f7669a8d4e8fb734d46a447d99a1e34923e7cce319f11bfe6718cfe8dfb1bfc37e47a598923172398cc4918c51c2e2448c328df7307461946f9983a30e222cc459181d07d60fa8bea8deb2f445f546f183ea2f92249cbd117c9112e2258ded0ff63752225c44b0ff63762225c49308961fd46da44938df6370a225c44b091a1fcc6c5444b88961fc46ba444b88961fbc6b0444b88961fb46a5444b88961fac69b444b880a1f9c6934405876a1f9468843b5876a1cc467d43b5876a10142258493195d0ed61da8ce4880b1bc420287dd18e91bc637087db18bd1b8635a87d918951ad624487cf18691226244870b183d122622c86f9182111661b8848917f50dc60fa845917cd0d1e190801309660dc20fac443068e2f4a03bc321019201fc0fa80768bbb0c8c37085dc8b8722642e145d39132174a2b5c9af135910fe4d787a486df26ec47e42f9887e0be2133c56b04cd0d2e1a58b5d06de1bc45ba44438696110c35a8b5e8bb3176437a4805900a1bd2404c5d91011226e4028808912f37946fc488b9bc637e2441cde51bed21fe6f18df690fb36ec6e748679b763732432cd7f093921766ab8d6c90af35546b648499aae35aa41fcd551ad520f66968d42906f34bc6a048359a0a346a415cd071a3520a66838d1c903f122c67743b198d20ec240dcc6b076120666208c54902f30fc62a48159882315a409cc171851002e0058c069023002c602434b90220d2c59d4811966e2d3a220ce4d0881123e725844088cf393472844579c963942063c0c717dd0e560638bec8017031c0058bf086e70e545ea40c79022115c2478467018e0dcc5ce4811872a2f62405c39517ad110672784408b0b39042c246f59c621bd2404ce2f0de91d967168764900f38ac3b245d99c0e1762402ce050bb11ace70186b29007380435944a99bfe12a2400cdfd09511fee6df86fb8fea36c224ecd91093912666c784988b5f36342d786fb1b3516be2d78da88feb1fcc3fa8d870df6365a3fac5af1b491fce6b887f19aba1fbe6a387ed9a661fae69187e79a1a1f9667b8731876a3382245ccb50915118e659846288bb32c422e46fd995a112a1dac4930e621bf465583b519751bf637e8cc88e63334c66a43b198f60ec2207cc79081d102e63b840a8dff31cc20244938fba124c37f8c710e62320237fc6ff191d1f7662d87db988e1f6661887cf98361c2e60686f997ee12265f18459868e2f3a221cb7306dd0d1e3788347091211645ca8b7108850d1e1a38bc08de32d6c35acb37169506d656581b489632b240da4441896211043788e5a8883110473144b189621ad43788e588d6b110473045d98bb2386c37c8e108bb3176471246b38d66386437c8e0e8d67176471144a98952385c37c8e0c89531764710449d893a1bec6cf449d8b5e36b224cc4990df6367224cc5af1b55123624686fb1b3112362d78da68917122c24683b51985123637e8cd08917334c66e446388c6122c1da8cc089171bf4667446399a6336a22ec45d08c60ed465f44638dfa333222eccd319b1112e225845d076a32f222ec6fd1995112e6698cd687630ec422587311911112e37f8c96881f12a42078731190d103e37f8c948817127420587311909102e37f8c92880b126420287311905101637f8c90872b0e5424680c71732118a1cac34717890dbe1b7848b08ba112c5cb436f868e2f0a0dac40f036a0dbc2058395080a1c2a356c70d13be1c44389870f0d661e4c18e85c70fda1ab435a44bb8a5212ea094c32302fe050c094477980021e643bc47cd82f218923ddc32100fa01da394c9e10a521ca2373c0010dcd025e19080bf012e01da2edc3230bb51ed6190809b00ed0b6619082d88f670c8403f837b00ed1ec6191817d028a04a22a2c2a30a890ef600283bc8f5f0b4416987c28f5b0f5c51f83d88f57018c03983d48f530f6c50683d4852721ac5338870833f0a3c5138292833b27640ce8a1d033d1dc62858a370a0902f619280bc88d711ac4f047098e122772382c70513b91c1e38389dc8e071c0c4ee4007800e1dc235cc6b913b11e9e000877886770cec4a747a391ba27823d0c8d713c11e7e19e89b88f2300143da478d91aa27823c1c8db13c1))) (q (ReplayFast.packedGroup 6 0x2c3e4ec82a50d612c36022805901cd2c2e04c8754961302fc0608316960f2ae46e447a9861a1ea2582c09d15e52c0e261839696031d2c491858295ff027c5794afd81122bd257dc78b15e12be624288e713c12bde311862106312bd643d887707512bce1eb8a3d07a92bc61d68a09074d2bbe096836506350ce619c89ee95db1d743804aeb90f621aa2c4c9df13b6012c261835500b61622574c8f700060c6a534c8ad14d222ca573c6db133225aa572c14508d52b8e3cd87a695c325dc4b54a0393b606dc50181b895bf04bc157821495bb0da44f64adb923e244a527ca4f06312b6643d887707492b5e160870891db23b43c84997932e25aa56ac61513512b4e074806901d5133e0fb84ce95a30dd4068842f14a92b3e21c809d07a1042e3198a610c6d02ce10a80b304310426084810b13d92b360aa831a8b972764337891d0b79015602a85cb13bd295e20f842910e1110e1a5844314ae2d62565c6170d2a17244a44a478efe0dfa1d1c3a3148e0e92564c379158f145c1d24ac5911a186c43443ff90f610ec1ff88709587276c09f81bf036d2b063c587a686e7272c5f089db13b22f3450b837317d22ff24e4c753139120163a9880490cb27cc432448d9b5e27cc24647eb8ea61faa400c753100116be4f985ae9017272c40546fd93ea1bf222ec9f508b91b864e581b50dc2318a231c9f508c5207e4fa881e872b272c1ca4abf93960dca0fac1b5139607d2063c9cb018d0ed64e589f5036a0ed2385c9cb036a1c2a35ac9cb036a1ad2202c1b5139627d42028d248de306d44e586f0957b06d44e586e118b911664e581b508b10dc64e581b506e1110e4e581b508850d2e4e581b5069512264e581b5091230e2409c00b1025226e3a9889a8bb31d4c2ec48098ea62022359c7530d65200e3a9880290fb36bc43e48679b5e219a24cc9f3093112764f98d8109392aee6d78db6957336bc6dc4ab78c2a20ec4344ab582fa060418b418b829209120c4c18903160c5a559c5eb18a12ac621d888d1112277c18683d08627278418e88db0f261672187c313061d03be0778a0101d91ae609d831a8d07276435c8a690d050fc6621826118890fae1f583f113d92abe151819e8b1f14b42c74aad91b622c2555c18315530af414a4aa79bce23dc6f44aa5836a272c5f084589547221c4394aa190ee21aa2dac5c50b6a0d3254fc9db057a05240dc41f98d961b444ee81f9057a0a5a54eccf51a322a6e67e8cdf19cd2a6668a8cdf0f9d2a262c288070b4a2a22539c70314e61c0250dc75d0db2286a54bc91f13a12a5638885f90e092a4e06882a30aca067a548c8e7090e2782547c61f0fe12a3626184cb150f246c48848118112275a005c9cb10222a345ef8a8b150e002a546c39500152a2e50b8bca93972e440998b928ea71d4c4f089cb13b506d60da89d693e727cc4eb4a899ca61102543c373018d2a0e30a85fd08fd0b362dc8717059a1f0253ec9d7019a0a9401a80e891f3278418684bd08d50d3e1a789e091ef23e447b831c94f3109421389ec94eb060c0c2890a8d4710ac20c454993ba17e435187010b921522537c87b083e0a4a328c0c30ca1299604f860307a929764cc896a94b710ec44483da898f131c25f891094b30c141f087a894af2dbc0868b6c91531e143e382d31151295620f8418949f1dfc45540d381a603444354a4d861a10bc1ed4a498c2a186418c4a41863219fc2a3404f809e00d40184a3f844608ac3184a3b8c6a08843174a33863a23f43c282d30f8d28c64cd853507b50bbe4ed805113b613140a48181072d0246177891b115501e60488078945f18fc31e89ee88e711ac239830501720c6a516c4d5063a1e143e34a2993ba26644f547c58f8a1f1a513c3630635275615e89d483ab2fcc0ea8bf49443052c3844a1f98861c7c62246b797c2124a2f3c9dd09aa1adc2f34a1b8bfa1c021a5cb49069512c60018540836b12c401c81b48f57339c67e46bd97e61af45fa404181da03a43d5804106352866076804101d1285e5f981c717e9284e6e28dda941f1c8c18e4a0d98323082503c30d0a520f6a4ffcc430e4631124fec91f121527ee26389da93f30cc4195831683cf07940f3831693ef0a940b5829093eb329c3c58ca893e7360c2148d8493e3246c33685728e271c3438947c594ba1f124f5c9dd0e1e25e24f4c0370635279e5b78b6d13cb044c08c831a8e271c4c4f749e39aa2359a03cc0790ea927560c1828c91ab014446a49d3844e084431849d18ce2242a4e7cdc9139b377c6f949cb9c26131c70a49c99136200c2c2880708ae169424749c7844a08b43184651854a19424e2c7970efe1e9a4e1c7110639270616289ec937f0cc419585b2937b308461b49bb923e27624dcc8ab04fe22ca4dbc5b7069926d648d89b38f1208a63df82290f8d26c648d899c935f07a44d6c5170a0526a62ff847e853f0a7c15c8542933b236c47e48e991d227724c9c52d13b9032e06580cf062d26463a486910e8526364968915122109061208a21048525ee06580cf11450aee15d81b892f319f43844973926e00220e7c1f7039d25be04f80990c5d25a64968967922e24424b2c9d7006e046407540f9813e03e431749638dc61a444a485808237047408d89ec92c314b42c8494f813e0274317494d8866031420c45df8bbe27824a5c2bd0531) (q (ReplayFast.packedGroup 6 0x81a130c26104ba0c6a602c17113b5300e60481eb18152ace4ee8c2f18762aca600cb071bbd2fee2a083a697f3238c4594bf78f9e1e963d286fc80ef026c1bd807697e3238c5344a1187b228441ed49358a5a24d20bcc2bf02f20a94061856305312fbe5b78b6d0c9619244f747a786322c5c3d34bed849a091a58fc411163d2eb66118c37175916fe29685be97d721dc5f3c34105252e9604e8ba497cb2d846804be3905a1e9a4e7cb45139d2f7e29683790a2e1414529859097bb246c4594bdb8d9a1b3c18c4bd98306252a0e9c56503a52b964f088a3061a2b923d8c8a30f612f5e09988aa97ab275c0838bb497a7102c6268c6097a313fc27b828e979f0ddc18b4bc9816e0c6a5e2c37917892f1e5248b2c978b150452c83d701260c6a205cb9508151bf65ca86fc881f2e54207481b972a206a1d8cb9507610ed65ca83b4880b2e542024bc38a6602541ea42fd86ee0bf41754bc1926624425dfc0d113ad0a3615e828c977b143c2898b82977727841868729015e11aa5d7c78b116614645d74bb98a2615d25dbc56313a92ed64eb80370fe108e621d8a5b00ce2c9211bc239046e0e5a5d9c0ad06352ec644480f495af01541cb406787b6019c1e848378542252a374cce71a0606c44148d2b106e34f441f8d5110ca359c43f8b450dd227220d8cd03036128360f8839101321eea2ebcc510e5e1c5450642918522175c56b4baf83d21432555c51912ee085250acaf915220c6a4eacaab142a2752360cbf30d822fd25d6c5eb18992ba65488ae88e9b21dc438414d9a12342c0a68a268e8f1d1c3a689ee9757001418e4ae995f22ba25d4c9dd057e090c056823c974f02bc23a4ba5857e08f2128c251049627b25d1c87705251b4e36986d50631197e684865f1a152e864ef84c500a60d4232ec67f0cb92e7e338839313b2276c150819e973b18841c94b9b8d9629725ccc9e1098a2e125cbc24f01062cf25cacc6f056a31b2063c0c717c22fa24fdcd2106fa347a265c4cb13f62e4e4ef893313c12e46337878911552e3e28c8975075109ce3208647063908c6118827306310d8e3ff836313bd2e364ec8039055e068a3f9c7c30fe61f1a575c41f15d5233e16082990b3607744674ad393ae0a8c5694b8b8c0628ea5c4c4190842106c4f641278246049c1d5415582aa05041d54b8790ee21ec57a813b07490bfe17f82ea970b2784295855282f705ec02748ad915a29ec45846138c26185c18c4b83838a07044f64b8186360934043806180d201bc03080bc96ff2444538890896fb159c0c182988baf175c14849a1934200225bdc9990d9625dc4b54b7993ba266436589eb13861c225bbc61f0ada21a24a5c1dd12952dd616082bd0e0d1cfe6b18d650e7e35143ed4b73854619d4147438387060e5a5b8c0890429074e15180d1051d072e0e581d30a812dae34c8948947320bc44488689417310c12e8c4493a30eac50583ac903324744e84815903220546218c45187630bc51c8c2c96d3158c339850096cf25dc4554b6586fa0dd44344ab990ee208c4394929854621f60f4829885cb22ac17288ae90cf267446d851914d6262445783bf0f160c7449483ac8577276c1f183df114e0aea24ec49d10f9117624e88668817102c22e4395872a3002063c0c7180521f655c887c89172ae46e5446388c627d42458cf096c7118c6764b6188c633aa24ccd7d0931132e26589da856b0ad44eb447388e627823bbc77713bd190e2c48642968706545a14b5f8ace0a8c068818312952a5606689d681832a544ee404f8182013a0e7c565039d2d7636785f30ff51c9e4f0852b0e4d2d6e4eb841f0a490d1e00683469483063c5204ad590622b52588c83911dd286e6f38de90d1a2c422fbc6c90bde17dc23f455d94362772260c4c1058a15725abc6cf0bea17bc3fd477990421de237ac80b0de92d56160875d0a851fb63f689d696a70dd45264a7394e627725a8c78912361efa5a7c6730a052d362b18502969719cc1754b47888e27825a2cd7b093106060c0803180a200c25a1c8db0cda22b25a0c6670cb92cfe2b28506967b07a459dc2a304312ce621a8418948306340b186c7148121964328866966f0d9c3f289ec80ab01544ed406180c2019410c42f18f160bc259ac93311ad2aee6b185af957635dc2d748f191e237a239bc8770e6d075e5f981d717e9090612089dc80df01bc03a821880d301a4038821896671d743a148478db21b5c18c4845908a211c4554b31804600844f389d6965f1e2c4574b2d911a21a23f2cd090fca342a3c0c7810f4d0d9e6858d0906ce2cae39689de948b34245228d0a86d70d9c1b589ec8fcb1ffc1b589de891b1f9424644b993da12e40e2853e8a13140c52585089607276c0c18b029653223431744438bf2264a0bbc9d71692187c59a844282e705cc0bb831681df03bc4eb4b278cde24744554b25828e0c6a591c21500da086a590c9dd185a1c5461b8c4c963f275c5a48442963b1c145308708939f200c374cab9139d06c60d88a9c8cb71ba44ed424d849a196a58dc381128f145c28640cf93ae107c4eb80cf128d2c660688aae962f20b44188318955b25dc556472f98a61cbc6168c36962b0a5450a828c962720bc44488689543077417a435793be0d5c51e83548893208c550430b88920c2a50fca1f13fe0c72588c48313d9) (ReplayFast.packedGroup 6 0x27d4189458d86f2163225dc529188e12ea66bcb2118c109ce5b7827316d933364d68a51199933565288502995b0a940b58cac99a70d2c2494cd19a02333e68b8b42999b0e042c64aa982d62aa2665c51701120862664cb6f02362db206cc16b01b120066e38ddb1bea200c2ec846708822fdc4008df11b7a1f9a60eccdf1839325e60c8c210df2325a652cd531acd319e187846e83b32fcc0ec8bf4983b1bfc6458c550e5a33d43e745a59bde169260acc190d6a1e9462986fc89a707f42694973934625ca269c9dd058e134a609cc43188a098c60e4bff9bce2ba46f44ae5933625aa40dc013001e2b923d8c1ff00261ec20e9c1e903a5118e40d846287630ec4231481f9036207a52fc3b1103d119e2c2846688af161422b483d94be20f25afca5f1a7d2d0e52f8d3c872b0e5460a40c7818e3052207cc67081d269e5ff8c128a7314d44f089a70a72277211cc889047105e60fb8178926b24d44ee4a0d924e1e243df48ff834a2d0a0eec1dd16bd17ce41285f2817f02fc50642fd85da0bf236bc6d70cfe23fa09ac13302690fee18783fa87df01541f743f382660fca5d6cbad188108c6107823095db19fc17d4abd96de2db465289e685f727743018aec85d70bec175408d8eba28ea03dc08d00f520de0b5883682db05b40b483168dfb2af437e4c6390ca359c6314cc78d8a1d0a662c23d00ca0912646cc4d0e612eb66468bac8dc304cc10a440b8dc2102a661c91b0f1222aa660c9dd0cfe1b1c3824cbf93ba29cc317867f197b083418c4cbb854207a414a49879112261a65cc83f1aa221946b38b451ba227846de8657089532de2f886f8940321dc43846af834228043574cb5813e18d21b9c3731825315668a8c549967246c4884ca799ce3262646cca718990ed64ed8be1142e0ed2644cc8d07b505ce226844f02e632723b2cb6f16da32244f345a58bb220042c2876508ce1694220409988720262658c133116132be21589ec995b0b0c14c4b5d8bfa2d72655c8e913d60c72530ca61069132a6193814c994f1c546174ca5800a09ca651c1a3026622aa650cb150a8603342d94313840a065c0f78312993f122c6ef4b418d8e2d02641cbcd13b2276c5f08a171905327633a8624993703443124c9999fa322a08ecb6f023a2db264bcc410bd6313264ac4cb150d324e43b886a8b3f14a42cf4c9186ea081c1ed4c6598ca103a647cde7142a37a2646c06700b62c925fecbfd182531ee288850c81330e4404c45cd8a2e17322f9c5f318f5322e6898c54888b0d7c2224c89864e09ca643c87715ee21aa642c3c111b5320e24985f0990307b40f8831698ff019403a8af298fb00e43df4c7b8d922a0a04cc09907a1287633e88e50cda1c3c3474217842e287410c4c798be2308a63bc5f10df531d61ba8c738a820e32638c80117ef1d942d247d997ee1f62637cd1318aa34e2449c89318a931b63c48bdc98d7272c0028a1e9883308c6204c5f960e38a462f4c41985a2c8461b8c4098d3353455d438d87b60f5c180838c98c33184205407b80f61d52566c3db00ce2b32631cb4510fe2c1c62fcddf1be6200c544415b8a3e056c1ed49cd8a3e1444283444b90fe2c1c4e6844a81b30a840f480d898bb24cc5434c5b9bce312c6f4433d867a2e0a5a0c67f16811a1e30983190b920d3229dc6870a75315e4c489b08dd31ba418b498790ee21ca4c0c987130227ba615c789123626244554c178f9e1f6242dc0d10c3e2cb23a8c85b0f3d160e3a8858298071b1c3648318974b2e944ee4b95857a277214dc2b905360a52552c2c1162927d653689f481b30b0c06c4a99829604cc3b749fb9236244a449ccf519d233f454c4009912600224fac19703de177a4f9c195034a177a4e5cc4304c231122efc9e111b61e8c2ef87930cfa0c724e4c12f0edd167e1c5859e935b0e044d64807864a0c723a9c43b129d12d625a831c853b0a7415c82948def1bdc379878c8dd312dc373460d900e1692254c9fb0c1a1ba2208cc0308222a92225c60d139106d64fd8c0308222e543a989cb1b5e27cc4fa81b5089612a23ecc9fb0fb11b862088c030dc120f64fd883c8b6327ec2d841f5882207d2385c41118061c2a35ac41118061ad2378c4110de12af62088c03157911662088c0308b10dc62088370869710441a545f1980617c2244cc0308221222409cc031025002e601800b182e30aa2c2c60d0b09169630685a498ab27ec6944c1598063052609cc031825297e4fd8d2a946b0e4c48944b593be1e4c3bb8a5f096917962f286348d1317243be453b8d1214ec2bc49c38a1628d428144058e1e270a1dacc0313f610441da87d90e5e1012544c60d10122a22629c5eb1859312e50a832511ed312628c80890745311e2cf81ed096d31066278c190df530fe0448aaa9873239c09988ac806700cc1ae4c35923a1a5c4854c33942a11b2618c66716cd30a6446886c983f300c20886f10be22a2c22c4c1d84b227b260dc5c5136d1cc6398840a9823249c4854c0f819a0324141828b11460de429485170a19243e48e890e981b0df441183aa9817246c4854c09895a2762475c75d0d8a23aa02bc03b00ae178a039c07300b22c92603c43708f1291605c80b503451cbe6798a4519e91836306872f13c238ec4d38e3c8c1b18344ee472f9c7614d471e41cb987a1cba0e4c1c90396)))) (q (q (ReplayFast.packedGroup 6 0x1b1446e49fd8d2e27f25d3c93316fd270e28c8977138511ae5d3846a96e30a8c28b81e916e12b8e0f4851701652a0e3bf8ae283a71b6c0e946df8dbe2a0a3f5c7e70fd512262448c609b070fc40e642ab8556096410c4ae1827a06e405b824685f31b445704139826a0bc417c81389b0328642a0462d80b618b2128c35f04a135fe1f0830114b52ee65dc831a9afb0abc5b84a0393b6227c18d813f140535ee3378b669af32b1434d869d0ad935d64eb81bf113e1344077c08501dd0d0e6b684c302de35d4639854106862bcc3b4809b0ed935d60df8d749aef15b45bd4d75827a06e215dc9db098605bc6b689db057615026b9c07f062d0686099866f0341265e4bb8996857704f415d4997905e265a29ec75f0a7935c64ee875d14e535b64ed816f09861e026b5c46f13b5350e157824d00c204c432940af815e2b32567c9db0986014c6a1480d8a5a2b3a08dc91b0f7d042608d81090215127e29488a30ee10e7e24f880d073d35a622886e68223275c04284250222039a327c2a50c9d359655a8030987b21b44eb808515e926b64ed816b13591ade40589db17c22fa435b4ab398422acc61e85d680db01d403683a6921f0d144874d61863229244a44d5f885e2eb6186806681f7015407d4489963e202c5f48bfd184612245d6840a9abb37cc544c8031511356e20f8b389ab324744854ca393b2070c01b8ca28dcb236c64285c70c6509fe45588b304fe1b9237ecc2f0df91abe35789d89a0f337c6834d5793be0d4c52183589a43111c54344238846275a475c79911dd0756475816b13b107365f98bf513b607540e64c9786fa0dd4149455f93be24cc2af4c5386fa0f84578480f8a822bc23c0c1c30096181a2afc9df0f3a22443be45558aaa157c4f645f18ac626ba205cb1f10162fa45fe84930be2325c60c86b50816314c398458f8f020c6225dca0b1579127e389880f073d0f1630d8cc6847308e430d8737078a127c223858f13c10f1611c832f0c36112439b84bb104e1e2449283c50dae199469089dc897708e4199832f0c3611242618563097535565ac86f09827304c1af8adc944f0db45134b0990ee0a4a03dc07b062d0d560a3835c80f73204584807a824b0d54092835081f703ec1cb425f8582097a663c75d198d2fc630d88ea8f0f1e1c5f84d5392de1eca66ec82319b911e62d8883e85970b2c23c4d4f933e002211cc9d70471352e09e831a935b2e0c0dc4239935a158452982390c36324a696c24d06ca09420dec89f03792b766218c4504c6272c12c836515b926b64d6861b1a5a111c4f0858f192534b630d8c9304731e244118238935b10bc1c589ad08a2114c0658a54935b352c696858f19ba07a44d64d4b8b0e27722c7c8230b1d34b61c5842f124a21dc3c484c313c21ca45dd830d0a52352c566804b1a59352e40e8cf09a931af4360831c93830ae44e0458f904e1e242c744bb93c2347425d4d4799fe333a6a1c2c70ed1350635f8a029a7f2dbc3248b6c972326245c840fb81f606da5c8c925172114c62988c069a7b18cc11a8c8480c30934030831a8ae7249433285729a77060c2b384aa839b073418d485d8282217269bc91d115534d608b831a98c7120c23e89ec90bb048c23641b199ce06c46818b431052354441e885d18c502d605a82129a67223407a455b858e156a697c8890c3621a20bfc18702fd1ffe1a8835d0ffe1f1212fc14b072d096e12f825b06351ade35b8a8b17f92eee4f08529177529de381870514ee2772696c35106ba1ffc3e348f191e2379a695c1f10f7519ae33588e5115d018604180609a5316d418c4d278a4e27b2692c11700d5348e4f0852911f1163e49283c50cca1b5c1bf858f13b90f165408717068108e630d80f5124a2a0441384c3087622343df85b917d6199469089dd0dae278411c83c49a430dfc0f1852d0a09321646f88e11909347e2938c0690370154029862e8cc707b40f8876c896f277429581490479062e4ee852b031508e64f0805100962234294830d10362eec33184b7047104b6091812d0cc51ade37a86b7134d10763ae841c9a2b158c0618d149a3b2784294881a9a37048c096835282ff05fc18b4d17885e106268ac183058624a251ac91b1469344e30d8c28989b313420742618e3e2eac1304a6d8fca322a2cec7a314da1672576c9dd134a2bb2668cb6119a1344639a89089a1f246c48848dd91ba2772686c06f06351dde4ef89dd0d8a1dda685cd17107930563d287151829210e60a870b0e2a1e92420c84310822f5a4fbc0d113ed34263c487be9a0f277c679872d182d3416002840499ff0534192865e96170e245854cfb83ce2dca67cca1f0006272a67bc5f90b51119e233844099e3186c4c345b38b6632b2351c335082a16cc5be441b88361a8a3bbc88d0eba23a43bb45e98c3617a23bbc9df09aa1ddc2e3853699df07a4656c0c3195933b61bc89ae99d7248446f88b2825304bc0944b39818a2ce2672c43b157132a65b18d00977300dc0ce44999aca12620fecca90cbd025e0fe8096856f0adc5dc46e98ce61ba2671c2d50c5d02fe2d189ef124222ba027c04f017e0c5a670c88f1341298e53185a899bb25d457345878a2e0de42c34cb9968632e266dc6671155336628c89750a11311e0f4858c93eb16cc1528298891f14644ba850288af115c247431393c2) (q (ReplayFast.packedGroup 6 0x2e826eecddd13b50956301875d04a9369e0f781971361095666a888904aa369a6f2c67d13c223943d04de393b605146eec4c5072d370e141828b1b86275c0688d2f105e20cc28b85029bb314ac28042eb85da0baa6ebc05502962c0a591cb231792086a608c4911821375605283969b5336a41c14db9872636e26e7c3931b8d0876633821d015a02dc5024dcd93be33d40a688348f3f25b43cf4dcb80aa132c1cb4dc9916629ac4574a8590da2a1443546bb8cde1aea6e1c9d7019a034406486731b86371e48d890a9b871a6c34e8b171a5d370634d8b40848b08f41228065113d267e493899c8013267c3b08931001136fe4f7897f13390e0e26583829b77285c2054db99266242263ac42f18e936de5e48246823f047c01683169b5f14c44ee487d9af221f26d2c91f19c106c65b081b0997707244c34c67816202a45024b0f93b6070c6ce497993ba1c7c4bc49e992362f5a31dc0850c751d9e1878766920b1dd429b8c668ab708d4319822d06390f8e2b1882312ae20e441d837d0a2e02241d483a307be0f8c3c5867113b20abc1c98905180a32ec4ed8bd703d20b14453855b0d5d19ee4ec82af0cf627a4587455b8cd2249c07b8bd7043d100e15b84af12360e4c48542a7854e0a620c3c40310f60a4a026c9db030e01342ad41b19a6217540d84d69949221b26b2c9db114e28126adc1e90a2e14326a5ca1517b9349e448841c99cb278425e84470e51321e1a08c868b5b14a42d6423b8e1208ec3804aa58c36223411a45e79ae22a9453944b593be23a44f585e709691dde4ee87770eba27aa502c9db037228140dd4ce18d2e242a66ac60311121d7430d8634900f1af440381cc952707a45494b338db62cca657c839107619c44854c918ab2347a2cec59d13c1314e15385748f2f0c643cb87a6987f0c141f083d497f72f2409f831a977f21e443a8712972b0c74202871f03d2332a5adc0b317f52c6e0448ae2963314a41bc8a589617107c0774b0994fa12ca572c089171d2ae62238b1a94c724946bd4a55800a227a4d6c425135928ae3fe853693ff36041d446a385860de42b184330d4629524e1c9df08720c345d049bb9ba222f46e949ab90ee34224b7cc0509961e024b3c3810ac2270a486cbbf16b522564578241826630fa031c063048121f649989088f9b16bc3ddc5d51ac51ed64ed814b0cfa2e541cb472b8112085428b47258d2a252230bc76d00ee275a2faccd50a0d17be06f80e1074916f64ec86910b79167e150887c8ae70e046ad44d194220f644ee809f0eba15ba251c88d157111fe22385610b3d03be4eb84d101de0c6a1c6c51f1a4d0b56296838c855317bc2fa847e84ff07bc0d2827283a717ac4ff89dc831306244118b088313111c4f0845309fa114427d85630196208c0e98189065e1fd44ef832111d60c642b989d90f9a26ac3dd41d383a6277c197818883a70aa418f867308a61144065844713c2137c27e84fb0ac6062425187b513ba26640e9827e85530c7c03f867284ff1e244ba8ceb12ce276c39585c90f6a27743aa809f0f121f343ae86170e0e25bc31c885f112a0b54154825504fe248c38989ef0e4a085a395c9d915962c6220cc7550f6a277433f875d0e5506260c4845308a2032c26f84fd09f6158c48689d90f9a107c20c49ab92ea2b9c04d89dc921b1e244ba8b91124a22ac03e8133054608520c4c45308a2032c27e84fb0ac6107c20c818905460a3a20cc61b0892339420c4395872a2fcc0638abf179a2f2c5158bf48a6b278429a89aa878f275c01c83c684ff08a413f439d873a369229dc53b09aa225448649879a96276a351c3370d4500460088d648913208c629445988b212224b3c00d1615207640e8986927720bc572455b8ab6276a3c0c78113b50ade21382b683bf1d84670412983be04a22d5c4cb127514062d58500812f0e1c04b48d58722080406480788dbf20ec36f438f93ba298c3844333871e35a2198c33111a90986391826082f70ccc0bd47b1801e1ec22a9ccaf19210a3600f801b0399078601280210399043e160875d047900ae01589db082610540f08daf0826105408741e1851a29d40b589ba821f27f44ec883713b500be4958966805736bc087802f066200ac0f08c5d13bd07864ed89e102920af464a8396821f07846d789db021e047c19589df150e132c49989e10a66154a6dac03901d136ce49989fa9b6314644bb808915bd30363c58c0c9b5f276c0ee89d69b5b150450840a7823e00bc053403f86b600fc1a8419b8336276254cc97713391e0e4588a990f05260e4be898313dd36ae46d88ae9b53045405283169b4f28ec18e4bb3979216245d94bc9837200f45e4435993be0d64502835a9b4b1e2c1cd86e11155018628b81e301120e941d480b3027601826d1c0890a2e0e92321c3250c8532f61388cbc9b431e2c1d24d9f82de27626cec04b0a7d011e4ed82c3008d1fb608287ec9b37107c03f83a49b330b0402a853e85ff0bb417f4d9793b6060c26182bd1a9533c640e8cf09a97181c0dc804b1a9536564998b7e807b06e401e83969b27186c6c8c88d01e9097e12f8a25944a06ca043c0870c770f941d4410d8c5e043431d4d8f887610bc4344d8d86fa208c4e84b4b96960c5a04bc07f012d362e3ae893919c1362633789771161361e4f088a306062e626c2c9dd0e26) (ReplayFast.packedGroup 6 0x1d744ed84c30ce61ba40c689d91ab6264426c8b7119961224040806d17910e0e1c98c0a868721ec3078d68831b27744cc86db12d621b443d8b4a82ef017c4ee828502a203444cc80c30eba1b6c33f823b181e0324066861d10da0c8c0c7818d10f205dc4ef86e90726302a0bbc75d0a7a1b942f0405f850a05dc59a805e86231b04403417782ee03444eb421d86ea36b20bbc15113be017c14289db021e0a1c14182790c3a09b46d2892510d22a34158837d10761a444eb808910da28d443d88cd117217746c48d61043a015456b87690c2e05dc2a08c0d128d017e4ec89db021e0c3c6e1828704f20c444ef8c670a5a0e0c26b8d6d06f215041ea805f0a5a043c30e886905620d0c4eb80cd0ce5135e087831107061874434810f02a20ac441d83931815110e4ed89df18ce15045468b0e8707276c4ef8dc304f20a1c4ec8c67061e10bc1c58a110a822a3458743158f1626e2188c31101a2275a188c28502a2043c53f8d7913f505464eb80d101920334142810f051618740a88dc7150e21a434d869d119a231c1bc82b1063225842ae41518ce60de42f8414f82a2053a142c9e1181e275a087c10f13c2303c4eb424f8a7232aa11ec03d17d908ae5f089db13b22f346dd41b1839236720bbc9db13be130c00d801f0096365c31683568243276c4ef843900a60d446ea811e821f09b413c82870516093c090895112b6043c0bb88e30c3a135c2768a510a4e1e843d189db0296132c0dc886d01ea21ec0d880050d2e2764043889e836330442ba81c910220ea20bbc28b05061632087c24f050e0a0c13c861d17f2043c4c98311062a1d64232817703622944670822b0186275a115cd3d0c6a372c22186f711b6088c6888006836306c406189d68363187413c828317f2043c4c98759062211940bb8315049e0a1c69e86350bf2236c67082850446372c37b8d11000d05de4ee852d047a2e9465a410f82420a2c6c6861d0506370c0908bf904f20a1c4a88cc70706276c6e5810f16b2256c0bb880b018e002c35b8c27102a2f846b78e290cae093c6a28dbd0eba18bc11a8aab14a214b46e887a11bca30b4379827319c20c7461d8c451bf62d2411585d701ea30d460f8bf5179a3104385840f0e62118c66f81b0955709e414389db17f225446638dcb070618743ae862f013e132c1cb80291b8624cc4ef81b9049e275c064867306f230d45554d8d93ba14b46234cc78f46303c4eb4993849e256c6638ce1150d043e087810b1325338622984510cea275a663c61d12622b925fcc951049e2fe40528cc7029614b42ae800108a20e4c6e34cc78cea275a5fcc1210516311a38cc71913b92b96479886c955727644b1c8a715e5256e06889d692a314e4090828b188d11a604a889e88cb0c5431e8c84850b1194234839700aa043a090c12101a2275a090c24f050a048430e8869107620e451a412189de254449989df0996276c14382790242006c00f804b161e14fc4ec862d123a338425283568243275c30e80d112b6254405286750202048413c828701a224cc4ef89310996276c30e896300aa02ac2a089d110f621b24b1c0a50cea040409089630eba277409e854115e2137a4b1c61d0186370c136862f046a18cc04f8c8515e6150409e8b1b13ba258c34d869d0ada27745bd8c0f13c1258e3a58cc692b7208c43449519266277c49884cb13b6370c1458287050609e430e8dcb03720e5c1c1802909de301c08789d701922b9440d8235013e321411e833f12e22b9c1be81c915e51686080808f0ce90a1614289db049e0a1c30e891b0b4203444eb45a190da21a458889d710f621d443c883b181e28d41c987a1125624c4608898b12b625442d088b111661d64099878b0e861d1c4ec86af114e3632464c97518d91aae21b89ec850b093c4b18285050e0a0c13c89d70186303c2ce89dd0d56232439d879e9193052c30e862f00aa0e5c24d8a868f3f246c48942858296370c143828304f21874265892b126224cc1c188c91b960e5c4ef8029021e2aac4eb80c915ca18bc04f823d0cfe1bcc434886d16ee0df434e8af316660f9c3cf828495cb1cec3398dc6955703444eb410f8c6618dc04f810e92c7093c277494797ba2b944eb424f849e276a399c529128d1a0e09988ae8c8b1e141df8bf902662aaa2c0c5290a01093e6fb89d91bda093c145828704f2187434b886916ca03d443689d710f621d443c8c0f13c2369446b892b126217c45888da30e6616044b1895b0b7201546eb86830b161e8447086449b471a5c6fc87430e8e25b44708da30f162f726fcc75d13ba161a6fbcded0c3a2d941278287050609e4136886d151a275c587821e9697133c51ec12f16e1133e4ee86db13321d746d38cab07c6306a10fc51701122bf42a08d65026202b410f43438516370c30e8283099e2d94286850f0a2609e4546853110d220ec14383931816275c06680c918ce2c3c1a18c730a821c7451e842d07aa22945a58b83012a19d41768986899f133c52585009bdb03444eb4deb91b60c743c28bdc98cf04f40df8a04849f319c06889d6848f091c12789dc98cf18744ef886906fa0a2c4eb8c0f13c236cc6bc89ae8edf06e40c8876e914b050c4528191037128ae2e38a2a97f7306c4d8418b93ba052401e818b096e01945fd483398ce086a417c82f106626ba5d0c9df0612))) (q (ReplayFast.packedGroup 6 0xc1c196835082a32acc632413d93b605ac633412992361dfc3df41218ac221ba08fc50714a6141206ac16502c236e2040c7130bc225ca033c88d156d00a641d82a8801f0a2c0078ced00ce276c261811f01021a5c30e805f050e370c3b889e100ce2234442888f08760a0c13c85890052020448e877113c2275c4b688e11b1222c40998b708053035446f874716662774014811481ab017c21d828700ce047c4eb80d1111a09e42c48081123a0354044828304da36240a8878b16e204cc458851904822d6c43d837d0525047e040891d0d2e1dc44f0800f13ae019c064828304da290c3b6811f11ae034c49589db10f204844c5896d11c20be4658872a82430c8c02f8885111e18743a389ef16661d644ee874303e6050c09e88ef0efe22e4341411f8102275c41c883b0d22019c064877113c2017c13c8a430eda0c8c6b080550c56375c31487690add035611c89da810327644eb877113c2019c064800f00be10ec143828304da09e46e1828b0c3a276c2618b0f01021db41918db101aa1d7414a899915ce20ec41c856d01ae0e4c60d8a3d1b4e32aa06ac9db02522772040c06713ae276c261800f00be10ec143828304f2370c145871d01aa18744eb80d1024221ec3078a6f10760e4c136800f05160a1c033891b0ee227841418a090c8a276c38e84c304f21d7404089d701a2048443d8c970c3a183c14589db00ce003c38e84c312360a0c13683070dce0bf43c58399023e0542040c67506461dbc18c814b0102306c5b888a516f103564ee88a501aa19d2090c28b0ee227844eb89db00ce003c38e828704f2130c587891b00be223421d8dc3050609b430e812100ce1dc44f089d713b6130c0078287050609e430e83231b6222943b789dd01022b9c5b884cf0ad9048633a8001060e0ddc37382fd0f16054406a89dd023e0f941cd818d12ee2e6c6e084cf1aed047e136828704f21dc44f0805f08760a0c6e184d107b6052c45d867f09b228d40c8811e81ab0ddc18384af095a0aec508406793ae003c141828b01aa003c145812113ae13c40334121949626ba06ac50106f2019e136828704f2276c1418c0b151a369434e869b13b215b4587821f01a5003e00789da805b34c467a8b630ebe34042d88a9d1b7a00b2007c00f08a2114c33a89d6801f246c12189d9050e0a0c13682790c3a2444265800f00ce035406889d681ab324c41288211b9d019e1bc851700ce275c28b8b710b422bc2007ccdf04862f3455f80c700161dc44f0891b12220dcc613881504f20a1c6e18c5d01aa2d641a58c831846072c40f821b0eba2f844ec84cb161e37ec50b800f1c52195c6e88dbd00be10ec6a2828b0d8a1c546e086f313ae03446b78dc70d3a2fac69885d51692035c6168b21081e311c5b08539095227ac39882730e15035e633811481ab132c06b80d51b520482121cda508a2114c33a89d6847b04cc1df421b86f20a2c007896113b9045629681148353277404a8065048504561bc8c728143319c4ed400f801e132c24d8a86805b34c42ea8cb8801f003c06489d68053276c57089dc801f00a408a823d0ee227840148115060200b4143828304da09e419180a5001e06440d4400f814a003c0d489770436028211ec67513ad06463b889e1050e0a0c13c81611aee064210dca5d0ce620e40bb41a9811e029459184de805b0a1c14182790db6277454a802d062d06461238db6827b0a1c13c86e30e7a2b5c6b0411f940a064459140a1847a2772033cb0f1aca150405680a9043500b6052823c805313bc014805f087622343b889e11b860a1c14182790c3a13ec1e883db013e00b402f84fb1afd00b6016875d16661a5c4ec844300cd00a639a805f0876223401486731815006600c80a080cf15bc0a58d64805b277403389db1b6e261c05281a9027a322408f835c805300b40144771981e275a393cacd08e904ae4ed89e10e4e2e14095818a8ebf20a4415872f1a011d5e2948bc48eab1e2c08d420393b20abc4e5803704050bb617686f689272c7c24943f7810a0fdc21283aa8127041404981028e9b2bb458b46f7804a007c40746f38f0a238c6e446b78efe3722101c9d918860fc410188a08c5b2fa45fe42e986821d32173c20715e10b5e17482d705ce27ba30bc02b129917863af871288df01fc3aa43ad93c20c6c2a08305075a050423745dd807a11cc0dc45d7904e0e2c1494575860a0c045c9454b83ee2aa229ec9ed0a96239c63189e0821b275c08680ec852b07ac36d829489db27842628d1c89af1e3c3bd87a6891330ec62843e38a520de43b843d586f2127a1c1c9df19e61cb464c407583ee3762032c06500ea0f5a158c9e1181e275a014c02906a10a160238a02848325d46244151915e0904459410f8eae1d0a02fc151050a275c02f878b021e0a0c13682b11172246c1c142b18c3a05444eb80d10562043a1c1c89517b90ac6434864d056228d21a1c32f150d017e02f89d6831b0c6c5d9883282ef0e4c605405f82a2017c4ee86db050a2664087828b050e0a0c13c861d04da033406880c919ba05dc0c6817700be2774061875d050a05440688c0f0db62664087861d0f2629fc3cc89f310fa1934434886d16ee152443d85c9063a042c11383e30d0d06364ef8343189225ac1be89dd0db626644b582b1107615b41c189dd13321b6c4b5883b19ba) (q (ReplayFast.packedGroup 6 0xf5a032cc0b02e2087c561860710fa0b240e189df18ba17a40e1838b09be2ef4239842b00ca24d22f4c63b0bd1218e4ec85e1186917a644f885d0c3915fe4c685e910ea218c2bf82f8964328bc31a4b1f92360524263821e837b33140de497393b22f2c35e8972960715b44354b01857a0a9400781f705312bb64ee8999096923fe02a814b036d032e20f80cb065e345a2fbc5f70631091618e8cab048a23fa127c99d0de6093c47d487d8a5a21f430344d189a234e2452cbe911490f661ec8dc6950720b454143d9841a0f62570c1f71b86226256fc195034a2672290cbbd1706148428348118ada25dc57342458a7223ea04ecdd113c236f432b8d77160e21fc714809c837731e4408416d93ba0c5c0b68143048a06ea405cc8b10152b5e46d89b1158f372428c8da09573246c4854aab92ee24ea54ecca910191cbe673872e95370c4463c4a9998f232da35bc6b707251fee19789fc8e5f1fec3974a9599ae329a53fc98919b60d0252ec529088e142a336c66d1159295e0f18bde949706540d282050b41290e4ed816b114e178a1e9c12302760f4a438c87b083e21c251ec82312d5203654d880c944b17ac5e94a239832231a2dec5bd0b5d28464438a5694130224563406380e2018a500c69b1215101e21d840710d127ee4ef8353098a276a035c1c3009601aa3f5cce70fd51e6e6408ccc87b30c6458b879b11dd0f4e1e98a4b07b10a9e2a782a693e714644bb83e29393000c56646ff99d21bfa4e1c2110f8526be3ed88431a0d18ae4ef818f02ca15b447545bd8c5616f2238c9e108da294423849a1828a0dec5e740bb9112186c3ae8b8a816b02ec05a4583924a261443c8582932724c44d044438a32110a12fc70704be1c124c5cde711ea37a24c3c529175905360a68b2a92e7334c63b472f999e20343978cfc92db0af4064854492b70c046ab42b5865e130c69d4045856a1d241474033808a00ca4a8c43b085e21c209cc31b006e04e20c8c9df002e00544fc8190928f230461947d78fae1f1a49cc345036d1bd637a89a717c2124a484c89f1a4a0c6a10fc21f13b505563208634824f0554093846c91f714644bb8506914322844ed48cd8a820ea2463ccb717a61f3c45cc5eb102502ae4ed8053058602aa459c3a914321ae2452cbfd15160d2a10ec42f003e0c0410e48a187ca0f8465d487390ea21ca44acc7715161bea1adc9df06020d6a43ec1c3037e31d21f6c9df0eda270a1f4c89f07d20fb45c1424793b60b0c12340998a520c3404c46898d12277a437c78b0e2d20f6444881a906714a42e6425184a20da4126482b98ca06a2128c2511a5901d62b1807490531e2443b87c6904f221c4188868902730b463b4433887610cc434481193ba30bc2f58c371899203e4118a0086970d2c4d38be119a515be3d18c790ade2f2a0a8c81302a10ec637c87bb102a1cc41d840d781ae276a0fac73f03e9203668c8b42901734645af48079a3220f23afcb630ebd1fee5b18d028fdb2d843af47eb96c2340a207cc4f081d1f3e6278c60872b0e54612400b872a002a063c0c718491eee0638c268df3031c005441188221be237dc4110df51e8e2088c228deb2c7c37a47a1963e202a1a5c34b0de9135e26b8318825704ac4ee418b8316276a0f9ca2313be07cc0a289f887870f0c45645e18ac22ae215dc2bb13b90e6e2f089e0857f0cbc15f417582ea0e6a014c6150051185e1ba86168f231fb44eb46dd930a2c0232ec6dd0cb903f6160809f01fa18e236cc5fd0db21fea3c7c77113bd1dee4448b1710e51cce151856317b21ccc00789de8ee3223402f476f962e34ba3b4c82d15051d8644f86068e9f21d44364151902a05421d8cc65076105460a883b08e8f247c485473f8696202a399c1830546158c4a5888d00bd1cc64ee8c2d0e2a1222395c3951832002c61288148e3f08e46cf457b854215ea38ec933150d1b9e28f8c7a8d6b1ad4373464b96de192c5b640ed93ae10a4076425f93b60b040a5825e8dfb022428b81ed15bd1b9e60a86fc8dc7246c5b3469181122b7a342c527170508fe5c68a0d0d5d08ce119823f0e0d19de3e187c10f162b62315c7dd0e7d185e20f86168c271fac5fb40078e9e001a251c87910d90236309808c88cb11942d142bb93b60af40fb818305750a0630d84a284fb09f414085a88c532224438461d86f2203a2f0c5290d0916f669887dd0f7516864bb8a99063a29ec47f410f8d8a1d14087458993ba1b143ae88e88adf285c4ed4567907223aa1adc9df06c20d6a291c38b167d140628b84ef8ac6111c28644d19916315439787ce899f022405944a993c20c245cc449b8a2e0f5219dc8df0675110e4bb85f487a31e141f3879087871994534877f06310b8e223856305c50e6e22989c887330abc33b42fd968e348a171c1e904d90afe2b38ad082c327640b28161124a16e42de42bb93b627744f084bf02550aa6495891712250a562a0831b0aea0f6a143c1970326065417188b705ba2ba447d42798e3e094c4ee426d86f21cca123c9db00a62c0a121c4cb097e2422120c52313d9087e512839683531d7c66f8b60820724e43b08d4e813b377c6ae40498186277415f81f7101a0274296843906022ea40d4831b020e01240814011862e1db401a801084370d8412841f393be10bc1e1419193be10d45d0418d93be) (ReplayFast.packedGroup 6 0xa944bb83750a52357c526807301260dd406a89e10da225dc2948a4d1abe275c4ec82a5001e0c342628a3d083e0f841d08a19008204fc4a38c6c80e701cc0258541027e11ac2368d4b0f16137c6cd88a2812703544f0830d098a275c4ec89dd00c6003c0b582a501261d7430d89770a520de46058a870d361a742b688691b1e2bac2768a5b1562261c04f863912ca0a545dd813f0cb62b0c22684f508da0b1415c8051062e352c23d820706421dfc201409393b205ac06a800f13c213144eb805308720b0c0498b19050903ce4f089d901e6277206ac9dd07d2277c6e080d510210fa64ee8bf113b227844ee80f313bd08964eb82a50f22296414240f393ae302c6bc841f0e821a7448d8a01181e1d74031888d07b208941f489d7054a05ac60782c317aa03ca1f4c6330c9214920f9cc95150e14a432d829481e73254605865b0d361a743a0856d08661d5a039c30d085e13141a9841f06ea2b0c5a98c890a8201cc0db803701e601fc0f9406380c600ac2b242d585aa0fac1f440639b4a018c60543fb910a1d3a031c3fb13b2186c4eb80550d3605c434e8d790ada277c01584eb16f613dc27c89dd00c621a45468d7f0ec10fee1fd883910760e4c60543fb80562b144ef847313ba302c30d89d900aa00ac0b889e1158a277c2628ac30d3a1a6c186852912ee13dc27a87291b1e246c4e483fa88e71dac27a444b988a09e46214205804a008c0a641938326065432f41ef83de081432f4449803600740a643fd8e5a333a1f7cbab039909d636b8810805700ac1f7827517e227621f7c1e313b90fb65c18bbd113e02141fe83a887b321e436e436f813e0be21a8cde71bd223c455388f5145d0cee0e185e284eb00ac13a81e313b90be61bc854115e50b263888cf684eb00ac30d81d504ea0a0c2cf42b38c760eb2143cb451c52112a112c56d0afd02664ef89e1013213b41f6422384ea0a0c6ba85e2817b24ac48a833a80c70214031809507ca31fc05e422183c22af2108cdc90f160b9a0b6c00f113103ee3f4891080cb21a45008b16805700ac03289e1050e317448d88771b4a371c106844907de173c2e083c71a1100ae14382f90446246c10882b313b201944f08dc702e208345f08a0118ba277c5468bcd17ea08845b78dfb00aa186c07d828705f2088c48d8211056601944f089d91b8e05c41068a0118ba277c54689d700aa089462e89df085e088c48d821105662764198861b1b8e08345438931005e28045468055150622243bd83d917b621e443a83210bfe097c30b802b0a5a02ec51d8351024a0b04183816c844b21f404689dc81f735bc3b78d45059200b65a487a10dea1eec2498c7903961be440a89e113ae277461687151aee30dc1b78e2908c600b464685530e1502361088225195a03ec3e0877f10be0c642fe808c85f30a1c17c8da513b10be603289e1050e31744ef891b00aa371c500820d02e20be4143806513c2371c106891b1402275c1ec8b170c422bac367891b1a5e26a45ab838101162b5a17cca8d0c3605dc164c607037e0be4164853082ef0de448d817684bf27744d286010e26097a224c78910ee1402143c449050e143c29682810b1911262878287089233c4143444993be186c11c89d90e3e130c02a847310fa1122239c9df0472276402a84728aa732b45ac4521926628d2287c2870f1221dc280828700ca27842c48c568a030894108891b0f910a1e143873313ad11ce2df851309860de40b786071ada06fc08a842d086e148211bc607046e258a234c05f11310a1e1438211044a0de44eb891b01f61f043c5887b14110dbe50b8b490f422fa45fe89d7189a30dc6568d5518f10a1e032837913c2246c0bb424f8eb22642081c1030c3627743a6875d0c062694551877710f221d44978d8482ef27742c486c50eba093a032c065050e246c0bb89dd029214ac02a8a01186a242c26389d9041a05c410f8ac30c0e0b2430d876f05f2277c6bc858c85f3070c08a842d1b1e2ef42b685be850f05dc223858713b905de032828702ee0de4294850082ef246c48887df0fc60be4588864d02ed0be6294858c850f11a41bc84430a5201944eb805513be1314186828706f214a428042879236280461a8911121627641068171158611cc6bb856d05f226541438133087e0f6c4c38295114e00dc15281a2850f246c4ef88b1149e0b7432685ab087624f44a1898706de174c14383ee887f186c6c743fb8ada0e5c1f781ef0ba210fc1fd88ef15ee17da239c5290b1911a63628aab08d229442c644698d8a2aac2c043d78c42209a159c7490d2e1aea07dc2251385019607d8cf100c903ee1c0844313ae107c1eb80fb05650f5e4ec8b270f1628221cbc8f711f90ace02a89dd057a2c7a07dc065199a1b14555406593ae3334032878914c627641598ccd00ca1e2446486d10a520e2c47d8a3d1182246c6188823132a03ec29485e081f7302c488820d01f62d742c742b3839e277207dc2dd05661f7c2d583fb087e24fa032cccd1236131c1c5852913ae015420f886300ca333448d84c70a520e2c02a85170a1a13bc6058a0102e22b0c1068d2113ae25ec20f838b0ada0a944ff808b00fe1b7c4518393066223bc3ef89de80cb27740a480650292246c263838b0a520154277816f01f6144c2878607072e071445382c911b2154c215830508d2))))) (q (q (q (ReplayFast.packedGroup 6 0x19d43ae861b0d8a060c52989e100562c040088589001a0c841c8820100f216cc0d080d70e8a1cd45a089b706321dfc48d891317ba08a449888f281af278419083d90eba1b143a189070726077c3bf834719d6035a112c9df111a28ac29b8225048b16240bc8aa4844b236c33684d48343236c4ce88ad133e29ec0d08a550489026601681830656275c112827517e2026213ac9dd0ed60ba44ef422584ea275c607802d0656060c17c822502da026217cc9dd057a24a213ac27513ba0cac2c342e985461dc44a54275844a27840b68098844b0cac676416d8e920f1434a82748133275c04c816d13c227641958c0f106d02660b689e113ae303c4ec82a5005a12fc30d832b13ba1d7404c888d16ca0a2c01582e9005a276404c861b13ae0a2c4468b6502da278460784bf0306089429442e9954a2ca4319809f12ca1fbc174802d0c3627743ae833d111a2d94368816d13c227cc17c42e98a52278461f831b064e11ac26a8766813305b44f089d7181e0cf401689d913be026427882e9028a23e204cc9dd013200b430d833d13be1d740b689e10da227cc17cc9e1061a246c4ee84bf0a520e6c6728bbb02960b241cb8003159a0be421d809f14750266016816d01310cf60b6832b13c214a4623416d867a27641a8832b03ee05b44ef888d08d2275a0b6c351065605b44eb43518c3625dc4ee8ae7107220ec2c48dc107262fec408433d99da0cae0168562861f25941874315863e17246a98316844b08944f0430f8fde0c6a174c37706f60042165c9e70902332215bc45919cd0ac63c987f707790a2e43d841f0af90a26478898b07820d42142ccdf13be33cc3968cd084df0c6c1828726849b2a6c66b424999ce0e0a11bc7b70f7237220fecdc90f161ba20f9c43d059504f625782b681af027c04940d59692210a016cda50059026e3c58b26812b1af436083ee80932f2c249402d93b205ac01682bd0a5a025409e804913c21dac26282ef11461e0404d82f8809300b404a83790a5a0af44ec813d13ae07cc024816b160215640fb800f054e073c30d8dc7150e246c1ec8a8d01aa00bc39d893101ae0be421d842d013e21b440d8a3b0c6a10a429f8867067a28ba0f9c02d13b202540b5861b057a04f43ae83790a5a276454680d5046e035c17c80550ea5027669f8b6f16da09fc32586471b7d018e442887510d900b604e8063005a27842948c4682ef278409f8a4508e102764ec89dd0eba1b1430d816b012a00b44f084c513ae159404e85590a9e09ec32d837902d614a418684c513ba2c3c17c8541013e0f6c52d87a9103628ec216886d043e14fc43d814b07da34142d4409d93ba15942f9861b1236324c4108393121502362a0843b187900b604e89d713ba37044ec8589179a285c04a8dfb1a8a246c5438c5d1b8e00bc379893117c21a74016891b18ae1e2443b8228805b00b434e83d91236186c4ee8dc113b21d741988ad1065626fc2d98177011a024c2fe83930efe3724114885f1a7900b66b7802d1236234446588bd0aba1ada016c1e902ee00b40ca8272813b15946b7827b13ba37046de89d902d602542c4875d179a2afc37c8715185a205c3628a171bf635140f98a8718ba2a346e38d3119ea2f841b9869d0baa0de40dd87bb0e62124c63c8c37189a118c0d485b1107e219404e8379161e277418685290cb62344465854114ca35c204ec09d168a359c6a88ccf19be2f920ddc193037507ce4ee85f30c361d743628877192603d4410888f110a0e4c1e2810f12161d2c48b8713130227bc4c787090cfe2f9c60d8cab0c0a1d420ddc1ef0cbe07f4655859707ca14e457f40f38046008400d89d7018a2c2a04ac09518ba277a04ac72113be018c0f9856513c2364c5f0800b179a2afc1b987bb102a276450b8dbd0baa2b141be8d310c3622346898d6f05120a2c1378dd301e60af46798e291bf635144eb849318f2072c66f872d103e20d42d8883f10ca0a141248095191e21fc5448df31bbe2c1c5a28d671aa2333c5f281bb0eba253c02a851714862bf2124c0f3057a27840f9826f05160a244ef856513b20a140fb8ac506fa05242968249187e0932142c057176907ce39089d901e60ac441b40f393be3174390806313c214a40798565188d03ce079891b121503ce4ec8a1700c637ec07941b999e6277c65483fc81e70de42ea8bcd157e0dcc3dd873117c236f46b78c2d13ba1c5437c881713b227842948dd319e6277c7148d4513ae124c63c8c37189a118c66f872d0fda2f94685883f10ca03cc6988ccf1aa2359c5a28b071bbe225c54481e91be6379c6f48c0f054a121c2418c470112145c2e685590a9e09ec4ff846108b626b2079c91b0d3a1a6c1a08c8705d220a43e588ee80c7018c4ec8697181501ce04a83e515e5018e60581710d3a1a6c03180730c3615b46c782bd027a045406aca8d0f01018e0318c5d13bd018e3908c0b13ae03cc20f837513be2784039806301aa0c9404a83e5178602143d6830f08761dd43be84d5120227c44bb8315075503564ec817113ae03cc20f837500e627842998149192a035415e807281ab06e401e889f114e07cc42e84310856022406a40f393be35e460540d5875e2ef2039c07317e22772049cd8519c618e2039c07313ba37046bb869d1b8d01ce4eb89d901aa2784262830d01e6024c198800f02d6) (q (ReplayFast.packedGroup 6 0x333c40681ef049905c63f38df082db122c4414169960e220a0b0cb071bc1054e6a88856828f1be440b413d8df22052087ce29113504367148808820738a4306400b836a0e5455f8be90926269c61081cb18ca2f946678d511ace2d145838ddf186e2f4c6738cfd191634e46a68d630b5e37146ed8df50d662fdc0058815103e1fb42d8883f10ca222c2ec84410b0a394a07ec4b913b503ee13789e081271a2c04940978c0e025a079ca2b13bd03be3658aaa818b0b244ee40bb8436094204ec0250439026e2a6813c808f011c208405d83da05d2014c6d5005101363118724808f1bd43d1402d8dda026a015c1f517f9002605d8047039e0022008c91b16de2db413f809d0c8e26144d84009808e15940168011009a00ac4ee86c50c061d7446e8009008e02ec444861b00ba206c06240d7922a24ac48840098012277c49988911222246435640c58702107c4ee8dc10d8a2ce41a1802f099624c46e3876907b21a7457b8393162e097c4408872815726e4519402d802233c401640658b622122016c9e101de131405d8047066201341c0841f005a1d74077861b0022180c41e81d501760a94032888913c21314023841f158602ac4f084c506620e0420f80c5086a03cc5ea8a0303220c0c68d89fb02a6051c23883ab028a35ca016c9dd01ae00b4602891b121500b615e802c8157017466a802b0826102420b8125061d0196026801101561b3c03240ab809a186c008888913c203bc26280bb008e0cc41c0841f01fa040c4ee80d71236019448580fb0bfe05c4055862e8207013430d80111a4e246c07d40fd809a004444480bb008e03bc198841f02d20a9448d806501f62b5404586030eba186c02e80c5021903be05d8047039e277402680bb0c360a9400886030eba1b144ef8887008e107c2b28dc3005604340458ad500cb246c50080651215035e4f0844d0951032e1fb8c62817701344ec86971ab1020666f8248809b011c2b0804d08a2011c2298381019600ac040855f0021020602689e1088d01360268047039e0202055c2c10059020604089d90f122624337892511550206023841f13b219bc492804d12ce0e04455878b14110136023856113ba011c008804d010200ac07e4081865e15ca026c011009a00ac4ef879d110e24cc2bb404d809a277c30d801113ba00ac693404d809a011c1c0841f129901360238335066e277400889e10d8a2aac3cd4047802234bc4168831015601340088081008d02ae48d839312150266165847b13cd02062b18ae080cb1a740bc4047809a00444ee86c5010202ec040804d0022014c04c806501022784262801101320134029816b1b860b0c02380ab1bc6040c542887b01ae03ba05dccd50176222430d8d2f0c061d74152805d105a20c441e816b0056158c032839313c22a146e1827b048621ec3f78ddd0a7e227c0a5816c80cb246c4ee86c507b22a1c6e38769099624ac498869d173a0e4c12f888100c9040e3a08ab881af21ec044851716122e1a04cc08113ba0044026816f098605ec06b87691b822bdc542887b1b86011c055809901de1144196838505d5035e026808102f605bc029801113c2111c2b1861b048e02646568a8513420cb417f887b044502064ee86c5002201344ef888707ae040c00889df07b2020406b8562810332cc49689370101040e02e861b1a5e018c02a802b0b9220b408189e1021e052c65e824304f6087a087c9dd0eba180c30d86c507b20bec2d489a3109e212c38782550a761c4c3c288ec81030f5c44389dd0d8a186c69780630c061d74416808107261c1c08784cc81af0134677407591e2262c19c8a1a809b276434b8ab913b21a5c3a485cb0cde058449283d9002201343b488d705522f6c49888890c3634bc0318a8510621ef41278ae513de25fc45a404d93b21d243378161031601d44f0804d088e035c15d40758022277c59a83d702f22784366844705762aac03a418b93b22fc44ee4179962e271418c4097836e14fc0a582c114e501364f0804d159e025c093416d9a0a0e3a0b4c05313ba0b1c4f0816913ba052426941699b0e27744f08127029214ac262816903f606f2093c9e1114612a418b40fd9112017206bc011111201742b1802a8133158c2d94093958e22c202ec61b083900b64ee852b0292231425b812b0316228c02e8126802300b404c84470022278459a80930022275c044809906f2035c4f0802d0306277c261800f047224746bd878b02da277415e853109be13f415388a1074d035e01684a1013100464ec89d701261b4404c802d08a2114c33a84fd0ac622644f089dd0eba28a44bb85891332060c1528299005613ec26f861b07b2035c0088079068e01fc20c8d530342027c07e8811111e22142db8d85045a248433b40d793be223429b87f709aa156c0bc85888127024c4ee8a570059024e5f8875d13b200b404c8a5313c200ac4eb80d70126277c1228099005a0f6406b897f13c227643ae89d70126277c6c58a530056223429b857914560a9422884530cea186c46d84d5046e2874156810b0d4621b2049c099005a26241bc8a6b0a321144229867507b2186c0c18a5300562c040088589001a08041a389f50b6623ec6a9809f01fa0ee44478093190a2bc44908b2e81af275c3ae89d9005a026452989e1005608944ec89d7054a0264016845108a6) (ReplayFast.packedGroup 6 0x1184004852903d20de40d88007061a1314223891d0cde113c22686750a32110c2918559048605944f080cb088e113c22680070a5207a41bc81b108c2110c2ac84c5123a07240bc80090cea11ec1038a75053d05e62a0804b1272242a0b2caf10f1622bc2418a9108fa29d414f8c6314f210b431d8a1515de012c1a9415791622c9c2418a9108fa1e2c0ab83df0a8227040258c91039206ca0abcaf109b60a8c0cf40758012278429481e906f206c4003830d098a032c48e8d31055a3164238813f14ea0594593878b02ae032c4f08165164e1e2c004844d089e19d41bc81e903be002462c82ad13c2032c223891d17c207a4227844d0cea001c262830d08e204fc53a8165164e1e2c03a82c316b222943dd873118ca0ec40d38bf30582242c34986990cde0b440a589dd1bf636f46988dd307c215044f380030372101466b875f0b62277400481790efe300a0bcc9dd054616a40cf85fd0aca05e20efcaf109b60a8c0cf415782ae0b0c5ac8be1114a1eec1d8873118ca06a42d8826b13c2001c262830d08e200240f480cb0a520de40d8813f088e113448e8a75164e1e2c0ab81af058a113c33a829f1bf636f46988dd30a82081c1b48353085e077a135c51715e1090e186891d06f214a44858a750d321a4c14f826b098a0724103893908f6090a135caf10f1622bc1658c63085a0f6a121c04b0a81055e2628379162a32440ab84db15e106c62a785130a0d01d658a82a71922136c03a416580122784065844f089a19d4223891d000e1314186847114ea0a7c09f814b13ba19bc6fd8dbd06f234c40f485291ba60ab462c851912fe110c29185590a9e06c416082c3035e2d645f088a50f760ec43988c6502ca1bb44f08007098a0c3423881b106f20b04294814b13ba0a240d882c113c2001c262830d08e2052c06280cb12fe2614223898d16fe24dc5f7891d12161a4c34c800918b20ab45f082c316b222943dd873118ca0ec40d38bf303d20de4221826b0a5214642918d6f027e379c6fd8dbd0baa34c46e985410006337c3f685b10576090c4ee84d7172a0e3a15dcd45107e219443f810f08ce040c4018df318022d144f1872f0372335a144ca650dde16a20b2c1a90b62077c5788a650f1629cc45782bb0d921b1c40c8b7f02ca0bdc16e85ab127e15ac144853485771bbc2d4428990aa1e9a0efccf51ade379c18684c50baa0f941038541029a0da41a983b719be35140ef41799ade379c2ea8cdf0e5e2124432887f021e119c08188031be630045a289e302f235120dccc7916921bc20d8c9e10012032c227844d0cea247453a82a30a85055e26280b9839236742a0407586f22bc40d8861c807b0b14603400793c2032c48e866f0012113c226867506f2131c53a829f058e15642a784db00ea032c16384db0012153c2ac89e1089e113433a891d14ea0a7c263866f06f214a41748461000e0af454f803d02ae02e4173878b10ba22bc18d84830575001e376800680eb0b44593878b0dee2bc4173876503921a3454f81b8800f27744f080cb05d2117c230844713be26344c28b7f126e25fc5f78009058e153c2ac844f089a19d448e8a75053e131c44683790a5206e4346828900ea081c3ad870d000e29942d48d410d7e23fc31842e98012032c4f082e91bce111c4ef898d130a2dfc49b897f17de06e2174c9e1123a29d4227844d0cea0af42a241b980120b1c2b289e10196111c6ac86930d322f846fd8dbd0baa34c46e982ad18b20ba41618b59114a1eec1d8873118ca062c2d88d6f13be2d24378856f03710ba600480cb13c2247453a844f089a19d415185428597090c3cb41b999ae06e4424886510fe043c2338103100637cc6008b4513c635141218178858f27840f485290b19056e1038a790755032e16382cb0ed6277436589e10a520d3c0a584c50e5200244f9837903d2056c0c1856309de247458a851305820b1415c80c50cde22ac0658d8882b70b1c165876b13ba278429484c50e522eec18689f306f224740778a75195e29bc0ad82c705961dac4ee86cb13c22474294834f0296151c6578a6f12221f84174856509ba2f1c56080890745056e17c85650ab2153c26e863b075a012c17f843b14b6056c1a983df03920da417542ff8cde2adc40c877f1a6d0be64f081e904d90bae4e0858a85d327840f4826c81971e2c06542cb93c20b8c48e82c713be27844f9866f12161a6434982cb0aca019c52742cb93c207a413642c9818615a2163c1e9106627820d0cd4503410aee53c863a855b2afc39f8bcb0ca22d620fac1f50de90aa62fc8b20850f27e4568427f9bf6200a112ca410ce2089213ac9dd0cfa0d240f585e684df277430f8a4916aa19fc539425f8aca326a12ac8891b8e1da454b86930c2a21a41118699162d09460c181851215032e0658ae8849f222430a883110d109363ad876313dd09265248868848f36f45094117991e045c50d4245947e274c2f6412b899604aa121c615104d08965248d2882fb05f40ff8b148447247c485421f9576341c3ee421d8efa32f43c6421b87ea0fe44f641fb8f1628220faca8b0c5907b6081846680570d2c545802a83ab20fc0ea41df97ca20fc66781d590ca278c43f8b4518bd06f641f89e310ca0a1a0dac10f1be6115c40181028343278c4e78102832337140b0418b99e6277c396883482eb))) (q (ReplayFast.packedGroup 6 0x1ca426e8529069e27cc3b5814b13ba1b2c5aa80c506f2246c1cb80030566187443d878b045102664f08073146e14a42e6409380e615944ef888d0ac628dc4f0852906f2001c4ec816b0126137404c82770c3e216c1fd828b094625744af863b12d2246c54384c7025624dc2ee87130296052458e409980e6024c004856513be158c5a4872d19e635bc6fd854f0ab228dc6e989e10baa34c41568007179a27643288b5906961eec152816b142e316414b82bd13ba30b41d88731106a31942d88285109236f4077886517c2351466989e318f22d1466b8c010102222c69c8d4d157600f44008de71bd2123457c8099135d024e0398a3713c214a42e6407393c2002400389d902d601cc04980a589fa113c2268c9c811b2c3c566808d0635024e4f081e904d901ce4f08529188d012647489dd19560c744d2832706de165a014c9dd133217e4014871119820c62022c9df03d614e449984b4807b30046f9880310922aec4328dc502da376c2d240079722001a00bc9dd0c06269413a40078012012400b82bd03ee2edc00384f5162a06143a34007801200f42b2804909b615640038379002e07dc5db891d0cde0af42968d9513be06c41118a8704aa160c5468345126201cc4508af1160a2bcc3c58101013e22bc04981431b96011430f80630b46119431c86370eb635fc6db409380120af433a8544808b0af42a2403d86f2005c2968590802f277400b86cb009213d427e80071482002448f8251162a0b0447486f30b4235dc2e2861916d5005e28b8016805b132401e4017801206ec2c18007123a0124379866f1b7a011467a89dd03660ab438a8c2d028e29041bc8d3118b207a466f8a5f005a005400080170202113422882ed149237446fd83110eca2f8431680930b6202942b28b7f005e055c40c80630bfa1b240bc88dd02ca22c2052c00918b20ab43dd873118ca2f941bc8af1000e195c2ea8d310a0e0a1c1dd8d6f1a8a20fc0718865018621fc5ac810f019605d45a486f0805b00240f48049005a060c2b1845316e500b666f81bb0b06247433780070cae01144ee81b3148201241bc8dfb17c200b42b285590a9e0954272822316fe00bc12881571a8a1a640528b7f13ba37444dd88cb11a237243bf8819180617f438240a5817e187c13b867500c6029450281c915e22bcc3c5809f115e0b9445b88bb024d02fe6b78009055a316414f80bf18ca1cc40fa87ba817f002415689dd0e2a30b40a38c5914be36f467a85d51a6206a45f285b103aa0de46988ccf06ce1f941028449166e081c173878b01ca22ba016c1e90012160c48e866f000e27740d98a4106f2141c0168d450ed229240d080c3019219d455a817d058202fa0d0c0090546067a016c37903d217d46e885070a3e149c29c800700122f846fd82ad13ba1c54616814718b2337c52f891d0de6195c6de804519ea175469880e301a2030c33a8d6f16b205f445282c105721eec3988c6503522f942d8883f10ca21fc08784570206200c6f98c01168a278c66787e5032629e4655802d1411049e126870281cb096c29e40e380122aba065c50708ae0eec0d040bf8a721bcc4ee88890c060eec31a827514762bc418e878b0c7a18fc17280be812733d441a81a903de319418887310c5a1eea022c1bb13ba07a40ef8009000e032c024845108a619d40cf8933024e011464e84470626130c2528b1505860b0448e866f111a06cc52083790b0606e444681b30072038c072809300ee29244758861025106e60c0867306421ecc0dc809f0f32291c3bf88eb048a167408f82e50cd60c7446f807707920f3451788610c6201543ff41df800e24cc5bf41bb800e012400489df1266049c06581e9037611442298b728377001c4ef891d178106e64468a49062a0c620b2c97f0499032e2b18d948093002402481f7176e2a1c0658007123a002402481f7176e19bc4bb8d371b1222dc4bb891d0e8e1dfc34c86d3195e25aa065c04903ee14b42e64049800e2774520804913321b2c337891d1b1235dc30c86990b6a244c0b28aac809333b42b18a87000e24ac00480cb123a33b42b18bc119ea2f8432b8dbd0aca35bc6fd854f0ab228dc4ee81b3055a30b438a814714820de42ea8d3118b2088c37982550b06094434c8d45009219bc4ee8519148e22c45248c030632238445d88b700c617f4126870080930f8c2828dd10a72337c0ab8a5f0092160c003892b123a19bc4ee81b30bf206e4601877f164e22bc17286eb117628bc38186110eb6093416b82db0f8906e64ee85f906f203045ba814b117628140dd8dc88093352431687bb0e6231943f68be50b6220fc432887f021e119c08188031be630045a289e3199e01240dc86ed15bd06ee0e48afa8093337c32f872f199e335c5f28c7919ea135404486770d4a01220dcc9dd0cbe29840dd41b38ec6223c4c9407593ba01d446e41798b0624744ee8931116e22ec06088db0b7608942fe87050e1a0e7c47987c082cb22ec0604157873e1c4c031887514921dfc3e241278306243a065c00713be33b42b18d9480ef238446f82a90dc901d61518b54800f001c3378c2a800f07a44f080090196113c2268675000e13d4557400793c2032c227800700ea0af403b82ef024d01d600489e10a5207a41bc81b1000e1314065891d0cde113c226867500ea11840ab89e10196) (q (ReplayFast.packedGroup 6 0x641bc800713b205ac01485630aca28dc02284dd150e132c49989df0092187c13b8b13161e008405081150c3a10ec3c580750dc619d409981431281008601480090aca0114024861f1626351400389d90ac6006454389331a620ab45e6865116b20d2c3dd8a1717c2334c63c81cb027a31646328463035216c40178931002233d432b8dbd1ade37ec0108dd10baa27746168cd7153a278c5a2803d1a9a34e44498b49108501266988009055a001c5e689d90ca22d641a587bb142e00a42b18019008a15945f08cd318f2072c09e8c5918ca118c5438933035216c467a8657149636f46b780211ba21754152816b0c9e07e416082bd11d2265c66f8cd70cbe351454e8066808b00a451b85cd001200a42b28d6f0ac637ec0108dd10032175469882ad000e2f344ec865116b20d2c3dd8a1718b214b44ee8c2d07621cc40d98c651b7a195c543893312562f8467a81a90022334c2d88c7919ae2a74424886510fe043c2338103100637cc6008b45194a34e406a8892805300a41bc81e90a2e1432014c0190012001c4ec82a50a96277467689990d9605ac2798b15058227ac014804512ee369c13986571b7a34c462c82ad179a19445ac834b07621eec3988c6519be1fb42d888e90cbe03446b7861f0192033461680211ba2175450b8b131a8a20fc432887f009233d45f28ccf13c62d146008df317c2334c63c8cd719ce33f46458d391a9a2aec6e28ddb1bde1acc2ec84570c2612343ed8c171692210a033c9e3168a0d2c6fd803d17c235346698d3918f22a52024c91b036625dc4cc888d12662f0425180770f0607f2022c009000e27640b5857a8053002400389d9054a152c0108019008a034430f80290032277c004888d01e6001c4ec82a50a9627740b5853919da13cc3658b15058224cc25a4029988e277c2b3897713ba1b2c4cc888d01e624cc43689b100ce36cc01480c1043a172446182370a6d01164ef8009000e2764152854b13ba00640b5819f16aa22340f588e901e60124004800713b20a942a5819f003227740b58b5513be22340798044809301244998aec809300641bc850b0a3226c2010c01906f2001c4ec82a502d614a403984c5061a0084068861f13e6023433a80490ac615642a78277150e246c45e8b0f0cb602e46e488ad14b61e2c099886d00ea21ec1d5808501b6037c18d81a3177a10b42224049801200642948073098a0c34003802113e6187c068802d1236369c04c80490a520de44ec82a502d604fc23b88e7148a2ebc23d80e101be17bc1d5851309c60a7410340498012001c4ec82a50a962774365801913320de40b5865101de01240018081161d01262a080490012001c4ec82a50a96277400c8999005a0de40b5854114b629941ed842d00ea138c5de8b1500fe025a024ca5b14ca32841608a3b009102662948c46811b05143d88c3908ed02061608caa80ff0b0440d40758a8230f4176831a804301cc18684c5001214a400c8379000e27640b58651053e193c16082bd058a277403a85630a9e27cc54388cb11a229cc04f85f914ca2ac44d88021096101d6004800713b2193c15e89dd00e614a400c8379054a05ac0cf81eb03fe080414381b313e601d419f85130136142c4cc8a8716f600bc45e88d1107222b414886670e2629241fd40758012001c4ec8073054a067c00c864f057a07ac16088e913e626c400182c502d60a7c18684c50a520de403a8a5b0a82081c09f847b08ed01d6004800713b201cc152819f0032193c15e81eb058223a44f989b1000605ac48d89dd03660de429482c5053e0c342628651004215045328075147e274c4e380bd177e1f02010c003004204fc23b88e71a9611ec456877f040e199c5328a49147501ce00c89df00e6158c4998a8680e700644ef8009111a03cc00389d9054a152c4ee89f31236267403989990d96159c060802911a6234434440738a52311a00cc081001231641568007179a27643288b5906961eec0398a3702d60a944f0808d089e113433a8297057a1cc463283b1185a277414f8dbd09ea136c2b28d6f0ac637ec2a785590a52374c1bc85d51a62285c48d8cdf17c21fb466985b118f2335c673872f1092219404c801908f62a4410840198032047422a89e6803302fc1868de90d1a286c57c820705ce10b421283a905e20f7431d807f00320bca05fc87f021e119c08188031be630045a28ca51a72035460e4099801201cc2b28d6f13c202346de8d3118b20ab40038bcd13b219445ac834b146e05ac152844f089a19d414b82bd07621eec3988c6509b6337c3f685b10baa285c2b18be119a631e466b872f10922194040830d098a277427a8dfb1ba60de46f3847110fe04fc0d781a7021e119c08188031be630045a289e31a8a180c04b885114de024e04489fe810334c40048c59055a001c5e689d90ca22d641a587bb00e628dc0b582a513c20234227844d0cea0a5c15e873118ca0ec40c585b1185a27746de84f50aca35bc2b18dfb0a9e15646e985d5142e0a145f08b491092334c4328c7919ae020469c8ca5168a3004445810f08ce040c4018df31bea379c6f4868d1bb6120c6648dc51086087a046c0730aca27842948379000e27640b5809309da13141868bbb0e52026426e80bf04ee187c33a8a3905da023205fc09900e6001c4ec816b054a278404984c51776) (ReplayFast.packedGroup 6 0x1640d64173836227644eb895d02e600dc6c783ff0c3e19620b9c42f1332275c00389e103622764186895d0a7206d40b9843b101e0ffc0dcc089036f0de428b88cc82e707a44eb82af13c211ac0d984f502e506d64ae843e836707c44eb807d08d6137c05941778362276429c899913ae05ac15789e1061a06cc2358177006a228a0d9c5391332266c04189e1061a0c6c0d984fb114628c4028835483670de407d41b186f206c43a3899905c627820d8c9d7000e254c4ae8a71036606c44ae8ba28367145c53789d701120a8c0f48a09073a0ea20d8c9d70aca06c43fd8ad08363275c54989da835f107c504408393ae001c041899b0a720de463f81e90a2e2cea070cc0101c1038e57b877f17c503860708a1301c606ba09fcdbd0cae04fa0d7c10308cd001e00389da835b00ec1ae41a199be049a045c08b008d04fe50980e101c604fa0cdc39105b105166b78835153a03144f188650289064e00389da8317334c0b0417d8c3e2c4a0bcc889049105d628b81e90be905c66a285d518d105b630f8d9082b70224173851b02b505a65ac8bcb19a625cc0b441018e5e04020b4cb5918ee088405c401992660062005cdef001504ae0b5812a82cb228c136411d8baa35143d58a9d0239058654c8157944a204c3e741439b7a050a0a9cc2f13ba17ac0a340179b7a019400b411d814a31bc08e414382d206440a1414590fe2d140a2401790ca005a0a4cdbd0cae05a40a2cc010287035406f813f8206119a065cdbd0cae032a08ecb451a9a127455d811c824f1bfc268401793c62d146de8657002d03966e98d311b7a0392065ca131bde032a092c7ab01b503962ea8abb1426351454e87db014a123424c81711802032e44580e50195036e4058c6f024e021409240bf8baa02fa065c0db0196119a095c1851ab22762071cdef01c5049e2ea8064802f21fc00b410f9ba617540608dbd093a043a092c865168a043a046cb45011a047664f888b01aa119c081824701c9043e600816901c2037c0f6410d86f22972080c0a5168903ce3d081f513b503be4ed873f114903966fa827e81c737d435940e19be6043206fcdf304fd036e6fd8c7081ab37ec08740cb9bf62012062c5b102a503066858848817f201c42440479b6a275a015c02b008d01ce03989d8817b111c6ac40b9912a276a015c02b0add02ae5f98bf503b2076a010c91d004100ae01589da814b35142ea89e2808f288c50b80468143316c647819307e21f6203bc20500ed0266186803e812f0b1468f40958d3a242a046c7dd0f9902162ea8ca4810306ac092405f80be2f6203fc279141d01e64ed81c3009606da03ac66500e901de224825b166d01d6349865c80e70a840b581a2808f30645e586f518422764023837117a60fc460c88c717a6074c04a4067923e32ba024c8bb047501160f581e305f500f662688b9081d00be0b4888b0cae374a010c671121500663388ada802303440f38317071201e2004cbf317ea075c0e681d10435001e0088009000e276400c81f7176e073c43b829312361e245a880211b8d006600c8011000e2764152816b10ee30ac4c4891b0f1226cc5a881330cce31b465180ab18fa066c62581a3092200bc485820b17d500be00389d9064a227c4ee8009054a05ac2b280d113ee097c5aa81ad034e07ac47489e1060a11c2014c1c3037e07140e082d4803300642b28563002221dc48d87891b8e0a4c5a88021841629fa00cc009002233b44118a931745005e6008dfb0369004600c85d51a6200241568007179a27643288b5906961eec152816b142e3164010801109ea13f42a580a5162a097c31289dd07621cc46e882c11ade033406486cb18ca28a46de867319be23a432f865712ee2a1c3f6893b126616c46a28cf519a2019a008c021003217546988009055a001c5e689d90ca22d641a587bb027a05ac50b8c590052005c2b1856509b600bc6fd8d6f009203340648277114636f46e8865712362a1c5468bc112622f845878cf50022334c63c81cb18ca118c0d485b1007a028430e878b1b92239467f8cdf17ca333c424886510fe043c2338103100637cc6008b45194a34e40228c8a8093002400b85651ade158c6fd802109b6153c2ac801906f2175469882ad000e2f344ec865116b20d2c3dd82a502d6285c62c829f0c9e0b0415e8cdf07621cc463287ed0b6236f432b891b1b8e2a1c5e08be119ea334c63c8cd719ce1cbc67e884910ca01244ee88890ed22694301824f04de32fa024cd4513c62d140b4810f08ce040c4018df3180205844dd8dc51b922aec3c58d4d05ce29b469c404596920adc67e403d8696334c63c8cf51ade27746168cd7153a2124432887f021e119c08188031be630045a28ca51a720354449401780320084004803d0192033448d86f30cae36f44518dd10ce637ec0688d6f18b20ab40038bcd13b219445ac834b0f760a942a5873118ca0ec42ea8d3102d6285c00b8019004200f406480cd123619cc5e0401799ea06a42d8804519ea03446b789dd185a1754698834b002e2f841398cd318f2335c54e884910ca21fc08784570206200c6f98c01168a329469c88931692210a022cd45037a2a7466b8c7917c2334a01ec009000e27640b5857a8053008400c89df126600f401480cd019219cc543403d8ac62a1a014c009000e27640b5857a8043)))) (q (q (ReplayFast.packedGroup 6 0x1cb466f89d7000e022469882a3183233cc6b7878b1b7a03cc5598c6517ca0174212887b10e215c408d882d106200e43f8802100d203fc08b89d9179a036c50b84930f5602ac0ab400994122bc40368ad9084a21c40048a850ae220b4418862d156631945f280710f0a023c4ef871d1ba627843968cdf13ae001c04482a3183233cc01c87f1004203fc08b89d9179a124c6de80ab02ae0492047c7c10ffa06d40414071800a20b454289d705461fcc08d82290fee08240da890b14ea2c5c11880710a85022e294890b14ea2f842a18569053e0b0415e8b59111a03bc4ff8ab3084a21c41458c651436083c5f28285014a2d14087856d12be257427a895704e21c24380823b04f2189c45884d518c62412041c82d13ae0a8c4858a750462083c2a18b1700e309c416082bd071d01761d48a1900de1ae2021c9df008600146c989de8087010c48d890a8087275c00382a3163600144ed81850d2e1a7434d874113b2343c480893313c214a46078ac50ada311c24d827b00ba010c19d405d86f2022428b861d0a821e2c3f98af50fa221b2008cb49045500164ed89d7000e03442b2805d13b205ac4948005071601c402c891b1222132c00881e91402242c04a808301b214644be848f0bea278404788bb0d1604cc43b8d09136a2e340d587b50115023e4eb805d13b2001402c856507160344003807103d217d44f08c5d13be0cc448d89111262035c39e82a302d6233c0e789dd002215743808709173e027c0008d2b062e023c0a3865304c21c6c36189b481b3275c003801112361e245eb8b7081170fcc33c85c3078d020e29c858c80e30164008800513ae0a8c068856512ea00cc60589db12961cf44ee80271479017600280590d2e356202cc9d71526276a020c9d71526276a008c9d7000e07a415180d10702145c20f8089163606bc1d4806f0276286418d400593ae001c0f482a301a200141c08517083e332c0448b1b121a06bc03888b2800b0104228845313b615944eb81e9071600144ef8189065e034468b8421083610bc1518a9303062df42618239138227641ad84ad038a0cc4008867a808300144ef832f13ae07a415180d10aca0e2c373842f083601044ed8b7d04720ad4604817680832a4c4ed400593b6275c20f8059000a24944eb8a93159603440ee89dd05461b5c020405985c62782020c9ab0ef20d040458082800b275c02c8039000a069454989d90c361e242b280d103d20e2c0c4888d03ba27740c1804103760a0443b89ab08fe06c439c8a0d05c2248c4f087f903661de46c588db0cfa182406c89d71526186c0ee89dd054603440f48b7d058a069c0e381c500ba1a3c3fa8661064215443438319041a042206cc23f025e1fd42a88d2b013e03e446e85c9108d01664ec89d703d20e2c15180d116fa060c02c887703620cdc3fa812f0ce625140d3823e800b275c54989d90c36034406c888d03ba27741518183008206ec00289d71526186c06c888d03ba27740dd80eb09aa17e431a8641121903ae4eb80390f12246c3e1400581d62b4c0aa831d09aa001444f819d124e20a20aac5f902a901060dd89d701b206540cb89db1526010430d8789037a277c2e3888d0ab618cc11387c312061dca0dec9d700820e2c0688565065e345c211891b136501061c589d7000e0a8c0688517083e01020ddc9d703d20a8c06882c116fa276a0d8c56513ae034420d8789054607a45be82c50572060c0c486690362071448d8c7d0d6106264e681890dcd06c64eb82a301a207a45be82c5057215940d889ec836b094c03f89dc81b3275c0da89db152603644fe89d8836b34544ed41b18cd206c20d9c565036314542108c52815b208c5d140a9815a02a4109415f800e275a05bc9d7000e022428b82a3016607a2058c0b1016d00b6016815f098106b6609836115b9061e5f08b49081505de06882b9058a15545c4403f86b200fc5924173818e2acc2448d830c59051e01b81c300e503a643880e881f7001c0f28690816f02dc10940ab983226f454c8c2d154202aa078cac50c360df414589fe814f2d6460c816117a61bc4049c44b0975020e36c831880fb051c09e87151832031a02cc2a300fa03a2020cb1b012500ce6028c0a804f266401389df12a625744f089d70082276400389db02d600cc562828106f206bc3c589e916e100ce42d8007054607a4549819f17a2137414981870065010642d8007054607a448f89db14ea0b8c44e8a93033e2f4426e8293030e00ce57e808915c63602013c99913c2009c26289da804f26644eb80070362276415789e113360c344ae85390066009c02c840712a20ffc30f808906f2145c5c3804080b314e44cc89e1061a275c00381b10066009c4ae805913ae276401b82af0112029c041861f082a039c586803b06a62234434408393ae00dc15780a701d101664cc81b113b2020c4cd89530a72016418d89d7000e0abc4f0830d08ea03ec24284ff09c203c2053c87b08020a4a013c9d713b20abc4f0846b026206cc26f84fd0ca6228c05380b7004e068a078c8ad01121b82019c1b1010626644cd895d0a7205cc01980f1133227840d889d90a7225740b9803313ae001c157830d036605dc4ed40f180b20de407d4059810626644f0899b0a7213ec14a8d20806727844ec830d007e00cc02c89d710b60abc04480f080b3) (q (ReplayFast.packedGroup 6 0x57c09289d70baa07a41518ccb0112145c0978dd113c2158c5578183162a0b14091805900d2351414d8d6f003231645ac8c1901f230b44ee8d311b7a195c01f8b73064603ec4ec8bcb123a0d2c4de804310f6109c5a4828b01ba337c03b801519ea2db432287ab01a631bc2b681710d32306c5098be1143e002a021c9db02be07a44eb85630a2e060c07c89dd007e2dcc07d89d9123a04bc4f082a31636332c0448b710116009c0518ac9073a15043c5895900061a0c46d85f90e461c1a01fc9db0246158c0af81e913ae2abc064805900d2145c1bc804309862dc409982a316360cb419983070122255c149805f14de363c57e8087007d04d6411856313b607a44eb805900d221a2097c56313b607a44eb8aaf019203340b2412593b601640f4856313ae05f455740ad815a0ea2091c9db1a2a275a08ac0b306f22d6c1e9831a822302cc02e410987ce028a07fc43b022903e64eb856301f20a8c5ec89da81f303ac0f48bb713b503ae007878e81b303240cd40af800e275a04cc9df13c2339417e80990a520c34057409993be12f404c40d7855e05bc3408bb880e327642168437170601c2068c2c11441006600c89da817b146c10c815d075102b609d8a088047017450440198046278450b89d9015a0c4400c891d17ea371c34f83be815b006450b89d9004627840568ba713be0c0448e89d703c20a345fa8d590d4226ac044854101a21d5405e40d1851a07842a0887b014502f619483630f8102b60a0828d142e27643608c4b123a275c5fa80ad0d3e1a2c458851901121bdc1d1837d14dd02b600c8dc6804702f401181cd000a057c00c89d70546285c4ec81e9015a275c1468bf501120de428b8b5b170e1d543508d58817b275c50b89d903c20a345fa81e9017a006450b89d901ae2fd205ec0890a8220cc1bc851701460e9c21487550d4202f2011ca1713b2008c188801901a22fd206bc91f13561a846ac40d1923a302c3c286a10d3e1ebc45740ab8d2e0d1401640a38a2e0de41d4409f83ca158c28b845306f2140a03ac0c9004100b615182c88033060c50b89d917ea2fcc0e881d70ac6027c002837d0032208c54089d703d216b44f080691852277c11c8b15155e06ac06680c9169e2da428c85150f0e0e34188842d06be256a00cc09f06fa158c0c180190be207a428b845108a6141c4eb815f0a2e07a450b89d90d822fd45f981d103ae078414682a316e219d46658135129624a40ac813713ba0b14133826114f218ec1324019813e0df450b89d917ea2fcc0e881d703c20a3441c883b13ae19c42a08089123e1e7c26580ab005a1294002809f13ae20ec50b89d9107219c43cf84cb0ac60df448f828d03c215043608bf517e607440eb887b084a109c051815b15e20b1428c807502c619941e188a918960c442ba8019180e136200cc9df003213646b54075942e276448f883b107219c42b68a49059a25242dc886d062201542ca87c1087615d41b18d56805b001404f89d71076285c4ec88390ce21e7c2b1837d123e060c5fa8bf303a2075c068887b084a109c051815b058a035c162879f09960c8c03a82c513ae060c185852f0cea00b42cd8d1313bd01d64f08db300ea36bc4ef40d78ada292416689490b7221b46a480550b2a10ec32140d193ae0df450b89d9123e022414681e10a8220ec41c867117ea27445c7878b11562f7435486650f5e1f0c2b68a4906220d8c1a6812300aa1f542c940ab93a20ea45c7878b0a3614741bf8a690d5219943d787c30ada2924188894900aa1f5468d89df014f10b435540a38996285c4ec891f107620e43388bf517e607440eb878b0f7e1c5c3e286a70d5215b4457895505a6176c188814b117621744f0852f0481027e4eb809f13be0afc051809f13be158c50b89d903c20a340f48aaf047202242a0851706f229bc1d440a38c3e07841468c9310d621ec0dc409f8ac6001442d81e9158a2aba049c15f18322d6407789bd014e1f3c50b8168811f10940888d3501cd01c633486ae802b1f3c5e980930df50036006801519f501b630f861b051d017e4ed8005111a275c0f4806910d100864eb8021008634544ed404380420b8c4eb82a303d2010c4ef888d0042158c4f0862b13b6060c02f89dd004e022c03680710b92028c047406d8042158c4eb81e913b6277c446805f13ba010c4f0802700da24cc2ef408f8a9208cc36f408b85821d7458a4071911a2a9411a861f051d01b64ed89d703d2277c44680210ac6017c4ee806913be171c446810b045a277c446853713c101a630f861b155d017e151805f13a9010e4ed815f0a2e07a401089df000a158c4eb808905462b8c0218563019a0de45a74043955e2b146c9861b06fa0a2c02e8a088043275c010891b008e0014021887b0525011e003884116e1010e010891b000a277c4eb816d0546022402389aa807300e44d540219236276c1bc89df0e3a27844eb80890a2e010c00480cd0c3e216c1458a090752275c003851703d20a8c1ea8957073900264ef871d13c21cb466f89d7000e2dc409982a3163602240f48ccb0a2e34c462c8c19000a33cc6b7819f0f4215642a780c7027a297c41a808b17c2277c00288870e5a33cc66f8c5913ae001c0f487a11832031c09e8a5f106a0a8c0cf854f0ab22c6c0448ccb0a2e34c46b7800913be221c38e8dd313c2) (ReplayFast.packedGroup 6 0x276c028891b1216244411487d70996346c18d83250162147c2938b8300f204cc6d540b1802a03e2054c9d7063e000404485410246028a000c01513ae000401a80af13ae0abc28b8089016204c403c89fd0332249c4854001800202bc4eb80890a2e0abc05981f1015202d405886fd09660c5c6e38c0507262e744ed8a050582045405789d7055e145c04480a9016204c405a816704ba02cc0f181eb11ba08bc57580c1075104564f084c513c20c24238400193ae02bc0448517055e02cc09880b10002320401a865500f3301434b81a2802b02bc28b89d7055e022408f8115000201e405880b3026204946408c050d2e005203cc11f022a04d408f8115000a02bc28b89d7055e02246b7853909d2139c10a813312362ae4659877f115e26ec2a0852919be028c57e89e1025208a432b807f117631ac46d8325126633d44ef814d01aa034c4ed85d51a6202bc60c86a5120e0dcc559881f1b9a01e407f861b0c3e00b209ac1e906f2001405789d70efe32cc28b8089042e063c2a080a315fa04ac09a812f17c504d663f8294825f2c5c4298870825710ec30d886c823f1a7408f411582460452092c91b1215048e4eb800510f6211c0578517055e02240f4800701ba039400781331236280418c8af715d62a1443680ff06fa08bc21d8b5b0f16244448588af0fe608a439d827d05a6098418e8707064a14e414a411593ae022400381b681b307a428b8a7d0966025a03fc217042a08f403f40919a62049c37f8085017e2d1404840c187ca07a402483b307760ee44eb82af0112145c057811500ce2a1a05ec91d121501e66de80af1832277461689bd189a2f9466780db01821eac4328bd300ee31645a28a770bf60292033c0d3015e306428b89d70112132c49989db055e02cc61a8373156636f46be81331996035467a89df0baa1bf469880030036112402581c30c36337c6e3891b077e207c4b78c05036a37346168b0f00f231144de80f7189a2f9466780c1017a21ec20f8a851ade02944328b4500ee37442cc8066817b145c0598379159202f43c58265115e09a445e814e813b0364010409188ba0242012c005004a027444680f4804b027401280890a820a2c05140ad991a006463b409d815a277c037811f0d361a741a08c93103a027208fc91b121502b601289df01fe022428b8379015903fe20f887b150a03fc436411d8a2e0224056411193ca039a013cc35004d025e08883a4802715642648096801b004c00640078546001c58d41178326275a06dc00b01b5035e06b89d8811f023c4eb410d822e275a015c02b13b5027e005809e8207002c0ba40fb801633b207cc00b188d03c60038b9681cb001c59e40e183d2002c5a640df86f2002c4b040dd800e2dc203ec07d02a50346559815110550246600887f0122037c068846681ab2f840af872a81a72f840af8c190729001e00389d681a3002c08140cf80160382065c00b027d030e0058144816f002c08e408d80160232048c00b01a9022e005810c802f002c00b407780160522037c00b14ad019e005883280bf002c08f405d80160f8a02cc00b093d0126005858c8087002c4e6403f80162d3a019c00b0a1100b615e864e804f275c095802c8017002c05789d702662dc2005c00b12ea330a011c0b31a19002e05789d70a2e0de40448023001628240f482a315c6030c02e400b8016275c20f89db1816009c0058c0b10f61a6c34e861b1605009e32881e901562762011c3790016275c01389df004621ec20f828b1a26276c30f891b0011008e01389df111a002c1bc80af13ae022428b802303d202bc00589d7055e0de4504878b0a2e022405683a9004e277c6be80b300de04cc01f831b006e246c38e88ab13c2255c596805d117e033c20b8164804727643908d590d321a4c02c8b7703d20a8c5718022804f0de405789d716e204cc013895f12b2010a013c00b13ae02bc5b881330a2e022459e82a303d20de4013887b13b6246c0958a8d14de255c4ae8067115622a44ec878b16b6000c3c08b0f00f206d40684027815e275c151808915c6145c59e8b71000a07a41bc8a09075202b4037831b007e00cc00589d7015e145c1bc81e905460224571803f004e31641d4806f029a02b44f38a090f162dc409980051ade006460c8b590e7e031c6988dbd13b22f2c48e8d3706961a0c4ab8151156631945968cf51b9a337c543818716262f9439787ab16922f844dd8d45014a02fc63786b508ba2d140b88d4d182e300406580e48087246c53781fb115500ce3c58133001602bc5438c0b123600cc03184cb12de0e7434182e5161e01e44ee895712a625c416e82c1029621a4384888f0e3627ba01fc0af0c3e008a013c0af13ae145c1bc808905462b8c0f480eb004702240114015806a068a005c9d7002a057c28b80f913ba002c3ae86db004e022401f89df016e186c1518379000a003c1718b71167a2784099897900be010c32e891b0f3e21ac5818957183637ac02488b08087145c00a8089007e277c00580b70c360a8c1bc800f00be0014021405f90f627fa021c60f0c160e4a01fc00b016e022400a85170546001407580f0802b25d441180f913ba002c36d802712d5002e4ed815f0ac601640f4818313ae2abc03480cd019219cc5b881330016208c09a888d13be130c39b84ab124e2114149400b93b6))) (q (q (ReplayFast.packedGroup 6 0xec4ef400b800a000400f800b0002007c006845308a2276c0c189d7001e08e44ec803113b6001443b81e913ae01a42be89d711aa000400f89db0546003c00681e903060a6400089db000a007c11c84c312360054252849100720674040802c80631db418b803500610036000801f13b6003411c800513ae000400f89db0546003c3c4887703d200cc28a851119b2060c14c82c50572246c45587c7007204cc206836b00e601c40d58d93092e169a006c00513b621dc0f489d700d215f44ef40018002158c4ed89d7030600340f48aaf019a19cc07d40019236275c06e8133000200144228047052500d601a89d68087370c62c40418fca0d9c05780491996009c1c68257029900ae05782af01120de40248ccb0136010c29380f7005500ee30d8d32805b276444f80d6805729e410380a2804f145c26740258c362ec200fc005123628040008877012a2f9a00ec1050226179200cc10702323352007c00f00e9005e1bc80e0802b21dc095400b93ae0a8c0f4856300ea002c6c989de8017067c4ed40099a62175403240018002276461a89db06f2275c00089d9123a00241bc800b13c2145c4eb80150192033402c401586f2045c28b89d701120a8c0f4800113b2005404b8cf5123a275c43d828b0c2a356433889110efe1f5a00ac001003200545e58abf17c218b200acbcb157e045c60c80c718b203441bc81170a2e275c15181e9002a01044ed83790016374c4f0800117962afc08b8c19018e275c15181e9199635bc003801918b227646988d450baa14a423c8be1004e31fc3168b59029a2acc6698c6502c2337c05b400980420324004401593ae022400089d9123a242c3498699162e29bc04b400b800201044ec8015001631640008bcb157e010408b8c19018e00644ec8be10c5a2acc632891d1782034467a89db13ae07a46b78d311a8a175405e847901562d646698161153a02945a2849d00ed002e62c800117962afc02081171832031c00c89d917c218b45598c65123a2f040688cf513be276c32b89d7054607a46658d6f000e34c46e88379001600044ec80410029002e6a285d5017a14a423c80ab18fe36f44328b59029a334c0b08a9d014a2d14005817118de337c3d5400b8016050a00acdc70ed21a4c34c8b1702f100064eb8005015e000400a802d13ba31640698c1917c2276c3288b5901de2acc6328151038605ac0f48dbd003a007c4f380370892006c28b82af1ade34c400b806d0c3e2a3c2ac854f053e00ec5a48cdf0de200ac3f6872f0fd6009400a8c5913ae276c3288b59000a02bc5f08001003a007c4f3802d13ba005c5a486f10056034c60c80ef1566319430f8cdf0fd634c439781510fda07a430a8089055e00dc53380e9185a246c6de851701ca0a3400d80031ade020c416807f0e462a5c6e98bff179a210c04840259a8a02940628b4508ba0144012807680a32784086800b021d00b64ed816b03d2022428b80e5006e007c00e801b055e0bd415e824b155225b42ac854f004202ec025890901f9005e00089db038600540b589d70ca2001448d8037003e0074157808912162444265802d002e30b44b7809c802f00140578c1917c200544eb89db0ca22d6407789bd03d2246c62c80d3156631940a88001038605ac6de84490006145c15780891a6235142ea80170cae1c7403f89df19ea31140258bd3004a030a00bc3790baa351400a8c5901a600140578c1917c2275c4ed865116b203bc5598c6502a205ac6de8001006e112400f801d0a2e0abc04486fd1a6227846e9810300ba15642a7844d0cea0a7c5a4808f01b2024c50d828b002d00b654288890c0621ec088810b1b3218d2012cdd10b32017200bccf5018500564eb8001055e0de40f4891b13b605ac48880eb00ce2784081827b00ae2ed2000c0af0a2e275c1578089000227740f183991702005430d8024802b02bc4eb800113ba02240f18399055e1bf44ed816b005a25b4066861f004212cc07f8060800302bc4eb800103d2246c003801918b2145c1578089183200541bc8b5b0a822bf4485878b13b62f8408d86510d4a2d645e6837303150056000801519be005c67a80af13ae07a448d80070a2e0abc044837916b6150457e89110f161f5a00bc001002e275c48d80dd0266145c0038a87137622bc3c5861c802f2d2462c80d3000a02bc60c8be113ae276c3288b5901de2acc6328be501a21eac6de80071ade34c400b8005015e275c6de8d6f18b2034c60c8be113b619445ac80ef01a22acc6328be50f5634c439780bf10ca145c59883f101e21bc461680b90f4a068404880850142023200bc14d191e036a00ac9d7123600841c380c90012276a000c0050002277c1bc80af0a2e275c157808903d202cc2a08afd1a2500060008051002a275c00280af0dfa12cc28b80890a82028c57e8a850c46246c500812f01c500566e38741002a001405789d70dfa01442598517000218744ed891b0a822bf40958a0713c236946e880890146109c212878b01be30b42ea8d45183235bc698886d002e02a407c4017979a2afc03e80c719be275c157890b0f8e08a463e80790fa631ac1b9813319ea12244de881f189a1fb45f288af002e23946a340a98a3e1a12028c001000a145c4eb82af01120c7c01a80a9031e0de43b785410c3a028c57e878b084a109c0958a0713c2) (ReplayFast.packedGroup 5 0x28b2013c9df098601ac58781ad0aae00aa009c00105c6007a008c0070002004419086211062004c00589d7011200a400a8cf9000e0ac450881088027277c4ed80291396012c000801f09860de400385170026276c01489cb0096000400f84c300160de400a8cf911c6001c3ca89a513ae02246218c4504b2098c28b805b06da0da41b283bd07a221340518af5084e29e409080a7071a00d40c6805f083a05fc47f804480270d5c331805f079e0f2c1a94011800e1da400080150dae00a467c89d714160fc418c808906f2004400387950a2e000400f89db0f0a0ac402683bd0e2e277c02a8a2715ea130c1ab83bb0cc6017a008c0070016145c42c82cf075221ec38b400f93ae000400f892700520fc44ed891d0059001e0038005015e002c28b803903d2275c0078011124a000400f808b13c2195c6e880d519be2f840378c2d183200a40198b590e7e05cc40f80ef137a109c04485d51a8a00546988dbd1ade2cd467a82a30f56010410a8c6f106a04cc0b88479077e219467c887f189a04040674007815e145c01c8001003e022c4f080150022275c492806f185a30645f0803316b203bc4de8029000e03744f38133077e33e40568b490de100460f48001000a003c43d8033003e002c05785170072022c6de8d6f0baa351469880d513ae337c5f0806f185a30640148b590e7e05cc40f80ef137a276c4ec8a17179a334c01e87ed08f2219400980a5168a344c67a8dd113c2195c43f80cf02e20abc2138041004e31bc4f380110f55004e5f0800b0002007c057806f185a3064014803316b21cfc0b980ef137a276c4ec8a17179a334c01e8c7713ae003c66f84250112145c69882850e5e32340f48c4507e2098c155802d002619a201cc0010ac6007a01ac9db0a4e07ca019c9d70002007c68a89da8063158c04540218002124400f400f83d2002c4eb80890a2e0de41d48ac9010e00a4000801f13b6017c1dc8563000e03ec04f800f01ba11442378139007e00843b6818080530de44eb802910f6002c08e402993ae00a44ed80050002007c2b181e900d230a2014c02913b6000400f856303d201a44eb4029800a00044ed801f13be130c2b1800b0a2e21ac43689d706fa1bdc07d84a502590096002800106fa34ba00ac001003e01bc4ee400d93b6014c000801f09860634027400b80020014012801513be0014000801f13b600344ec816f0016155c2a689d710ee1e240958031123612542538039136a0674206861b00c6175c14980f5013200a44108825111e28d445589dd0d160b7c45b88bb13061d7438c88da8063246c4144015800a364c000400d8002276c002801f0472)) (q (ReplayFast.packedGroup 4 0x1c28b89d715fa18a2005c0070776002c1bc80030a2e275c4928afd10de2bc2004c9e10002007c28b80308007275c000801f0052276c004802d0006145c24a800d0002001400383d70ed21482006c08b13c100264ec800313ae0abc00d8007002a000430d875d0c06007400280010c3602bc0448007110e00a428b886d06f22bf407682830045000e06a8005015e306406983731566000c62684630352000400f89db13b22f340038029002a002c6988dbd1ade337c4eb8089055e00440098009005202bc28b81e31a85002661680170e5e0024432800d0002007c0108495000a0004003882f1a5d003634089e7001e000400f802913b600b44ec80af0dfa277c0b7817b096601ec196800c801f2d6466a861b13ca003c02180ed1509003e00280af1832276c4ec8a1717c22f346698c77001634c46b787a5024e02145a2800f0b7a2d241da40178006000400f8be113b602bc60c80ad19a634545ac400d88720032009c001003e111c28b80168023000400f89d70052276c00d802d000e145c010802501c1003e6de8191005e27846e880ca8007001c01480150016000400f89db07e2272c00789d70032000c007801100262782001c9d9005a05bc04d82af006e12b41018027002a000401489cb000e275c00c80890006074c22580e710f6) (ReplayFast.packedGroup 1 0xc000801f17c202bc60c806f185a03cc4de400380020de400f8517001a0054003800106f2000c00486d70776002c58b8004801b07a402f4005800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008240800240000004000900000000008001000a010000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008240800240000004000900000000008001000a010000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008240800240000004000900000000008001000a010000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 76, 85, 87, 100, 115, 156, 159, 174, 202, 205, 219, 226, 229, 235, 250] 0x40008240800240000004000900000000008001000a010000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j7.mp hpred)

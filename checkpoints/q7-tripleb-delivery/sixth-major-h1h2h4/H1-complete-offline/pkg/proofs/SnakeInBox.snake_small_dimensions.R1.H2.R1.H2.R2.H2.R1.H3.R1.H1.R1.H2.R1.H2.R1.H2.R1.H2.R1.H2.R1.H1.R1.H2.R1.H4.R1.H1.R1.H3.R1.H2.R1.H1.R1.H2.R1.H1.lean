import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x15222414809)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1d239c638a7)) (.fork (leaf 0x14622c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x121812)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf61cc29833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee39c6b8c7)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14585a))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xe5dc4250)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x10616d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da394668ad)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdb5af24a)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2023846e8d9)) (.fork (leaf 0x104177) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xbd5732e4)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1b62744d88b) (leaf 0x14a864))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12c8a8)) (leaf 0x1da344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 15 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61b43584b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1422741081d)) (.fork (leaf 0x1822844e891) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c728c9)) (.fork (leaf 0x19623c45883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x123896)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfa1d439855) (leaf 0x11e635270))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb4561234)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12a824)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba36c6589b)) (.fork (leaf 0xea1cc31853) (leaf 0x11161b268))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722a452889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e638c69873)) (.fork (leaf 0x16224446889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe05b924c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea394718a5)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xc4d82302)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x72064)) (.fork (leaf 0x17a2744a81d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfb5ef25c)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21c434867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844f89d) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de39c53867)) (.fork (leaf 0x15226444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x122894)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1ee3cc738e3)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e2644b893) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe7dc838e)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c64859)) (.fork (leaf 0x1021c428831) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023c4688b1)) (.fork (leaf 0x11018f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xdd5b3364)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e6394718c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12964b276))) (.fork (.fork (leaf 0x103145) (leaf 0xc157b2f4)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xf75e725a)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1be35c63897)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1622b41882d)) (.fork (leaf 0x1662ac51883) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19a2b44688b) (leaf 0x141852))) (.fork (.fork (leaf 0xe214427811) (leaf 0x124898)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21dc33837) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb8569236)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b22844c889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12b826)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1f637c6d85b)) (.fork (leaf 0xee1cc31833) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee39c5b8a7)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a625449883) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe35bf24e)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021f43683d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc8589310)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x12f8ae)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de39c71867)) (.fork (leaf 0x18628c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xce595242)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61cc31853) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be36c6b8d3)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe6dc638a)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c436869) (leaf 0x10d613424))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xdc5b1360)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021e43b839) (leaf 0x13b846))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xbf57723a)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b627c4d893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf55e3258)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61ac2582b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7e0dc17827)) (.fork (leaf 0x15629451883) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d239c54869)) (.fork (leaf 0x15a2444688b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd5da4246)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21d42a835) (leaf 0x139842))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb6565234)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x2023e4748b9)) (.fork (leaf 0x1722644b889) (leaf 0x148860))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xeddd4254)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be36c698cb)) (.fork (leaf 0xf61dc39853) (leaf 0x13583a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1d22e454889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a22c448889) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12789e)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021f43d86d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x104147) (leaf 0xc6d8623e)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfc5f13e0)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x131832))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844f891) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13623445883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xd1d9c336)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb255d2b8)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe9dcc252)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622a453889) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14224447889) (leaf 0x143856))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xdf5b724c)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc357f23c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x5702e)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xf95eb25a)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 20 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xe21b43582d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1722dc1c837)) (.fork (leaf 0x15a2a4528a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x102151) (leaf 0xd95ab248)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xba56d236)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x10615d) (leaf 0xf15db256)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f636c6985b)) (.fork (leaf 0x1e61dc39833) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63cc5d8b3)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2644a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe45c124e)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd212422809) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x14620c11803)) (.fork (leaf 0x14227c4781f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xee19c23827) (leaf 0xff5f725e)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b635c69853)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1308b0))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1d239c53867)) (.fork (leaf 0x14624c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xcd593242)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61ec39833) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1b235c6a8d3)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2744c895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe65c5388)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x10c16d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1da3945686d)) (.fork (leaf 0x13e2444788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdbdb035e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x202384688a1)) (.fork (leaf 0x108177) (leaf 0x126e46274))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11d80a)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1762744d81b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf45e1258)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xda1ac2582b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0d416825)) (.fork (leaf 0x14227448821) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d239c72869)) (.fork (leaf 0x1962ac45883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd4da2246)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ba3546689d)) (.fork (leaf 0xea1cc2a835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb5563234)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13225c4a889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xecdd2254)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f63746d85b)) (.fork (leaf 0x1e61d439853) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1722c454889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e634c59873)) (.fork (leaf 0x16228448889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x104a07) (leaf 0x13d84a))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x11f88e)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7506a)) (.fork (leaf 0x17a2744681d) (leaf 0x14c868))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xfbdf025c)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b23544a855)) (.fork (leaf 0xf21a433829) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c4e821) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ce31c53867)) (.fork (leaf 0x1922a444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd159b244)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c23746d89d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x10b13d) (leaf 0xb155b2b4)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1298a2)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646b859)) (.fork (leaf 0xf61dc3a873) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da3345688d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3d479873)) (.fork (leaf 0x11518f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x12689c)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e639471863)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x109145) (leaf 0x11e88c)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x4e01c)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xf85e925a)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xea1cc1a833)) (.fork (leaf 0x1c62cc51883) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d239464869)) (.fork (leaf 0x19a2744888d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb956b236)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x13e2744d893) (leaf 0x149862))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xf05d9256)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f636c698cb)) (.fork (leaf 0xee1cc29833) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1722dc5a8b3)) (leaf 0x10f1ab))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe3dc024e)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021fc3d85f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x120890)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x11620c05803)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xfedf625e)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e636c69893)) (.fork (leaf 0xe21a433849) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4e899) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ce38c63867)) (.fork (leaf 0x15224444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xcf597242)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61cc29833) (leaf 0x13783e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c728e3)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2744a815) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xe75c738c)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c23646b899)) (.fork (leaf 0x1021c436831) (leaf 0x10de14426))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023f44087d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1161ef)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x101153) (leaf 0xdcdb2362)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e434859) (leaf 0x128649276))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xc05792f0)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12d82a)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee3646b897)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x620bc1682b)) (.fork (leaf 0x15629c51883) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e23a472869)) (.fork (leaf 0x15a2744688b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd65a5348)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3344e85d)) (.fork (leaf 0xf21dc39867) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11b806)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1422644a889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xee5d53a8)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be36c6589b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da394568a5)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13625449883) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe2dbe24e)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021f43a86d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc758730c)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfcdf23e2)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 4 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1ac3184b) (leaf 0x105603262))) (.fork (.fork (leaf 0x720d412815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844e899) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19623445883) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf21d439855) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb355f2bc)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xeadce252)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be3746d89b)) (.fork (leaf 0xf61d439833) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d22a453889) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1a224447889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xdfdb824c)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xf61cc3585b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc3d802fe)) (leaf 0x1ee2e45b8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x6704e)) (.fork (leaf 0x17a2844e895) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x10218428821) (leaf 0x12e8ac)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x133836))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xf61ac2d84b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2744680d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12581a)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x116a2b)) (.fork (leaf 0x1ee1dc33837) (leaf 0x125643274))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xbc5712e0)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1b62744d893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf25dd256)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f636c6585b)) (.fork (leaf 0xf61cc31833) (leaf 0x13683c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da394668c5)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2744a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x128820)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x2022043f871) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd214424809) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12222408809)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xffdf825e)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b635c69893)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x130830))) (.fork (.fork (leaf 0x107131) (leaf 0x19222424809)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1d239c63867)) (.fork (leaf 0x18622c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x121892)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61ec39853) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ba36c668cb)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa25449815) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe65c5250)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x10a16d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x20238440861)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da3946686d)) (.fork (leaf 0x10f18d) (leaf 0x142854))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdbdb024a)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023846e8a1)) (.fork (leaf 0x106a0b) (leaf 0x126645274))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbdd742e6)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf3de0258)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61b43582b) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844e891) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c728a9)) (.fork (leaf 0x19626c45883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd45a1246)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1d439835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb4d62234)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12a8a4)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61d439863) (leaf 0x11161b434))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d22a452889) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e638c59873)) (.fork (leaf 0x1a224446889) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe05b9370)) (leaf 0x17e2ec5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ca38c628a5)) (.fork (leaf 0x102a03) (leaf 0x12de54278))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x11f80e)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x73066)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfb5ef3dc)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3646a855)) (.fork (leaf 0xf21a433849) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xea1541a815)) (.fork (leaf 0x1c22844f89d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee39c53867)) (.fork (leaf 0x19226444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xd0d9a244)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x10813d) (leaf 0xb0d5a2b2)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x129822)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f23646b899)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x134838))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x11318f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12681c)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x105145) (leaf 0x11e80c)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x87)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14b866))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xf7de825a)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x720dc1a833)) (.fork (leaf 0x1c62ac51883) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23a472869)) (.fork (leaf 0x15a2744888d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1dc39867) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb8d6a236)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x12b8a6)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e61dc39863) (leaf 0x114621440))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x17a2ec568ab)) (leaf 0x3543a8570ac1562884502a))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a625c49883) (leaf 0x148689510))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe35bf37c)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x120810)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xfe5f525e)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 14 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ee39c71867)) (.fork (leaf 0x13224444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xced96242)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e61cc31833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe75c7250)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c436851) (leaf 0x10de14266))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2b452825) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x114a27)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xdcdb224a)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e43a859) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xbfd782ee)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17627c4d88b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xf5de4258)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1be3646b897)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xee19c1b827)) (.fork (leaf 0x16629451883) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19a2444688b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd5da4346)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1d42a835) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xb6d66234)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b22644b889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xee5d5254)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xf61dc39833) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x12e25449883) (leaf 0x146685508))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe25bd24e)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021f43d83d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x107147) (leaf 0xc758723e)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfcdf225c)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x1318b2))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822844e899) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15623445883) (leaf 0x140850))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd259d338)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x138840))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb2d5e2ba)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16e27c4b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xea5cd252)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f637c6e8db)) (.fork (leaf 0xf61d439853) (leaf 0x110619430))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722a453889) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16224447889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdf5b736c)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc357f2fc)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x5b036)) (.fork (leaf 0x17a2744d81d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x12e82c)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1b43582d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x20230440841)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15a2744680d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x104151) (leaf 0xd9dac248)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfe1dc33837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xbbd702de)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1762744d893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x10c15d) (leaf 0xf1ddc256)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf61cc31853) (leaf 0x115623444))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ba354668c5)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe45c1380)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xcad8e240)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x18620c21803)) (.fork (leaf 0x1be2844f81f) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xff5f73ec)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 14 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e27c4781f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1de39c718a7)) (.fork (leaf 0x18624c41803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xcdd94242)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe618c29833) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ba36c6a8d3)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe6dc6250)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x108a0f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdc5b124a)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021e43b859) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x11d88a)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023fc778bf)) (.fork (leaf 0x17627c4d893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf4de2258)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b235c69897)) (.fork (leaf 0xd618c2582b) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x15a29416825)) (.fork (leaf 0x14e29451883) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239c64869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd55a3246)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ea1d439835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb5d64234)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1422644b889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xed5d3254)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61d439833) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d22c454889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a228448889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe0dba372)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021f43d875) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x101147) (leaf 0xc658523e)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x79072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfbdf03de)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa3144a855)) (.fork (leaf 0x1d21e434867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x720d419825) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844f891) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x11e23445883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd1d9c244)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb1d5c2b6)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe95cb252)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1d439863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1422744c895)) (.fork (leaf 0x15229c52889) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3cc71873)) (.fork (leaf 0x12223c46889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xdedb624c)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e639c718c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13c848))) (.fork (.fork (leaf 0x10c145) (leaf 0xc2d7e23c)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x5602c)) (.fork (leaf 0x1422744d895) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xf8dea25a)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0xee1cc1b833)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239454869)) (.fork (leaf 0x19a2b44888d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xd8daa248)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be36c6b85f)) (.fork (leaf 0xee1cc33837) (leaf 0x13a844))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb9d6c236)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17627c4e89b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x10315d) (leaf 0xf0dda256)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e61dc39853) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x17e2ec5b8b3)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a2644a893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe3dc037e)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x12620c09803)) (.fork (leaf 0x17e2844f88f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xfedf63ea)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(inc h 18 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 14 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235462895)) (.fork (leaf 0xe21a433829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1660d419823) (leaf 0xba1540e815)) (.fork (leaf 0x14227c4e891) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ce38c53867)) (.fork (leaf 0x19224444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x122814)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1378be))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc728e3)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e2644b893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe7dc8250)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c23646b859)) (.fork (leaf 0x1021c434851) (leaf 0x10e615266))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023c4748d1)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xdd5b324a)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ce39471863)) (.fork (leaf 0x1021e42c839) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x102145) (leaf 0xc0d7a2f2)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x85)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x12d8aa)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xda1ac1682b)) (.fork (leaf 0x1c629c51883) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19a2744688b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x124818)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21dc39837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb7d68236)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1b22644a889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xeedd63aa)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be36c6585b)) (.fork (leaf 0xee1cc31853) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3945a8a5)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16625449883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe2dbe37a)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021f43685d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc7d8830e)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x12f82e)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 14 4 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xda1ac3182b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744c821) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15623c45883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x123816)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf21d439835) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11a804)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1478de))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xeb5cf252)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622a452889) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14224446889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xdfdb836e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea394718c5)) (.fork (leaf 0x1f61ec3986b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc4581300)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x6a054)) (.fork (leaf 0x17a2744a88d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfadee25c)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x10216d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2b44680d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12589a)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023846f8d1)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x125643484))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbcd722e2)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x110a1f)) (.fork (leaf 0x1762744d88b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12c828)) (leaf 0x1ba344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61ec39863) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3946a8c5)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2744a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1288a0)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ee3a473867)) (.fork (leaf 0x12622c41803) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xcbd9031e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1322240c809)) (.fork (leaf 0x13e25c4781f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xffdf83ee)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2782275c9df10360bec40f433d86820cf41c544e9868a0d0c1c544e7878a0f2c26fc7ed1111136672d8e6a8893112465a44d1889232ca267c449196113362248cae87b30f645e544cb87b22f22264c3d9178d131e1ec8bc4898b0f645e143dd87ba2ef2260c3dd177512fe1ee8bb889670f745db44a387ba2ed21f7c3ef173d12361f78b9c890f0fbc5cd447d87de2e6223cc3ef172d11de0058b8e88eb10b459c4471885a2cda235c42d1669119e2168b3288bb0fd458b442388462c1a22cc423160910962128af8887f109457b43f195d210fc1f88ada88ab10fc56b445393a61522172c9d105c90b364e682cc859727341654159939a056201ec9cd0079114630b861913e5113e4f08795124223ba226c3ab0b021fe42ba444b99921e94665444999520004655442783aa276220fc05713b9102e043807c87e72c3c58880978b1a025c4ef43ef97260edc5ca43dd97622ecc0b9c9d902e50f6e5d08a2717450f665df83cf178103f65bf8b7d16a628845aa40f381e62da2005c00b16f22da40ce800b085210b45bc80fd16522ce45a5800b085a0fd45bc80fd16f62d845b18b5316aa2d1c59b8449164d067659e8a1f167d03f65b48b1f142e2c82005c44b01fa10b459d8429165a109c58e8423161a06741ed83dd07de0fcc1ec800b1cd2399c54e400b80162aaa1ecc3d915710fce2058ac287df0fcc56843dd87de2b821edc3db15e1067620f8afe81fb10b421483f5084610945a78b51167a2cfc59c8b2916562c7c58c8b0715f203f41f883dd15b22b6c56a8ac9033a2b1a07ecae901fa2b8a225c42d08520fd45b28b6716a62d542218b4b16722cac224cb17161e2844588444396aa2d4c59e8a1d167d10fe21f8ac507522b1a21fc3dd159110b659783c7166110a61fa842716350fd6214842d07ea0fc41ee8aeb15da2b9456c8adb15aa2b240cd8ac6885b109457d442988462c22213c427084a107c57e442788462c2a212caf300062bd2211cb0107562c0a20fc3db07ea2bba1edc3ef07b62b7a1f7c3f307de2b3a1f9c40b07e62b02205c40b083e399c7328a9a883f002c554440b87b22ada1fac3db07e22b721edc3ef07b62b321f7c3f307de2afa1f9c3f307ea39947318a9887eb002c55343f387b22ad21f8c3db07ba2b2a1edc3ef07b62af21f7c3ef07e2398c7308a9687e3002c55243ef87b22aca1eec3db15760f741f78e5f1cba2a4a1f7c00b15410f761ec8aae87b70f6c1ee8e611cbe2a521eec00b15450f6e55883d993a22ab2005c9cd153d00260048a4f00150f5e0048a4d00150f560048a4b00150f4e0048a4900150f460048a430015001e0048a3b001500160028a03000d0f3e0028a01000d0f1e00289ff000d000e00289fd000d000600089fb00050ede00089f900050eae00089f700050ea600089f500050e8e4e989cf13dd0e5e4e889cd13d90e464e789d313d50e2e4e689d113d10e1e4e4800a870b271c005436f938a002a1a8c9a700150d3e4a8800a8673253c0054313918a002a188c7b5000d0bfe3d9800685fb1ec400342fb8f5e001a17cc7ad000d0bde3d5800685eb1ea400342f38f4e001a178c78900050bbe3c2800285db1e0400142eb8efe000a16dc77900150b063ba800a857f1dcc00542bd8cce001a15dc665000d0ae63308006856f196400342b58cae001a159c63500050ac63188002855f18b400142ab8c56000a154c62900050a9e3138002854b16bc00342978b5a001a147c5a5000d08862b88002843315bc00141d38ad6000a0e8c569000d073e2b38006839b159400341cb8ac6001a0e4c561000d071e2af8006838b157400341c38ab6001a0dec559000d06d62ab80068347148400141a18a3e000a0cfc51d0005067628c80028337145c0014199800e14540024197800e144c0024195800e14440024193800e14340024191800e142c002418f80061424000418d8006141c000418b8006141400041898006140c0004187800614040004185800613fc000418389f200220c0c4ef001105fe275800882fb13a4004417b899e00220bcc4cd001105de227800882eb1134004414d889600220a4c4490011051e1ee8008828b0f6c004414387b200220a0c3d5001104fe1e88008827b0bfc002413b85fa001209cc2fb000904de17c800482530bdc002410b85ea0012084c2f300090416178800482070bbc002410185da001207fc2c1000103e615e800081c30aec00040dd85720002069c2b50001033e159800081730ac400040b7855e000205ac2ab001102ce154800881630a9c00440af854a0022056c18d000902ae0c580048153062400240a7830e0012052c1850009028e0c1800480f70604002407982fe001203bc17d000901d60bd800480e704e4000407181720012037c0b7000901b605a800480d702cc002406981620012033c0af00090196056800480c702ac00240618152001202fc0a70009017603d800080b701dc000404380d60012020c069000900d6033800480670194002403180c60012016c061000900ae02f800480530174002402780b60012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2e1c5bf8b7d08d606745c380fd16fa2dfc5c4861516d22db45ac8425167a171459f446b824e27520cec6df08d62da40ce87050dbe1bfc2128b5b1682119c34e83f308b210fc364845515a6281c56a47058dbe27545aa8b590dfe10920cecb5316b2067421246ff967a030c59f46fb98fe197c63e46f99ada17746b746f78e9217ca37ac30306120e2a379c0cb01920e2a378c9d50e8a162c28146e593b205ac213456193aa14e42b046e391062a0c444447793ca10cc21889bd147a11da291c52313c114ae021802b0a551b263648ae688d711ac5b846a98d5238ba370c6a91c591b7e2358b7287e70fcc589469d8d3a2c8a36ec79910451b6e629870718a91b3e6b6884b1add1b3615088b70c12044a365c89f0bc622143dd83908baf0c2c18288848acb00141cb4527991e0a84646451798c2318c6298c55188e28e461f44ff93aa039450c80e288ef0c2c441447182e2101a22ec073084d07760ee89d8888705b44ec442d908e210c4f9442989fe279a1fac5310fa10a8615089d887df15944f343dd81e6185a1edc1c7039e1f3a1ecc3791096277a190c32113b9055e1d4852681e7055c28b89d681e31fe43fa8390819b346c19a8d1c80170f6c36583d907ba108c5d783ef08e2117400583f5085210b45c78b7d17222cf422180f1167e2cf45bf8b7d161e2c4406685d713a903c658b8b2b01e62cf45be80f1163d03ce59c8b27166e2d345b080f316e9117622e8b4708ee03f45ae447188ee03f42388b6116ee002c5c846cb979a2f621edcbed17d61b2c5ed83db17b91b2e2118bab0982132c246cbcd17ad108e24686cb08d62ddc211847116c51b2e5c6846b16e22da45c58b7f14462df2235c42316be2d74221842587e22d0a211c3f108ba2d221f8c46b0d961b3421184250d920fc2366c3f316291b2e34e8b248d9327744ec8ae500b22b8a363cc9b000e327235eccd7000a336235dcce50616339a35ccd9f116e3672358c9e11c06250c70046a993c238ac2538e288d4b392c1eb8e4c88eb394c0048e5488e311745a684750d3a10a4594445d88e21a941f9845c8d4b1a7459343f3961e0fcc4ea80931621112e4ee8ccb1992112c17189e28d43023c04589df1136275213ecc5304fa315234ecb1f01422c8230fcb7d16fe189430f83a283b307e41cb41d58f76227c29787d080ef27640ea807703b11a6e44f85390f721f4234cc5330d1d04ce09983968d271ff42bf85748d1305cc05086ef04a11a060e883a28cff27844778a7f11e119f640c89de8cf705a4315467180be018c1134669894e278224ac49513cd199e029831a894f25fc25389e68ccb183c1d14663840a081c1c5466192f623244b8465f8e9a0a1c4eb45f18be2275232eca130455196e1308155045919662f3828b01d1195e103807c8cab0fb41f5838a8c9710e421d89f08c7727741908a0b064518d63f087eb074518ce4ef8799112e1fdc4bd862e8617279418589dc8c63277c40f8a7f104118be40d89de8c5b23ac4f0462b84c20962311c25104ae01e4310c263072d1876310862313e5186e491891f123a24841d1861b0c3a27ca314cde5124a379a313c9df074615ec27c88208c33222c535888c8c2f089c506822a8c070c2c218460188662792276c4ed085517fe2bf85ea8bfb1a6c35089f28bf727644ee856d0a120c6c0ea810300ee0e5a28fc80d0a3d17ce33686bf0e6117be4ca89e30a2517a635a86b30bcb1ee41c845e39016178a175c2eb0bc71ee444245df8e921cc22eec85710a20e8a2ecca2903b50c7e18f89dc8b97302460f45b598a6099c62a45b3907e297c41c45b193ca0f7c21545af894a129c2d6c82313bd16ae10c82ab07210bbe4f283df08550bae17582ef0fa10aee41f8a6110790abe15d89d6854f0abc15345a98cda152e31f8636885710ac4f243d39c260f4c70a402593b200c401285091452152a2d3c29b023516961d187931045168e45a850a8b2b285408a458d92d629e44b845839a7e35521e8cda907a236aa2b5ce350ad515ce3cc89e08ae328fc24b456f8b8626e439a456d863e277215bc2b71c7d15ae15b8e3c8ad3247c48e89f28acf16e42f64565893228d4247456385fa0c443e7456193aa1d242db85ec85e70bcc17a87ce8abf1e744f042fb854a0bea15dc2bb05721a1217dc2fb07450ad615a89d68abb0c844ee455b8b6a15d22acc32113b9155e252820909290bee17d82ff0f9d153e252849487ab170c4dc888885f70a9417d42b79c720f5471d42b5856a0adc342454d8d821afc1c845439012150a2a5c1db13b115062a089d48a9316f42f542a7854e1a1a2a1c8070721077e0ef89d88a8317ac53185e885cb0b94296c7a513c50bee17d83a28a5705c40f0452993aa1d2428a452592822782291c79912f623aa275c4eb13bd14863c787d08a3f202c1c8451d863e277228dc6b713cd14661e2831e8a2f192c4f044938926279a28ac9d5113e170c2f5451393b205c421342f7906a0bdc41d451182e21002287c16504b514363d088348a1720f4540883a8a1307644ec450791ae23641c84505932a279a178c2f1072223344f045038bde2752280c3df09ff12dc24744fd915e22cc4f944f9908a13e21a3c34706920e2a275c4eb103e13e642483a289ef17cc4ea44f5823e04841cb44f18fde1fcc1c844ef84b628ac12b44ed91aa) (ReplayFast.packedGroup 6 0x28a412b486992f6279c334820909291cbe3978a730e69219e32f873490c727844f9856912761cea42fc66f0cda0e420abc53102ad21660b6876690ab05443b3458193be16044c5884090a327844c587990eed213e336854a9083277c3cc87f49077173c4ea889b0b0e18343a4850290672784387871b0f2a191c1d14831919623341c8482d8f1e1de201ac031006a03aa413c92112460e8a253c3e507be27844be853e88c7118c2534095812a025e04b89d490470a8439a45d993b217642844821894a129e253853e903f00dc063802e903b279c25282110929155e2ab89e690370854109838a87d305ac3b343e787d20f9c1c5481983c6079c1cb44098812278a315c0850c55129e25389e08b8f171c24343b18762229c4ef430d861a0c3c1c547fd8122277a3fcc8d111a60e42107c20f02a208923fac9df112e18ba3f3c9d501da283c07347df811a03a23eecd491ac51df66a48d5c8d77348469b46b199ee342a259ccf71a21116622c84b28d53316463646a598b231ca34ec4e51885195e6168c428b5330b462444e389c6307a23cc47917f515565f08bfa8aa711e45fa455197c22fd2293c4e50d763112272c4e50d6230ba272c4e30d4a3082271c4c50d3a302a262c479098a2fda205c3ab002613a42054479894611e45f144c3876e234c35f85a8888f22f42aa43cd9296154a151c9bf0aa10a56151829482bf0a8c0af42d5879a0b52101c44704050b4e26182d282b7130c0ad433b89ca0cea174c4e505d10b3e27182ce87e30fc43be443f87e22db421f86571709128e1f884a30a4e2dba1e9c3d30d511b861e986e08d7b1af437047db9bc637ca3e5cde11be51f266f18df08f6f37846f847b59b7e37423d9cdbf1b9d1ec66c684cc8f5f35ac6bf47ad9ad235fa3d5cd6b1af91ea66b48d7c8f4f34fc6ab47a59a8235523cecd171a591e4e68c8d2e8f17112c681444998f211223c4cc7b08911e1e6288c648f0b313c632478398a2319a3c0cc271871002e0058c168eff002c60a477d96da128a1f8c77d07e22d123becb4116b511d672184748997390423a44c19c86391a246ce411c8d06760ce8bfe88ab06745fe400b833a002c600442388aa2f920cec77d091a132c260819d08462eb23bec45517d11dae22a8be688eb391423a42b79c6e0ada354ce270d511b8671286a88d93388c37046c79c421b821e9cdff07a51af66fe83d289a337ec26846b99bf21342267cdf7099d13366cd84cc8993366426443d19b2e0f4435c8da287a30f446d7444b998a112a263ccc3098d12fe66084be896732f425944499916112223ecc8908f9119e643846688b3320c22c46bb98561ac660e86a5980e1a765f984c588f22f7a251cb83087d11e632b869d098a128c5d28b8108f11a765e68bd08caf2dac293cb4116ad0fce56a83f289b32b4c1f9447589b211d43528e5088eb11d472c44d989b2149c3528e4e8a4f11d472b43d387a638443588e0887a70f4c70d44d189a2383c3588e0689a30f4c70c44cf899e38343588e04899f0f4c70b44cd899a1ae46d344cd87a236ca264c4c90d723692264c3d11b61112e26484cd08963352266c6bd19c5132635d8cf0898f131c264844b19a5132635e8ce0898f1aec67744bf897e131c2258cd0898f1af466f44bf8d7633b2259c4b3097e112c66744bf8d7a3372259c6bb19d5112622484b30a4e3262259c6c7194d11f6268847d0a4e325a23ec6c71949119e26784670a4e3252233c6c71945116626684590a4e324a22cc6c71941115622a84c9033a2ea425f4455979a2f5221fc43f098e12cc23e8ba6887f2f345e943f388ce1a741f98459087e1154364453b8a7600ec4ea43e587ca278c46789e087970f2c4ee457b8756027c32b414b876e05ac0a54575875615ec2ba407d8756021403e4693875602f404f807c8cc30eac349465d84c2055432e865a8a970edc2a5462b8756195a30ec66113cd186e0b2862a8bff247448f861d0c35156e4ea85bb0bfd14061d5855a89f726544f1899b0a21136e150876a88d714044f342fd85fa0c442358562889b1744356844c801300241e184db09f51dee01a8029023517b64ea85ed14b613da153c2a713ad16562ca811881770f1c05d4497892e279a247c48f13cd126624c89e6880310044f14007800e1dea347c68f13ad0d961b289de8ef300043c5477791da27823bac91913c51dce00287b689e7245c4f143d787ae13ca074c0e913a917ae2f589d48ee317b44ea47699042277a161c00105851d9e1db814a86c70d8c4ef436786ce277a1b4c36913bd0db61b689de86d70dac4ef466b879e19aa3b1c3ab00f9038e07189d481db03b44ea40e581ca2752073c0e713a903ae07589d4805f0ea401741db83b627623abc40313c51d5620489e2880f101c4f14405880a278a0ebc1d713b110ce21989e48e7b10c44f2442f885e279231bc3b70c6d0ab600382ac863b0c744ee4435886a279239dc8ef13c11c6e47889e08d171a2c4eb46858d0a275a346c68d13ad1a1e34389d68e1f23cc4f0470d87ae270a191c32313b90c6e18d89dc8e1725bc4f347098012272a383c96713cd1c1647489e08dff25c44f346df92da279a29fc96913cd124624889e6890f0eac2ba4413801213ea206c40d082627c2235ca830fa910964f08941094e18b201dc03b0a7e275a0cec487033a))) (q (ReplayFast.packedGroup 6 0xedc1c8817913c127e63b3814f13f204e41cb80430056076a0bcc8010f721364500817913f9009e018802703b5050e1db80730ea2089c112817b00f202cc0a189c30ba617441c88a0113c1050e0a1814d13f1147e4b2851f0cde1cc2501c14b13b127e640086e30796277418f89ef009a27e20a1c9f1028604fc1b8839713ba013418f4a018f721364500814913f928064f881430f4627ba4fec7a10f461d5248dc9e107221fe448d49fb9142225c1b249ed8ba617442f249c78722141c3d087b90ef127162e185d500691d463a889e084ff05844ec420f93c209fc4f083b702a21d9c40089cf138a1b04357820f0506271a4e2c80102a227144be89731192278c0b689d8938b0894141865f035627544e289d9009e277213fc1510ece27b4113822502f601e413f89fb072d27b60a887510ecd03b62e185d513a203b24e4c07302951d46039897d0d5e20044e789731192278c0b689d8812b0edc26e89bd09ae117c23f848513da108404a89c913fa2764500809102a21d444ea4a0190aa0584500409593ae025404889ea94030e5c08281390c7527fe026831a8ea320042e187450ea21b8c11583cb13ba05ec026831f04be0cb432549fd93fe27644fe89c500ae27724ffc09113a927f60f2881906ee27ee1b8864a93f304141cb49f7809627d614d842693df27741908a0b064527b626e89bd08fe02444ea85c3113e2004442860313b927ae4ea85390a51273e4ca89ce93d323244edc99512e5077e39a82a103bd27462e1812113a9273e4f189a2939700a40ee49c98d82259404889c793aa170c36549c58ade0a842844061822a018408849c38ba6147a2a1c9950a8625ca4e0c7d903960bfc1d145c98b922202332c9e711b6200436f460d8c1a19924dfc225014a08a24ddc123024a27c20b1c14f02c61d9a02cc05913b920764f389bb07da207432a49bb93ce129424b8499041a13a240ec4e910390b8e17189dc935f049c25149ad894a0d9247dc8a107960e0c44640b5816a02bc28448f58e6e29ac39c44d98ff220b2211c4d917e227644eb8bdd11da108c5fc8c0c91af136447d48bb9c1622ea3d8c8d70f61133e70584ce87a3235c1e8476b89b21daa22cc8dd08b112fe46e84be898f2374263478b91ba1e2a22ac4d908a911e626c842287e70fcc26c8478833b13640ce469d89b20fcc34e452789b20fcc293455387e613642a944e389b20fcc27144c589b20fcc26244a389b20fcc25140fd89b20fcc07e44e589b20fcc2728c488f03002c3c046bd9c161af21e9ce0b07a51b8670586e089a3382c26846b99c161ae23dac8f50f691ece47a87b28993235c26444cd91ae363c26649ab91ea36ea4d4c8f51b79269e2dd85bf072122ae455870c934b2754090803901d9268e0b787669337278c4cbc17104b11c562da8c608e271c5438983a2932303ac50280e8931f05b4213498182520e5a4bfcc5304f631524b8c2e3107d25be4f386b713321c1a4b6c599107118565bf861516f925ae46488270e351dfe3fc877f072125a66f68def0c5237546ec49678f2e0e8a3a9c7530d0d257e1f984d917e2138a4a9c7bb12a3225c44240e793aa039c50680ea929f022c131822c929b341c695894b9a1e25266798cfa928f349c67986b092870adc49dc6c70ad624d220dc9250836278a499c749012227523bfc9e112f61e44316400b89b21dfc49d8bef126e24cc005493b88aa002a49bc8ed17b523d64f28db507ca36da26ccba101e62e8a1f9c3f311ea275429e84d891af364c6c888d7115a275249ace4908e924ce211819c926318d428e404980920094017492f9a0e343a495c937126a0e8a494c3ad075e27c2093cb7f024e2df2493c3a7073d246e3c7862c8b9b17242e6839085eb0bfc17a88368f37225c3cd491980a6245248bc2ff05ea20fa48ac037005d244e45083a7111522664ea860f0a6a2264309ca590ee11846308861313e5226644c89d4808f0094023802e8a03166c28049119286278217cc7d305f21f42487c2df0585243609e837f072d242e055839691ab23543ec49098b421bf2483c32b072d01fe04d807e920b168441a443f980607e460243f197e2154207ec3f101fa10fa47ec03b0a72039247dcbf108aa27646088c1311da2fe45ed842291eb136401d83f291e733ec68748f198061a5c60248ef9bca24dc6f3402d81d200b407248ed980607ac60248eb89f216cc285879f0b2e0e8a321c9d70c861a5c34648e99b8e3762473cc29186123962d682a50c5d238e3c687788f371e6c0e54301860e0c041c548e1813a02ea46fc04b03ad237665b855f1971236e4ca84bd13c5235e6c883b11b2518e631c863691ab29543eb48cf8c8e248c38248c78c6e0e42462cd651af101fe03f87629187015440f42e185c20b0a0e4c68703921a32460cdcb117f37746f648bd87b20e5a45dc6bd0d720adc363848d0ad6132a381c703074522e66188c46916f1a7c34248b19282275a2c4c5891049229e4ea85350fa620cc0e78a590be1228e2be8486913b1e640e5c7d103961f622d2c9df09d613e42c485a4913314d430785f0912b1294248489393be1e644c5862e912314e44a087d0910316742434833839e072c3b8424193c2209c419423f847e090421340c7818a031c1c5487f912a228c2b4487b93c21c6c41381c710ef0734342487384aa) (q (ReplayFast.packedGroup 6 0x5be05e80bf0715054e6bc8ded1b12377426480a79352372a013c51f004e13744de845f08fe11b4241816f0886029c0a9857313c21d1c0a889d68e8f03cc3978941054218b42918959141e1b8c1e587fd029e22141858a1f072e040408589ee8a871d1c49e870c82a711fc2428a18814f150c221848308da11fc22f84dd137a009c28f816f02a60edc242896112ba272c3dd8391014e270c4f040a780e6278446489e3080e029c20c8401072e0b8c001892b0b2620e415284869397110c26e89bd12c2120c22f80270a3e1ff444249c3919228b44f145438886120c22f84dd137a009c28f87fd0bc5110e2e883b70ba60e443dc848308da11fc22f80270a86270c22188d113c1110e3bc84210f42110c4f1416f92c625943fe89570ba6150c2a687b90ef210843d0816f13c51ff644b87fd1405255e2f188850f761532492c0910c65147e0a98027076e13744de845f08fe11b4242848313aa170c28f86c112ca1b2a43fc093044d147e4f0851f13b2052a28fc9d50b8601cc50b87350542147c4ac897b124a272c4f18a3b11420da410e887f04b1249615089d913aa170c44f83d5110a0f2c18589dd00ae17ea28fc957124a28f44ea85c3142e1cd41508073076e272c4f18a3f0a3e28a251fc99512e528f60a7839690ff1d6c3b0887e9477170c1ea8a21910a0f2c5104a2982a2275a4e5c9d91396263a492c0730832101c400899512e5106620c892513c5255e4ea85c312c628a40398a170e6a27844ec82a11192278c4c7840703ba10640538a3a82a726f423f846d090a054c4b18a3d02a6009c26e89bd08be11fc242848312ae27844648a2d13c528f64ea85c3145201cc50b873513b20a844f088c913c6263c203840103ba029c0848a3b80520e5a514c9e1119228a44f14a2f8ba617441c84a2d90b22762514c4430ecd28664ec814a940b044450c81129407228444b836892af25844ab8a030ba617443fc89e09407280c450889713be02441b44a03910a277430189110ae6273e07987048ae7157c2b98a0e82a711b41db81530ba617441c8847f139e10843d0844313c5273e241845f004e0edc0a989c30ba617441c885430f721de24e4c6b70ea326644b945438ba60edc2e883910b8627542af878d141d054e013845f08fe1214241875102a627244e78542939311fc24289c91406278407989410e75280e0a889d693931d9c4e449cf93aa0edc0a889d713c227ac2af809306ce15fc3c883908a8727640a541539406273c2a1855f02a609fc4eb454394061d444de847f090a0edc3b38a0502e6150c4f14a218616287a0a9c1530eed273e23f84851442120c22f8027141e280c4e7848308be009c5078a0313c21e6413f49cf93ae054c4f087990eed150e4e785430eea1e842a64a0f93be0db45078366944327243b34a03804e117c23f84850906280c4bd89e0941b042c19683969407277c5068a0f06ce157c501897d13c1280e41689d713c2250439d80f3140528364ef809106d11d4601383b709ba26f422f8483030a1d444ac8a0d0ea2256426e89bd12a528364ef87bb0d9622144ea88a101220da22efc85f0bbd1d460c48185004e13744de84850906117c23f8751030a009c1db84dd137a117c2418965141a26f4510809112a61eec2c08368944326f44a989de941b1b2c4ea47518ea2275c42f8731141a1fdc4a94a11831206145084a0d93be24cc1b3855f04fd1d460a88801139e25ca2eac0570ad91606450888484ff28344f0402789ba009c13f87510b0215344de89df0fee254a2c0c27f09ba009c4de8a290ea209fc26e802713be1fdc1db89bd08be12143718953112e0f2c1c88885061616043978a210b021cbc15089dd13b21752514c9df0fee27541db86cb0afe18cc4f04a2793b2288e50f85d494430a841e58a1f93ba2764027831f008614222c0c9df0fee275c2c0882d13c2024c4bd88408b03277c3fb8580943b01342ca4a1b93c225ec4648a0c942f1d240a889d6812f1d142c585ea8127024c04b45818b02278250ac92b00060e5a4e4c9c913b1284e026839694231d0c42f873093ef27dc4ec4a0d8eee29b43874a0588861d9a3a8c7b904fe137401389df0fee26f444b888484ff009c13f85d30ba2141c1db839113be1fdc3d0875090c3053c130861684ff009c23f846d13c6174c1db85d1072227843fc816f13be1e443fb884b084209fc430877891c705b420047518f72238a13fc9df0f2225ec2d641438f421de204ac97d12e5009e0a1809509ba26f422f847f08da1214241875113ae09fc39e830b076e2004506807301e6278450288851142225c3d1894106ca04a41cb8a110cde14c4343874d004e13fa508c9dd009a275c50884210a9a1cbc15084269423275c4008a070a9a1cbc1508426941b052c4ec4a0791a21482502c8010ba617441c884d908431e84210425584b2285412a4a01806203b24fcc9d903b628240ee427f84fe053c3b347518e7a27e42e189d5105a05443a8876693f320041858885113e27540a8882d0ea21d9a416c151050608923d1c5c3113e22122eac0570bf514863dc882c88431e8c200420f866227c20bcc28b0449050e04a84dd137a134c26b845f08fe11b424284210286083c4eb89f90ba617440bc85d1076e174c1c885c313aa1754091828113c203a43f38945114200ec3dc852082f3) (ReplayFast.packedGroup 6 0x26a46e6444b898e23742258d048eb3131c68044c9898e33fa145cd8b09910a1e14389d705161d644ea45fb943e17ea2e2c1930b891d361a3874c92af29e44ab48e180422382503c9d5024205bc07544d9831a13624b5c96b13c11dfe3bf89e0935722944d54665896e19924cdc999132a236c4cd4919817e2462238c9e3096e11c2205c00d08151fd618187f484af014412b45c990061722405c80b140d21661f188588d4f1a9c2bc8591090d100e4f181030276100a4e6c6ad0b1e15e42e342cb8abe0b2a164c55f139a0b22163c55f139a0b1a2aac76b0aa9290e44d85b911111f7e3ef89d49483265437f444582be111251ec9990dbd28ee1f083e3071528264f38655092126ae2c5893a92ff25ec4f3493b8f32262c41248d7932a278a3fac3e1121d1f066c484c88b8b17144f046fb8fe6167428546a180aa00ba17cc2f90745171641386470eed137e320863688b7278c490879f0ee90f461e2839e8407226c26f40c3818617144ea417f8f32224208bc11714120462057c7b10f6500de0bf848108b602bc4eb8a2500ce01b451d8037011624ea01bca41137a00dc240845b02fe02bc4eb8a2500da11dc0338bdd01e630642418e1f08d2277c679820284af02fc48a42039a8627843cc8c69100a22146fa87b90f7622241e58d0713ba370423c8b3f05620a4c4bf83c70df630a43c08d331c6236044ea8b530946235c2aa8c25186a1e1c224878b040630fc49a893b147a28b4049874f0fea260c45a8b69098a1a846078c231862313428b85a918ea317423e8c71098e119c67f84bf1a2633ec4a687931a1e34f43d28d510f561ec43d984fd1ab235946bc8d89099226a46e5820113560f446c28d751ac2353469d8d251a361fa468e4203967e080c45a8b688407201469986fb18522d4c25188d7184a30d46258c6118ea11f42638cff0f021e1c224878b1a0e344c3c9858308f215544ea89e10f3237d43dd8dc11c6213143508c0f0cae308c3548c3108b2311c3588c5d18e2119c25f8cfb129a343c69e8d271aa234ec3d58d4d0f62359c3d98d7904ae362435d84c91a3634743e189a90f821fa431a87eb04063754413867f0e0a20c44c389830ab61d0427e4a3b80da019c047893a8d43131427185cb11da2fba01bc48108b605fc05789d7144a019c0a888a10d42227c4ea80e3006e13a444b89de85630ac436789de84af370412b405980b2276212bcd4f1ace35e46c482568e9b201427489df116a226c4444623822e282c08d447780be018c11440af890211a422d89bd015e188c3a68476859b157c16648679aea1b364d58d8507a1188e01080190e661cc41508a770c46027223dc74914b111de01080190c4202741148a4301161d244ea4257899226a46e5820113560f445278d84815f02bc45a82568703008400c8380815f2764010801908d212041c084811476279426984d702fe2904234845b08f626f405743818c42027443942ed912e175a05acc0303f63012057c9d900420064310809d05360974039817113c602d44ee800113b20a6c04e80210032188412e817113c6201402b85a7022617640b783cb07822754433888908ee226c17686a102ea277c05780ba816b027401080190c4227644f2866f14e6201442f8a57126a0eac3758487012608a405d89dd0dea015c51e873d0d9a02d42ec813f02ea142c1c089f09477047c539812b0ae501b603580710451019e033806d045125a651d86cc9277008400c8621013a02ea49ac6b50d660e423edc2bd074519de010801f0032188447042b19ada0dfc6b7429396fe04ac5be4257948220144de86e2840727846e088ef1b9624ea057c37f00e201941bd883f045227c44cf80af04ad08064f08dc11b8e377c3ed86bd056e24d42b586c712d21ae20bfca5d14a20ac44eb845b090219c4010801f00322904402846908f626f4310822b0c2e089c0bf89d501261a843ac85eb110a222418583cb148619dc2b6873d016a17640a682910402080c1494a5d93b2015c4ee4a5b930e1c3232fc65f14b31ccc53b873094af1cd439986b510bd294622d848104c6185c2e189d4949f35d46ac8d60949b346c1998d1c9493347468d832f13b90cce19989dc8563116c24082b1149601a4112828314910ac652089bd056220143714a4b8c2e29262e189d490cf201444142b18902116c3388469148226f41e58a891496019c034822b13ba0a1c1588a4910e62762158c06904560a1c3388a4313ba022c4ea8671147e0ac44ec805700ce01a436688670455292e240845b044e098a3e1c7c31a39292635a8a3c92771edc6ee86bd1bda0adc35c893a94871ccc39882a114ee095a51fc7a30bcb1eec2f24a3d8e6a0a843af89d900ae044a51dc05713b128b63ad87410e6916f62de857d0d4e10324c8c99113a928a609c83969443311c62e475393ae14e43a949af93aa2d544d748c19352230250cc88d14ca220a470c4f511c118861308620942f0cfc252849a93b71004084840693972784322862c93871ffc4018390881b200c2cf84868247048c092840d09e925862e7892a92a3225c3fb89530bc60e42495c801116a1b8a30ec9950c391d1e1e588010dc51c4e3fb89508ae7275444f85390ee114b644d88848a3f314c3898c5485c70b8c296447f8a0e276a221c0330082038a0ffca21111107f60fe81ff13e1)))) (q (q (ReplayFast.packedGroup 6 0x379a58cc6a30e8a1cd258bc04314512c566068adc84031f046ba80a70d9a0802589cd2515c116462c8857488a311444134b118aa2172a55bc20d04220e2a554c3cb07261862233c4c908ce1e9236bc9e10f32225c449898b0dae2aa455b4a339a9a3582280c6b50a01094e51982528e03194449186470e0219aa587c0af0f8222fa45dcd290f522b6c0578d510f6e359445d4b0d844e28941144b0b8b9630ca567cc75159d2c262e58656960f346c68e87b50fca27ca582ccfd1a1d2c0e32b8ac8960335d46878d6115ff34945708d4c95fb346c1958d1c928f251c5704ae592f62b9245dc15311752bce0538e1f15e52bee6ec8d4d1b8e35844334af998e2119a040c0810ec52bde3e087b715eb029c579cddd1bda2bc635c82b2826304c44f848bf8f6e029c45f88ba85330a6408a42ad85020ab235dc6b10d751e363c6814295df064427c85970b452bb627a85948bdb02741cb45338a66183c2f64aeb8142295a2d9c79f0b6525b6424896c94b31ad452c4ae98b26142a573c4b91351071e0e3850294b3167c52c44d189a20aca51bc58b146d2a8e3f88aa2928f341c67e8d0f128d14062bf850095cb1e64317415182a2268a571c8db096e1bfa13bcc5304ee315244ac9e7067e2252569c3c707450116012804495a316844cf8a568d8f1b1c2b54abf8b7222d44454a438fda22d45214a53850e1cc23d2ca5315a61e92224ca5315a61122100cad30401257e5688abf12bd22ee56988ba8d77294c35d47a794a61e9a2c1ca530b050fce55f83f28d3b2afc568869c8a4f2afc56885268aa72afc2a944e3957e2b4427140fd957e03f22e5cad10b9513965688abf09c91e06568878080172b440058c2718750ade56982b68ad72b4c2b54ae194a634ea56fcad118492b765688c2295b7294c69e4a37914a224a022c045005d12664f38499146e1242381c7010e05250e04e811285672b4c370894285570aac159862c95b325ec04889de84e709cc4f846a58d4a119a56bc6690f321c3a56ac799156d2b4e56989e31c6226847194ad39c6212f47194a539a62201469945d5989a145a27bc5d513b909ee2818a5309ed09de13d8277072d2b4660c820b18351c5661f8c4b0e292b3e55a84c8959b029c6ee4acb91362092564c6a908b1067e445819f0bd52b1e2e0889f0f76221a562c9e1124209fa561cc290b6a30c451044c5957e2da409384c4906f20e454488369583244421747798722270c3bc49af93ba0c1418d425b8c42096a251cabf094626ba55fcb3d01862cfa50acc33188e285255ec4c91a2519f64ef88a50b1619f255dc6ab0d5a0e42251c4a301fa18545b44ab98a5e1eec44f87d6956f277c44b85ac8f8b1f143e385ea94f3209c322867e949f119c62e8c7088fb02a41cb436d913611f2035c36500d60db223ec58b1049119e53c8466889329e43c18c4d089231843c58c750f3a11f42c184c90f52344c0578d290f6e34f452788ba88b329e422c4ab594f211f23c4ca790f112ace53c84488c2325d43084ab18b72227c44747e78196014401744a1893a128452e475189420f5a01cc9d500721f9a2f4c7bb0bd1092e4008750848b092c1228426918314e44eb47a599f6345455787931a7a1e946a887a91aca02bc6bc87b70f82230445d4aaf9a2a2532556c9e71372200438348e798c2145c36d88e6955719a44be82248833106420d839687cb0f944f24a8d933e167c52b480f901e2a34554469f98061a7c6024a158b6a317241ec41b14291f6e0e487db0d190a3e424828f1079203e408880f0e092aa6408880f0c592a9e45a8a54954b346c68e80cd120d2a8e4bd89e8802300444ec4aa192ae1afc5174a558b9a0e443dd888a8d1f1a3c52a868c953f1cfc3a589f2953b2a5c1ee4a99800a0e8a50ac419142919de200807b0ea913ae27c89a90b32142a115c22b044e0a1c04985ea88ff26e42a689e881ff277c2758587135103e60458676802303fc07c80dd002e00441a3834313be0004402847f15312a6e4f1817108012a664ee805713722a624b0c9b912c12a663a3831a88ff26e42e885d30a9a144423f897b13c12a5e132825f13e12a5604e8622952709840b48254941727741918a0b06412a4668d86351a392a1e4ee8a8180ae0c6a53dca7b0c6d29fe329863694f705cc329840094f331fc1438c7c833b06745f88bf8918f1fe44634a7793c219243cc8705151a18b253ac66912f60da2059c2250166089a4d1c20507c6268a538c0910506089451982228b030e9c2c04a6d820204141b54a69827a04dc1b54a65912e2284501812906c914464f184b70a21298e4f384e9112929860b7840a8e3727843bb8a7d0e35297e4ee8057078a0c6a52ec1e903ca27c252cc57f090d295e41a8a85106d29461cb8621011e019e033806d08ee02ea527cd510a5b37b46b28ddd1af21f0405340f181e214b251cc6cf1ae9287e4bd89e09437024411249a989f20e8c3cf883e92d71e3c448496793c225ec413896b143619144b34883900222d4441478798a609dc62a47838f0e1e0c6298c55189630fc51c4985912e1fdc44742978ee20a5c2f54733937a1cca1a8c62d06a21cea46ec0c30e611ed668d87e91a391ece4f0856913e626143bb47b18f621ed2266c4cd0f6912fe26687b288cf119c25f445588aa30420cec19d18251ed64d487b4898f) (q (ReplayFast.packedGroup 6 0x18d427c85370f9d2e6e5cd89bd08552e6e45a85cf0dc52e66172855896af262c5ab4b8f85c60c821b0c36106a61242597c4b702e2094254ac6450e09265e25b899694431d0c55d87308eff225c2f2888a8c770404085863a8cf330c45108af887e315541f88adc88ef2cbc23b87f707be278c5b289e088ef2cbc4dc847714e619b45cc8b2f171e2a540618679061626e43fb8897111a0f2c02b863914b60a6a33cc4770cda2a542e8873d122219bc2af88970bca1f4433c877e9733275444d85c312a214e42ad4a5b80ee296a5cbc897172b17945544aed864a296a54acb2f13721fdc5c784770cda015c176829b0856117c24289b90fee0bb43a38951140a0c6c2fd80a100c602dc030844d0c2e251622e816e8a0f2bb4192c10102160c9223bcb2f08ee157c2e885d30fee27844bd8b6512821fe4288862d05c618fc283464f823e2a52283c80b145d11de23b8506886b251421a450793721fdc176842a88ef11dc28385d30ba2092c4f046398202042c18e424b8d6e1fe4125450789062e3c59785c313aa121459f846d0702009c37a80570536186c2e880c30fee225c5c984f5072e04542d3800307962aa405085e50a0e2e440224507912e17442e987f70a0e2654286850b154213e43278638972704040858a0a88ef2e3c23b4b918a222cfc05b838a88ef26e414d8b910d6e197c39887490e8611dc4ea4b91965e26e414d87f7090a11b41c0861b004e2e4c4dc87f705da015c3fb89b90dc61d1c4e9831b021602dc5c8839688ef26e43fb82ed090a117c02b8747140a11dc2fd4b9393aa1d2444d89570e612e460b78a1c971f25845974b8d93aa170c3a4883b0a66209a597c7f113c22cbc1ef89e30abe1e32597c30509ba10aa3c6c94112f6225c4dc89e90d821afc2f287d10f1a14c45974b8b8abe0d6c4e04b89887a0b4c2204b878e62299c39b4b858e8a2e0e2e18730843f317455a4217842e087c2494b8181fa128c5b484cf16a92d2e2648b4a8573278449182b90cfd1b660c986470db1183e4ea85350c1e1dc204bc9d50b7e025a5bdc06d072d2a1629a8770898b27545aa84c48cfb2a1433e4b799a521e9a5bbc7990fa111d655283c7152108066e08adf1aca1eb40578200856f0adc23a4b7581422812139c2731591285e1048a16938323944e085ac82c7058c1cb4b739aea0a2a580cb0105152dc606083d096df0fb41f5891902de195410a809f08152db63ac8d1296d708241f68655068e2cfa5b3c4a5041224642748b3f14112c965928a9096cb225c4dc84d88ea30854349428d851a1d422c4c8490b1124e62b489f312721cea5b1c8310a420e425b0c9950972153a59ac6f307a10d7e1d2835f07422cd25afcc6915f12d761e7863495df161c57748258b0e2124412478d91961e32529ca5304492cae57287a716552c9e0578b2696b718d43e74b5999fa33cc56d4b57872220c4320862c96a3174c2e88a2f10621e463c881428db31a8c38186d8899719a44bd8490891b1234265424b937225ec125409793aa22942978096969f19a45a04a45948a12420a3c14713e12d3607e85509697344c5a4cd2915bd2d1e6ac877c88530d1c214454f867e153a5a2c4a5012208a226ccaa315421ee43d084d896872b946b245158126145258fcc29186216a458f492f925e2c4a56dc4b30ad6341c35841319bd204c252cc1a7129d09f62dd8a5884e7314c62a827d04e508066a6820094c3191c335478980260054530444b8f12112a559cab308951e2e3c4878a89832acc3c542b7856e1302246c2b709191e9e56d87a695cb2b6c6a94adf95b6354222ac45515bd06760ce8ade956b31dc55a4add981e2b7223fc80108fd29e64f089411a3634743f58a790c692b5e57289de8a6714cc4ea4a3792222b5a4e9c9dd0796015c18f480f901e27822e2c1950b891d1e1e2874691c3007c47044d983121362231c3e508c50a461438290937728dc4ef427b84f627524c7c98f13b11a7635988cd0ca6213a0acc0f302b1151e02c89d30a8d114e02c845288b31a7422c429993760a644f84a15987e1c5450a846798ea31c455a8466943b048450e4b41842202141124b3f810a1a4a484c99f0ca6242259ecd791ab2359259dc9d50bfe209c2c3827a95e327846e08629014e1edc6ee8af085b30b641614a5b89ea04522bdc0890af5020604c8080915322a452d42019af235841004b399a2634a259bc74f0e8215a257bc0af1af22bda4a1c12b12852bc63148b2f1bda387c5784b35952e2c32599cc5d0d490f4e1e98a14966335642244a259ab2358243fcb2d050e289443f85ea8d9313e441386c907452cbe2a68aa28edb03cc1124097812e27521e6c3cd0ed92cb632e84a514a12cae3d48b299aca02bc6bc8b278f822c8e6e989e313c2370431488be95eb13e44d54aef90921da2570c5cb0b511aa60ca8aee86db262c1b6469d8d3a16d435447979ba6278c31487b71b822bd2364c79f0f2e1dca211c42315b915ae6938ae0899f16dc3af8b1887a72c8c62e412d96fe04b45be413187a6133c15b86c9098215ac23a412f825e04c2592c3cf15492c8e36d8c3e96132c2422c456585360442137c29b140909ae6298c550a3e09bc13585649643131c6ee4b0996121aa20e3c1c70bd52c465ee89d713b22fc44768b10963f16d462e4b1d98ea2ad258dcde50832) (ReplayFast.packedGroup 6 0x1744192886d0f7217a42f2885f0c7e07244f0814d09ba17442af847701fe1fb44a0889713aa278c16b80c3064a179431f83b70f72217c6fa886d024e2d545c98d0719e61b3c6ac8c691b02134c52389bd09ae2da407e876b033a002c02b8e1f050e1d0c3a5873f185230d43c184c1066e0b8c15d8849108e210c0e0884919e603f43b5819d001630a461a8783098237d44f189d5024e2d5444b89e112821fb43678d591b02157c18a81811a362f6c3ce83f112be30c458f8c4d0a2e2be458e8cfb0992146455787a70402350c1ad8091102600b407482c70e0a047c27a84b908320cea0e0c51d0382157c12b8683071a1f3c4ce836083832f6c1f8895f18622c7c626851715f22c7467d84c91a1e344c55787930f4e0ee46a182011626292454881c111e211420e4c73705421d6c3b0851105c60aec0e4818114b512b644284e70bd21cbc150898f02de296a165c69d0ba2179416541c9908a21244f081c90d1a1f6c27c87050d2a261c216445197e2149a1dcc9d50abe0d6c04881ce86c31fa44f9433b82ce101a19bca470a210c962698a4709ae015c55487d90fa21474199853b065e0a6424f84ad09260834108802f07150b5e52380b70a2109ce0f881d6838333cc5898adb149a09ca0c0c3c113aa225c02b8603030206cc0e080e701ee13d40b381e0829b27842af836107da05345cf86f5112e189c4ea8b3e82bf12e4434414d86c20f7c4f183e513c2157c4a0863b0772157c23b836107be03fc3f6889718d20fb4069816f16d203f402b8e1f029a015c1e28325059a0b4417482e5135d05366c08b93059a0b4416b82d305d20cec0af844105ca0c6c19083cb07920f0430c842f0d9e35641f283df13c627844a0863b1ba60fb40a6833713c2250467986291b8218fc34e862d084a30fc4c5820910d22e8425780911a860aaa19bc5e507560e2c02483370fd618d427c8ae8877327543a488a50a721f3c2ad85c3086a0a5c419863f089e0e8a1b0c47707de27842af842b06162e7c1b084cb076b27844a088970fda16b431789c10c8a203c4f184b6807b14ec01e438d85c602dc52b838b01420b9e108807c85971fb434e8b50858f275407488fd09ea1f3c34583cf122e1a020e7c9d501d223f427a8b5d0f9d06061ad8181058e0ed416983b8833f174c2e88b6281ff073c4ea80ff137a0b9c52140ff839e03fc173819f0412157c4ea89e11136189c2db87490a6620ec1a987fb019e0e341f283df08de278c4a0863b09f20e8c36485a3000a1f8405082cb10e60b4431082e9009e2e621c6c9e10c4e10aa0cfc7fb13aa14042db874913c2226c2af88b50b420e341f283df13c62e3434e899f0b46143413f83911022067a1c6c55f1136189c21542e781fe0d4c3fd80cf13c2073c4ea85b70e9214cc2af8305069225041c684dd01fe0d241828353019e0b9c26e83050b610b9e4f1881f0caa114402a83cb05cd207e182842a871b082440f83e507be11bc32a89e300aa0e341e582e6903f1374182842a871b18ec27c8055060a278428580a10b2e21cc1d186c904c2098c00287e1072e01241c6856c8c77278432289230e750b9e31d89af05ca0b2c16782e681ff27840e789d50abe226c31380ff137a137452146278616224207fc1cf0412278423b862713c62e344ea85b70e9214cc41d889b0abe1fb445a80ff07ca09fc43484b9135219144a0873a8c4f0f7c1f784b6886b179444840ff93c2157c21a83ef06c2132c25c8a9501fd146618a8d1b125d11464cf85a114ae0b8c52f444d8202042c19042ab8b6a1dac0ce8c29186a312c6308b1d0992002c3c284c11bea1e9457c8ac307e22f6c217864b0376097c30b40678116019a0e7c55f089a137444583e501a60f7c1f680c713c627844a087ed116a1aa454f81cf0eba1d9410482ab07be278c3f686a913c2250444b83e5060a207c2d188471086218c31f86450bca13e41d585370caa1f3c02a87eb0a310aae3cd882704fe19fc434864515cd073e226888b01a60f7c1f68a9f11160f7c4f187ed0d5222d44f0894107ca113426e855f039e21f43cd882704fe19fc4348645097223aa0e7c44d0412222c1ef89e30fda1aa445a89e11282225c1f680d3018e0f9426e83050b9e157c447872f0f761ee455d881f0b46015c0e789e1128218fc155873b130e21a422884b90e1223dc52b41cf8bca0eac32a802f085e14ec31387cf104e073c0e2860a953f0c1419f838f068e0b2402a82d1064a0ba4172831a903f1ee44f0894107be278c1f283050142167403e85e510be195431f8055103e1cec01788270a761f3c0e8868a927f0b8c18d486393c2218c49f89e110c6261c316488b889a1374182842a9103359458e8b4a889b1fb4226830b112e22d430c444d911622d41ef89e30d52278452383e50b9e157c44b86e3136626dc1a886fb0b3a1134217891f08a209fc40888810416189a228c941104e114451bc5370c1607143e74627908a27844a0855f04fe28dc39d881307ba1914313826104c6000c5c98396923f210c4db89b313c21d7439285690b92204413f4351912e18643dc86e3136e27844a0877f10be18fc33f8351123a209c29b87cf03a21f8c54f869088a3247448f8450974327844a08b9b087a0a244df815904492e6e14181bb0449222e2e78b9b0616225c45a888a973f083410886f4973b))) (q (q (ReplayFast.packedGroup 6 0x21e4432887110fa0c144de83c5059e249c44e87990c7613e44e0883f02bd0ba60bf89d485cb0b8c52f42d7860a26f421540d581aa04720bfc8a502fd0b464cf896c859f0b8c52f404985ba0e5a003c04913ce001c18287f70616225c30c89b90e2617442e9855f0593279c3fb89e1057a25ec3fc8779105e1bfa033c62100ce0e5a080c74902010af64f089410c7e234c29141f18bde0a6a0e8c9e70d6e28f20a4c2e314ad04de1c580550a2504064d3873081eb07c41cb40e7826e0402069c417082227c2003c04901ea26f400382ab13c1001e02480f5137a279c3f8814907ca25bc2af89e302e214944f0852312f6191429f86ff15c609fc105898d1326001c0a4804913ce039c02489e70fe203d40a489bd07ca278c4f0897b15c614fc10583e312de034c06381d113ce26f44f085250a4618fc3f8897b0a7e1b0413a41d180ae0a6c1e28a9315d9039e4b080e6800f27543a488a50a7222a441287cf0ac60e8c19c81d110660f6c3f189f30e46001c133825484eb173c45a8274820304043ab42998532278213ac5e5130907b60f689f082fb33ec5578d1515be1e4c6b287a70f5e2bda0a4c0f5137a01244f387f10abe27844a08897053a015c14d81490d7e0b1a0a4c9e112820aac4f1817104ea279c4bd87f10dbe199427d84070e7a078405b817d029206cc15e42c78d8215345cb87f9127e148215ecb8905990aae4f387f10c390a663228705057a1a4213ac137020209d207ac04913ce1fc42af80f513aa1d2445285390ab610ac1f289e113ce26e4452897b086a1afc29f40f580920a6421580e78092279c4dc87f107ca25bc069829b00ae225c2af89e10f1a25ec4a089e30a7e272c571817107c6082c35f86c10c3609440b784350bca141c07a87d1171614ec073429d8f760fd214cc9e713721fc42e788b5130a1eec3dc854d08560f9450f853e852327c454b8281045109e63c58466801312ec14e800884eb278c0b8840484cb009c37a425f8d5e2a8a12ec057046f0a6c2894217916a173c37141c993aa162c4f541c1912e1fb43ec86190796274c49f896d0c6905e6488873c81ff05cc21340cf8e8605e2056c27904ea0e5a02ec0b305220892024c04906a61fec06780ff00ae02b418583050592225c1678619069a0f2c1a5805d00b6044414d4163881e07220a6c63f0d0d02b602483530ff6033c4f080570abe0b244a082d1059e0ba41a680ad0a7226ec45287cf15de2e4c0a6856d06360cd431a82e5079e0e5c2e1803705dd05363fd88a515de0f2c1e2834b0b860eac27389bd0b6210ac4f183e506a102b60248353019e0b24167834d05a20ba43fd89e101fe015c4ea814d137a1374523846909020d2c5c9805d00b6070405680ff00ae2754024814d08d212043fd84dd17260d4c06782c9059e0d341a5805d00b607041d584d3148e26f426b82d105d2278410b80ff00ae2754024814d08d212043fd84dd17260d4c06782c9059e0d341a5805d00b6070444b89bd13c20c54273823713c2053426e80490ff60d4c06782c9059e0d341a583ab172e016c240825d0d3a058a12ec14d148e144211bc2cb13c5085e18d893f02320b9409284f502ce085c203869d0596254c5b140ad93a627bc37182e505960a6c0b885a708e2097405684f4842f05dc0e4c4150531070643985a7024218820b1c29b165d05360a6804906a6033c16482d105d2015c5c9855905ca16c20a6c04906a6033c16482d105d2015c085814d13aa225c07f8c6900920d4c06782c9059e0d344f0894119e61b3c6ac8d430ff637045b480fd08ee387c1e5838f07920f0430c8d8106961ee43dd83ab0422016c1c8842b07ca0f7c23784610dae278c6e986290d3a30fc43982650555053618d82e507be10aa024c9e101fe11dc2af814d09ae137452384d300920c2c05c8309173e225c31389d5112e157c4f089410fb226f402b87ed110a2aa431c80c3059a0b4417481c103920c74172821713c2275406182cb0536193c50e81631721085e14d8a1d058d083e1f889371629072602b8333065e0a620e0c49f095e124a0c0cdf50d7101260a684dd137a278402b855f1282225c5c980490b86224429c869b0406139c3e789d306360cd405b82cd05a20ba4172821704120a6c163404981fe05345c9889709a6291c4de84d700ae11dc4ea818104120a6c024820f08ee03fc0a68a470fda2e4c4ea818100920a6c10489e1128226f402b855f0186174c2e8864f106218ec12f886d0f72179442f863f089e1094316873b0926262c4c384b90382072440c860303c206ec11b8a4a83931f6c424850b0142169c4e881c909e9097e14d8209112e1fb402b8aa90f3624fc2838a0509f2186c05084b9106d083e27384f70636281405b809d059a0b4417482e507f6265c33d826504be1884506820e858f18844cb42178b861fb413e85e90bbd0726310850e8383247439f87190e3a213c48088f9107e1c242164049853608244f18511165e265c25b80b7013a085c0a5816f13c6015c2388b9102e2012448581e08303053426e87ed112e27844a089bd00ae157c0c0869d133e0b2c44284e70bd2179449f84f70b3e10342c88839101e19145ce418193aa03fc0a684dd0fda2e4c44b89bd00ae278c16b84ad029a0b5c4f180ff13aa13743f68b93112e27844a08a47137a015c23b855f0186) (ReplayFast.packedGroup 6 0x101c050809d03c215d441e80ab139e13d44d183148137026c43940dd93c6279c54d84fb15c61b7c36087f881af18841968a96800f034426e889709a6291c26b89e102be1fb410b8057024a082414d814909b2037406884dd0fda057c4f0889709ae291c2698217024a052426c8e1f0c5233cc63485b516d203f43b5819d001630fc3c284c10536082409386cf1ab225043cc829d1b02370400380c30b8617445aa883107e618ec10781cb186e1c546fa886d0bca2c7431f84c90c5a109433f898b15862be40b18dd301ae05f46a18343102605fc24940dd89ce0c6c49f84f7140a040c050809d039e11a406e861b09ea0e5c08a804304de05ba0e7c2090fda225c4f089410f32092c0e783cf0c8a248c27a83970e0a0cb402183310cd22a5c24984af055a27c2137c16b03c1092e41b84b90b5e124a0e7c849173905fe17084b9107d058e59788ff12062baa0a4c29b0412015c4f1851105ba05c44cb862103c214ac0fb851d07822a5a092c0d109ba1fb40af805713c2250444b8799053a049413782cb133e191431d84e7110a20c449f85e90b3e10344078836824b034426e87ed02be085c02b889713c6073c4f180d109ba1fb40af821716d203f43b5819d0016049c02b8c691b02134c52384d719e6030c2e185d116aa0fcc1078c370f0613046fa851108e205c414d82e305ba193c06d8bdb12be30cc6268517163a132409289e11282225c3cc829d0496387c6ea87ed0d9e35646348cf31b820f2c5cb8149057619b431f86b3109223d441e87431bce1c1458f881302fd049650e8595072e04940b141cf89ce221418d85e905be0b7439782a1131e05bc52d417f95f2350c0be40db9032078206cc9190715035e67980fd0ed60674005812707e6083c61b87830982341c68987931bea37044f08669131630a46188c4718ba2be467d894d02fa343c3d38d430f52024405787b70d7a0adc36386b91bda377405387c11af2359457282770cae257c5ed89190e7a2adc5cd40d193c225043cc815f112e0a740bf82c908560f944f0879912820f7c4f1863b0fda0fac1f6816f00ae05fc44b815f042e09bc104829b0c9e03444f08941112e05fc21583eb07da05bc1ef89e30fda0f943cc863b02be085c13781cb1bea30fc5b480fd0ed606745b28d591ba631a40938d8119e6170c2e88b5507e6083c61b8715159e33cc2da80fd0ed6067400587850982341c68987931c3e1b3c4f08629024e250444b8799053a37043dc85e50c7e18b44c58c2915862be467d894d0f4a343c3d38d430f522d9c0578bdb15e2257c3e086571af209dc5a140d189ce0c6c49f84f7143a16545028103072e028404f861b0caa12e4017883701b2035c06880db1092073a164c9e712f61fc421583e50a7e1b04147c9e7057a225c4f087990bca0b2444641cb8f3222740e5426f80ae225c4a0879902be0b2c273893f09ee0b4431a87cf0a6e1b220e5c4f9065507063f6821682ff27844a088970f320a740af87ed08560f940bf842b07ca1fb44f08941112e1e641ef89e30c760f14167820916d61f9c29d8b770f9e21bc27b87eb0c6a13e4147883f16c21da20bfc9e712f614fc2a682e51015057e0e0830b02be26e44f382e913c205fc4ea83ed0dea0f7c4f183e50fda0b5c1e5809f0666015c13741c182be1fb43678d59038216d461f89b913ce0ba46e089e107be278c1f28df51c3e29ac6c089bd19e6225c3cc89411a0e0ccc5b480fd0ed606740058785066e0cec6348191039614dc2608a7910d61f3c3ce83510fd60eac27b8a0b0caa095c5ed83f1186e1c5458e84c91a2634a43d387a9015e2c8c3e08d791aca2b9428c8cfb15f20ce4561433b82be26e44f382e907be278c1f289e112821e6431d84f9038216d461f833316d203f43b5819d00161e1444b8cf30fda0a6c02b82090c5237046e983ed07d637d470f8d81137a05bc0938c6909820cec4f0894107ca2dbc1418919085e1b5c56a865503762d3a19dcbdb0676350c2528091065621ac3dc850b01421e242d38655024200bc29d80d70696164c0e983a312760014310822886972504535877f10be18fc343871f0a9605cc213433b81fa1dac0ce83f1186e1c5458e84c90fda1b3c6ac8c3f142a1e944af8af916aa0db45614339931629da19bc9e10f3229ac4ea89eb02fe15fc2c3886b06a10cae14d8057041218643ec83cb13a624fc50285950656028427a88370972186a199c9e112821e6431d88970fda29ac45a86a906a21bec2ce891f09f20f6c51b414d90be0532197c7430c921a320e0c15f1372279c17489e107be278c34e83ed07ca1fb40e0830b0dea0b5c3c889410756216c1978390838327844a081c0865f1e6414e41c182be26e44f382e907be278c4cf87ed13c21a741f288970f3218ec0e0886b0bca13ac546853700ae0b8c3e787eb0641070602b81c084ef2c4c5ac8afd019a09dc564431582de0452174c15f05d20c543f682d7079622d44f0830b02fe275402b829b140a016c37286f4864b0a6c3724315937a10aa0a4c6ed0a221bac0a442e9937226f417489bd08550ba64f087990616279c5cf83ef0922132c25283b485af0c2c44b861882bf057c4dc89e682bf0c1443e886505ae0fb44f0815f07360d1c4a08055005e14ec5bb415f93c221f417489e112820b5c1f683eb018e27841ef89e307ca)) (q (ReplayFast.packedGroup 6 0x1a61c680690906117c24284dd148e26f42078415055202c44ea8283012226fc41689dd061624640b78081134a0e5c1cdcb93141e04e40828a0a864f0c9c54b434b8e6a0cb615085fa84bb024441680d8816312141c68415137a291c26e84d709a6117c2078a83016220041ea40b193ba0cb405889dd04ba2762058c9dd0f722a0c185860308720f2c4ee831b063e073c08180d701622c32196c05713b10aa63dd87b90a9a1fdc4bd879908221b8c19680f3081a275415487f7082d0aa62f282a901260e6c565432d8fee1eec3dc84110dc61e644bd854d0696106c048882d0659106e20b89d486971eec185834a882f15fc330882b1595105626e840f0f761ee42a68a8300d2120c4de89df0c661fdc4bd87990b5a10443718415090601a41c6848508be18cc049882d065910564ea857f0ff220a44b942a981e60aa4529434b8ff20d2c39e44118b8628bc4ea83b70659103e1c680690906117c24284dd137a20043d189d5081e0e3426e89bd10021e8c4ea806908be1214048882d13ba03643c4809e881f18cc049882d065b277419680d8881b0a0c50d43d386161cf21dac801138d036637a80d884cb059406d406b9142120c22f889f112e27541b2806b010e09921c6c9bd13c2277435789d900ae09b44f1823683bf25f43fc897280d3120c52389bd00d2077c3578017002a277437a890f13c62784136c97d07e9077e03486af071a277c000846d09a6135c52389bd0abe02dc05c82c513c225f4136838d13be02e405b89bd03be2772136c26d003e10342e180c307a6275427a899106ae0eb41fa89e308120ed4069440d93ba1d1c54389d884db27744f0897d058a02e405b86af000209b44be85d308fe19dc0fe839684db27743a383f50cee27fc1cb426991c209a413689f087f727743a38a8087eb20044f441df83be02444ea43f18e8e0c6a0efc5c30e8e2a1c4ec4069871a277c4de8069012227542e181df016e02e44ee87470636015c4ec41df89ba0e344ef80690122275400b8001002a120c52389bd13c2277437a890f05c20b6444f80b193c62324400809113aa170c047809307aa22cc4578aa113d225dc05885ff166e140a058c9e3132a1dd44ec8173103227e2034c38d0906117c24284dd09a6135c52389bd161a01a458689df016e02e416289dd03be098c1f783970e8e013418d406986ca01a41b388a102f6050400b8001002a277437a82d9100227745868aa1016107f64ec82bc83bf2c3413040b187de1d1c0588397137e01e405489d9050e015c0ef40b193ba01341f881fd066227c4058850887e313dc4ec43ef8b86030c4ea8283137e26941cb43db85421cba1e9c9e10ba628bc2e887f90c821dda1dcc91d125a1d521c6c38d148e0ee426e87f716ca27821dcc0b713b214421dac26911c10e6e4bd8829105620544b984870ff10556141862100ce055430b438d93c213742418a47002e00543fb8b6513ba278c37a890e86db277403d89d885770aec4f34361937a26e424c435b93b2015c192435392d21cd209ac9d5011a0eb409a80e286a330c438a8c4d11cd017e02f806506cd0d3e4ea858b1136140a034c07100d20d9a0afc4a30ed62fe458a8c3309ca0f4c0af434d87c60f84063434b9222148a159c6b905650cee29c89410d210ce66e08b2a866f0e9c5b84333894a26f44dc8496865b085459f432b93ca0c5621c842e8137198c310809a86270c2c3eb4311813e1592186c38b061a1f9a174cb69024e154a159c6e105661b1c4de848c85cb164c24340f5980630144ec843f01e90b6e03a80a313f10b464ea816f05a2200447d42d180ae1652165c05705361d1c08a42c993ce265455642c787961b8a15ec1e7009e1762147cc29187e16d4581415f89461dac5fc8b150aa2172c58f8c290a4e16d4352407b800e057c03d87ed05d909fe4a08b7680f701ec2e885d304fe278c4f087ed058d01ee164807a84ff001c182815f07be279c3fb828e80f701ec00383050fee0b5c18589e30796015c2e985d1112e278415e897b0f3225043fc889d145e09fc4e588d510160c441d182e3078e0c7412581670836101203dc07b05931fb44f082c7800e0c1416b83cb0b9e015c2e189d506162d441db829b0dea027c502407b800e030c18285cf0b8627544f387ed05ae0f2c4f1805702e2165450e829b08e212dc4ed811f00f60e5a15dc4b709250ab62f28ab085331afc4a8424b866a241a040c081071502ae12584f680f702ac03d81e081032adc0b7808084e70f2c137c31f0497040c18d420f8e922e0a0e7c2e3063503fe15080fe839702fc017417f82ca09ca0b1c9e70a7e1bfc105899a8293153429f41258b061ea206ec3ed0855001e00389e102be015c09289e112821e644ea88a50a721f3c3a4815f0fda05241e2816309ee03741f283df0c6a18ec4f1416389ba10aa0a4c9d5114a1d2429c855b13c225044548799147e27ac2e185730cda18fc2c3820306261a4445989d3069e0b6c31a89f313060a62092c2ab13c608da06ec9d50b860a5a068c165072d001e00389e7057a27844bd80d112821e640af87f1112e0a7406e89e113ce057c15589e3057a173c13a86c10e5e0a8402b851281bb015c06e83e5058e14fa06ec9e113ce25ec3f8829b00ae225c15589e302e21e6406e82e305be0b744058a2f0a9a0e442738665140a) (ReplayFast.packedGroup 6 0x1e602b89dc80cb2754360854d0e56179400082990b020192003c06913ae25043438531000e256c36086bf1235001e03589d50066200422f8485137a2e1c47a88dd0542001c08f809500c6188c4ee400791ea0a844de873111ba2e1c03489d900d600cc400848308be11b424284d309ae291c01380ed054217444eb89410d0e14c44ea803b0d1a001c4ec80d3015201e420f81d6800f17444638173054227543a88261000d03b6113899b00e50256113809500e5034e40582e30f7200044ea80ab13c6102409180eb05a22772055c78f031e0ed2003c9d913ba1bd40038057073607640eb40a58536266a04ac9d90536266a032c9d504c20192039c6af012901ae400806913ae13744de85c30dee01ac36086ca80d713742e189bd00d2275c37b87490066200422f84850ade2764150806b147e1b8c1e5860902220284451867080d7137403489d70e9215bc15089bd1002227c4ec85c307aa22141e589dd0616288a032c75106d20d941c58129072e0094503405f8536193a019c2db13ba01ac02f89d50066120c24289bd00ca2cfc05280730716014c05587470272041418e40ab93aa01cc0b7848509062cfc23680aa80e711b4242802700e601c412a40a5814a017c242848313aa2cfc22f80d30042009c074c6f50735034e242846d00660194241805f13aa2cfc06180ab93b20d6c1c0838b0dea01141cb4065937a01a44eb805f13aa024410780a500662004241845f00ca0d9445080e909ba0294241805f13aa024422f806506ca228403489d713321adc035820f100211b452385d101a60f2c30c87b90bca217c31b8a7f14f605cc32689e3080e25c4055890c81d3175c089839b09e9034e0698139020a0c7402b89d881a7275427a89d90186015c2ca40ab80061772032c6b700d6017c4ea8091041e00cc03489d708da134c26b8a47137a157c094835709ea02ac54181130ba6030c2e880e90cb20a044ec805700ca0a8439b866d10be1de41da842113fa278c121811913c204fc4a080d30e7501964ec805713aa04a427a83570186188c0328397006a1422055c9bd09ba01a403581290d6e017c4ea8033100211b42698a470156030c0b786e30bae03b2055c05f13aa01ac09484f5137a137403483570d6e024410780a50066200407580e900760a1c4ec82cb0ba202ac4eb87b90bca217c31b82a712822782055caa90c32045c03280aa82271adc39782a113b2015c4a282ca80d7017c4ea8091041e0294019880100d2120c22f84dd137a283c1b488a100d6044c241809108be0da44508a0f015603e2089c6e30c32174418585e507360edc0ae406b93ba1374450880100d2275c241846d090a26f407c8b3f004e1bd41c5816f00a601ac1e5850680d7277402986e30c3217443dc85e50552217c31b817304aa086c226806b072d03b62af89d7076e01cc0bc82cd053a0b4c22080ed10da180c397843d054205d40ee40ed910a174451784210ef102ae35b89bd13ba01a44eb848308be009c0b780ab0dea1d42055c9dd01560e6c50940ab879627742af844d15da0c7c1cb82a1066a1cbc43688d480d70094076405f93ba0294019880100d2120c22f84dd137a01ac4eb87490b861adc39789d90542015c22e81ff0796227c2eb80ab0636057402f406b80d613742e189bd10021b8a035c4dd0796170c4de880108da12144ec829b00ae0e0408983970c7201ac055415d82b20b3416a815c83ff170c371412b86a62772035c06b0bad044e2e1889f03fd04464ee80570222281408980c313aa1d2444f85730bae04ac1a5420f900213744de8216814b01a44eb89d900f62772036c07b13b900ce03489d70066277403d89d880670004400806913ae117c236848509ba291c4de838d12b601b416280b70172278401989dd0abe275c4f089410e7602e405b83b9014a1c9c4ec805707e102964f0897512ee275c4a080b7058a000410789d515b2029439f871909fa1b8a052c7310d0e174c2e88a2f0076231c53d817304aa188410d80ec806725f439785c30ba2275442f8ad90e6e0a1c4df8a5101da00cc505406d871a256c00b8001002a01a44eb848308be121452389bd13ba1bd416c8317148e005400b89dd0dea120c48789e305860b64170838d12b62554000880100d2275c22f846d090a137426984d7137a0a844ec806d0e4e1c5c42f805f111220d445080a10b3e08741b2406d841e2754507840f1142083c4ea89d905420d641d6896100ae01b439888dd145e18dc53f817304b2075c32780a4881f083c4ea809106c90c5e39785d1145e217c31b873713b205cc14387431266015c14d89bf14a228040eb405f93b20f2c45a89d3062e17ec02f8353140a04ac2b940a58d12029458b89d3106901b64ec82870e861c644df806d045222241cb817b13a60cc4148421d843a21ca1c6c001100201a44eb848308be137452389bd071a10443a489d5081e25cc20a89dc882301a44eb838d00022004241845f08da121426e8a47137a10442078973132a278c3fa89dc882327644eb838d000227542e1841112e615bc2ef841706ca228420d8884882b005c00a86f50829106e185841513b9105e0498487043a02843748872882b243c46b441193aa170c4eb86f70d8228fa207c09106ca2284550438d8abe18b44a089e080d301a44f042a992ca2a82058c07913f1))))) (q (q (q (ReplayFast.packedGroup 6 0x343c6b68d6f05622b7c42b80a5084335345928b12883726f42e7872e882f17342f2888687ff374c1ff8dd482af06142f28156828f289c4ee413393ca1bd42154041808204ec099814682ef23c456980f4828f05dc0a3418f8df2000c08a4167831e059c1cb441592221802187c9c305c1026618780448107020c04c876284af0c3c12b441194fa1f5a207c6f5086d10261f6834687f7279418285b087e3266c41a43d79b82359c3d78079164d094e129825087ab2d1c6bb43cf89ba0c141c041578cde055a1e6c9e7148a12521dcc9d710be1a1a1dac9e5061210aa1d9c8a5130e24f43a7870c876327941ef8432871b1abc3a2882287030cfc19b436d8536015c0f041cd896e07321afc5790b1e121a109c213042a1bd21aec73513b20a8402b842686b312f44d089e284ff0f7c4f089e3060e09fc18289dc84ff1fc413f87b906b227844bd83df08fe278a1acc7f113ba0c143dd827f8912122c1f683eb018e09fc4f0800706be0ec41d38ad701261d8c04f427f87da0fac0638489000e1fc41af83ed07d60e2c1d889e104fe0e9c1d889e10f3225ec47283df13c60d741f683eb13ae0d644ec427f84fe275c4ec82a913b90d7e1cf83c513b90d764f089410a6e259a1acc38b055227721abc4551806067423c8bdd17b628c4602434b93aa22b41d94335922210f201ec03d13ad0c9649c89e080df01bc4ea431786ba0d7a0e6c1cd13cd034606889d88137005404d4137826e2762183c7f716c9045e1ef8116804f138c013427784ee27720f8c1f113b10b960cc86d8846f08dc4ec42bd857a2762170c8cb00d1037606e89e485b70c944ec417f82fe276216bc30505ad0a361d7828c85ab153c4f342d3919e2782168caef13bd0b364f38571091d0b2e4f3870b151614fa161c58d13cd02c61a280b081570c2c05542a9860e230a153c207167d0a66184891884fb1fcc13e4115822a35b2140c4dd13c9098600e801901e9090e011801f01e9087601d80e480570c8c015831a841f15dc17241ff851635d46bb86cf1a8a1df20fdc53f07ca10aa0ecc8c91481075e4cf890483a70f3c37c41cf92ee18420e6c8db0cca2a3c38341498292279a0c7c1dd005211f20bdc30b085505e642f8a2082bf277c048836506d226fc094806682bb37a470e84d08287278c3aa8a2b080904fe1bd8a5c825704e42ac412389b60f342294119874a0e8452e4117800e12dc50b41159ade0ac445e411393ba0c1452f4111809e1422083c9d70c7a1d4a030c3c500ae0182076c4d507ad01be4ef83a7010e03b44c8836900de260207bc11f0fbd03b64ef83a7010e0d92069c899074503462ec81dd009e0342014c1dd0052109a067c7450ee2140c29a8585104d02e64f389b910020744547896e81671fe44f340b1810e1d42055c2e3063502a60478b0c814b359c3d780af0f6e1af415b86c70d7237b46ee80a70f8201e65128d7a80e701dc284877b072d01ae0c48185030e2a9a034c78f028501964ea889f1131001e00389d880671b3c6a2402782be2be2003c06913ae001c4ef807b13b9001e400806913ae13744de80070756009c01980070906021c3a8403393aa1bdc3654027800e120c2e189d5010e1d42003c00713ba0d6a003c06913ae01e4019880100d2120c22f84dd137a01ac003896312ba27844eb81131282234c46888c9145e278c14d802713ba1bd41fd839b05be0192013c9d70536044c4ea89eb0e921b2c44f87a30a72074c2b9830b0d0a07344ee811100ae073c01388390d2e0bea035c06913ae02544f0845f01e601a44eb8649090a26f414d863f0066200426e8073022601aa04ac093012227aa035c9dd0dea01aa019c06913ae00cc03c89df012a00cc46989e0812b001c31f89e080f301ec4ee403389ba20044de83cb0dc628bc01988d113c100ce26e8801137a0f2c3718a2f0ba22e5c4ef85e511f601a44eb848308be11b424284d309ae291c003803313c203cc1b486491016277409f822701660b8c37a817b13de27c40bb89fc80e72004241845f08da121426e89bd0d821adc1c089dd0536179437a8057015617ea035c9dd00ae17ec338811080cb05bc1c5805114b500ce03489d7012602444f5400780d62754048848508be01a44eb803300d62754067800713c1009e4fc82430a11001e03489d713b201ac4ea80331002120c22f846d090a13744de80070cda009c08f809500e2018c50183810d6e044c08a80c30ba22e5408b402793b200cc400845f090a26f405289d9100226f401380ed053617bc0394027937a137422f8483100201ac003806913ae19bc336802700ca27644ea80790ba20a6c371872f06da182405c805713b901e622f8033090a02cc013806913ae001c336866f1282276403589d51002120c23684dd09a6135c52389bd10be1794000880b02de01e405485cf110502a605480d3020e03dc47d8aa9172e1e241b480eb14ca0e2c0bd813f007600944f88685072e07ec05840a9815602a2052c22700e6029208ac12b0dc5044e2e786e30c121cba076c05713b902e637183cb01720c2c2fd40b98dc60f2c4ec88850b02280c532836514b6142403b816f162e02e44e940d380f211b42428a4705c6277418d86f50f12090c21040ab879623ec55486e314ca142403b89c5072d02a640582e3000205bc08a8a5b004602ac4f181230811) (q (ReplayFast.packedGroup 6 0x16344dc8aa313be0fd456c866904da173c2e189dd13ca001c03780c300c62784400819f13ba130c4ec817300ae0a6c213406393ae0a0c4d28b0d07de02b408f806304e203dc31183ad13b20a7c325840e84bb16344f089b91546277c1fa866904da200446489dd13ca01bc24583eb04ba275c0cf85878cda18fc2c3419f945e1e840cf458d8d7e28bc3d0880b13c1161e4ee89d900ae18dc0b9829b084d15fe3e387cd0c31145e28b89dc88270a7c1e4841286230834416430780ae0c42037c0b1002a00344ef8ab7010a1a4c1a4830713c100b603783a7005915de02884268aeb1f543e9855f13f515c63ee8a388adb0a84397456b93b207e44ec829b11bd05860a7816107da1d9a2b3c8b50c310c5e18b89e68acb1cdc535873887ab35143ee83d48ac7275429c82968ab723b44ec4551894a126e249800707be126a2a7c56b1a0e1ac22a5c9d900ae13f229dc9e305be1442295c07b13b110c6218868a850b0d041a4897f13bd03b62558285074a03b223dc0570a1111de2e1847a87af0a0c32d43398c2617c2192c9e10c82214215dc9d7031206144a08531077109e61ac8995059905f61f586f2819b279c4de820909120f7c4f240a5864a341c295817d16a6128c3b5819d186e1c5461f874515862ad467984c91a26002c3c1844b051e27746ac827913ce0a1c4f28df5014a290c5af84dd07f6253463480cc814b37d44f28d0713ba279c3a282091c3e0a1c4ef8d45094a19742388583154a11dc19c84dd148e085c634880515f20aec67d8dd31a1e2c4c05243399bea279468389e70412387c6348af919f6343c58980a5062e374a192cd070a5605f45a984a30ed6067461b8715187e1d145618ab519e61324689800b0f06112c14789dd1ab209e44f382091c3e0a1c4de8c6915f233ec4a68d0f0f4e27946fa83251bea27946838ab519e613246898af9129a26f44ee89e7116a1fb416b85b101990c964ef8d45094a19742388adf154a2c4c6a683d7062f0f7c244428f8a3233cc2644279851e0c5c6a18d8102fa2d4c251876b033a002c2958c370f061c5461f874515862ad4225874916be1d6428c858313be1b3c6348b530946341c689894d04f10c5e6c089e709ba2792147c28f1b02279c26e89e4851f1d14143817d16a6128c3b5819d001614ac61b87830e2a30fc5618ab508961d244f28b5f0eb214645a984a31b02279c19f82090cba22541f683eb0de615ec32a8099022a129423884770f4e279c4ee8dc107f6341c6fa8c690412387c14789dd060a0c544f3820904f20cfc44a82d507d60fb425a831716690a3e4ef8d45094a19742388adf1ab22a943d58d651af212fc6798b2319f62c0213ccd4315be1eac6a189e713ba37041fd8df51c3e35646b28d79097e2c8c1458d751ac235344a38b11051d033657c8cfb1a1e1b3c4f189e10c5237046e98ab508962be43ac851913ce082470f82790672350c58984a50cba03320becc69187e14ac3a28ac315f21d245ee8479033a30dc38a8b1d0eb216d461487810f0a112c29d89dd0e9e1d043a285db0bce17844f3828713ca0a642a583250a9627946fa874513ce26f4523854f13ba0a646c089e70412387c0488d59105a27846e08a4309d20aec4f18dd30c5205f22a7ca4313bd0c962a783e507be19541f689e3054e02c45a089e10e9a20144ef80f30c6226dc42388430f320c922a7c9e7041212444028abf061610aa2a5c9e70bc219a425289e113be1fb4420453b93ba279c4f28299060a13745b5842a86530ca4193453387ca10aa081c9dd02260c141e28057020615b2295c7490845149e0d3836c8a4b0d4458e451d8fda20144ef84a5092500a64f183df0051124e24a8a47092511ce0b9842688e300640108a5083bb07744ec41d387ca0d6423982c28213074c08a402993b2278c2388511021200a228cc7931a0e344a180c3010701145e02b831a8a0f141c1da8133002a2ada287c4a30aa114360b8842685cb1d142c5898b05c9141e0078017156d140e02b83c5140914062e18b1886e7277c0468373075a0daa27ec9d902e227d2275c4c90f3a344c2c188ba89c727843ca892108d1033e2ff80ce89b32fe458a446988d22782164c8c905911356049892489a3275430685668403312c63040a59b82278456f8d4d040202940c741778d3e05da265c58b0be91176306845c897b19a456c836487ef0f940b983f70ee912ee16689de83bb05940f181dc82cf013c0f381e0805305c40148997165e018c0b3445d8e8a117225cc9dd05be2a1a220c44113ad12b611e8228893f127c4f244a78b4222d417b41d7916a075a24fc3050855125e1d187030b321bf2247c23d168912264f384b7059910a621489e685b305ac42a42c5858a0b62242c1eb0d2e275a187c3910bca0c3a241cd6d06ea35ba240cbdb03662f72066c0cd15fa2942052c8ef014911f64ee8d07154a1e7223bc9dd1a0e2a9459c446d93ce1afc16444698e1e29bc39d44678e2219aa22fc8871512221221ec65507ca279c16489b9100210f222ec58504f511564eb885f128219243a941f383e627c2228c57d0bd504464ec81e70221041e4eb866d020d113e2be85c8888314e4343443f8c920ee221ec4a713c510e65c08b10886329cc342442d87ca10c2212c9d900a208da0becd071a261e4c6a2858313ba33cc67d817d129a) (ReplayFast.packedGroup 6 0xa841358599060a17840be842a84d70a8402c85df113e170c6c0812313ba19c44f38dc113c20a84088805900ee0454679850911da37d470f8d071ab22fc40058607075a2fe42ed858f0f061d1431484cb13be35141358729023e31a4185817b098216c4560842f07ca374c27181b317ba2d3458585d5163a0a3c1f4864d0a3e112468e84750f7a141a135c9dd024619c42658d4513be278402c82a10a1207ac67988ed1a0e35645f8800b0c0e0eb45fc85db0b1e1e0c3a2865717ba2d3458585d50f1631a458e828f07d22fc40058607075a2fe42ed858f0f062774338812319e623b43a289e100b20a8428481eb0cae2f745a68b0b0baa1e2c15f8c69163a0a3c1b7889f0b86044403b81151a0e35645a9864d08a6111c3b7826b069e1fb44d582c109f20b9426d426b93ce33cc5f883ad17f2176c2c788ed0e8a27944f0850903d6195c5ee8b4d1616175458e8abd0c5236046e0811100ee37d470f800b1a8a160c3d480af0b7e0f7c6e98b230f8209ac6bc84491aca186c22886308b7f279c1da85bf09d21b922dfc9e70b7d177e4f1866084c727843cc8b56845f2d24104861b094a023c131822e8a0f248c23444cb913e170c4f084cb0f32262c3f689ab09f2171432582d287d3279414c89e71b0237040888077022a160c3d480af07d210f405843e993ce33cc5f8858f0baa2c7455e8d810a1201dc2138df51c3e18040d385df1692141c57e83e9017a04ca2efcd651af21f04591817088a30a4c01342bf8b861d14398412393ba279433889e7054201644eb83ef08a227744f289d700f6277c29c867113ce1d142e18123060a0e0444f85eb0ac619342be89e10882209c39485de8247275c2e185390e8a278422089410c921ca40d0866d03861a144e185d7057e1b8c2de812288a3278c1ef8451060a10aa228c9e30ce2279c33d872908a20bba33dc74508822782228c30b023d0fbe3a289bd09ba047c5c283ef0b86227c3dc866d1386217c22886e311460f2c5ba45e193ba0c142f0467781861cc2338c9b90542016428689e304da2782333cb6d0c6119966b6837d1add184667d861082a72fc4005858f0f0613043ce85830f5202bc2e58513163a278c6e98abd0c52054a0f9cd6d1ade04241be837503e518b6585862c8cb32c2c57041bd8e8a06f40da86650cb116fe2528498870f30c42df41c3838606d43424123870e048a303c60716d119860b884268c23146430845df93c2250432483ef0bbe20c433046658afa17d2330c78f0e751976634862688a314e422881788cb3070c4eb885f0d3111064eb86490881132e0de81b50995054e3db8b4902a5195e324833a8c9b06f4542464b87ca105231fc44f0a41137e46684de8c7b22841d3888c8c6f18844cd4633987e16d458440799af201e415884208c63252c2d6462f8b6a19e20a9cd6502a60aca316cc470c4f16d452743d587aa1b32311c091135916e64ee8305028d16664f2830501b914be67d859889971d1426545218722270c3d085208673227c13d83390a5e270c2be8b628ae316e4495400f801e206c0a5445d88ba2752259ccfd09650f562b883d48c3b0c2c1828886851735146e08adb1a9a01e46b084bf16460a2c6ba83d51ada35bc15886bb10ae2c922f6c5ed04b5186e55289dc8637169c2cd410d821a0c6a309c263015118462d685a79a0e343a1f8c3c514390286310825b01420fc205ec09f00ae13d405e85a68c13227c55f45ff963a2af2220c9d712821102080c18b031a1b0408044a389462b745f8850e8be329a453687568bdf19a44be84948503232414089e68bcf27843ca8ac48bc30f144ee89d900c2051a2eecae1149e16d22edcb15126e03f21f0c3e105be10022ebc5e5023d17364ee854a866313a42a8432f865e275a06bc0d706621882193cb1d051d035e19380d68b97163438a45c993ba1bd4333838a8aa312dc104855088ef217c23b45c7987e16d42dfcc47043d03f607e8add17e22d322d7c5af13bd156e2a18b0b0ab62f6a2d7c799131619f44dd440f8f02103a218c5870b1a1e0c38a843087e70eb41f945ad9a562b7a2d4cd2b15c9166e69587a68a331d6468a44c9899214622ccc4c91a29164662f8af886af0d5c61a458f86ae30da005c357001506760ce8c348b1b067461b4587833a002a2bdc95f0b5115564af86568a87257c61944a389461552292c4a30ed503f607e855484eb26e413a451d8a3a279a04dc01901350c5618a89e488f711ec4ec41d983b2279a238c01f08e10b2616489e6897b25ec25e41579312150a07bc18702ad032606480f686730ce44ea44938926279a16cc59b0d6a171a065c20505b102660658098898722d44e1888e89172da409384e4887f270c10b44398f720b863ff82e087df16fc508430793ae1d0c21f429f97e20d5c211829f18d22acc58e83ef08720c1a207c783081d10c658e8ab2881f149455943ef986e1c521d6c0fd0ed50c1e61b8c330ba9080661f85b504010a7e0058c370f0509c61ab8c29001630d43c1425d8862275a0cfc4b5152d047e44f85c308bd03de1a0857a815b1a3c4eb406f878a0c1a031c0630b862752031c9e113ba2794037880100c61bd41db819e80c727942c689e113722a8c4ef89dd04ba2004037819f076e018c46489dd0532161c4eb406389d20e2c162820913c220040cf83b704ba))) (q (ReplayFast.packedGroup 6 0x20e04180590536144a041c5c30106031c3a2820f13ca08544de87450e661cd40d086ab0d5a1794078421589ba0afc14f420f8106132c4f141e78d4e0e420f1cae10c4d041e02c8173084d020e04189e70d5e031c3a2856e8107020c08384dd13c906f62a78d4c81c32fe42ed40838106278c4f081bd020e277c0708082837b279c4be89951012232416140e193ba16ec2be83ab0e8a27942cc8113060204cc44f80e10bd614f418641a39b82356428f86f9149e1ea45b68631165106360cb845c80f3341c4ee8d4519f618446878d6500f21ebc587408393c6063435585e513c227941708455020e1abc4ef89e700b227742cc830502fa10bc1f585d9035e020a0c6c9e113c627944ee8107060a10bc21583e500d21154164805907d616644ef85d9035e020e19f86f302060c3440c8215010501a63dc87ff00d1041e06387450b86041c4de811f03461ee455d8734820f37d44f2889f0b8636044f18059020e0eac0c686ad0b7a200c107829b13ba278413582c91c3e33cc0f383e507d60fb437a8ac1085e138c0de82c118d209b20dec74500b2275c29c86490a1206f40f1868483cf0b6c09941e3890a0e8a083c9e513c2041c4ee89e304d6277c0f1830913be01640f3881c83c727944f080c70e8a1a8c4f1836f070209ac4f380dd08562b041f283eb09c614042b281a10a42194c320834f03c5079e123824d084d078e4cf86a3113e170c3a2864d07de125c381866a820f33cc4f2874513c2041c35585d70e5a110463485e513c609ac70f89e71bea227c6c0805913ba0e041f481e3060609b20f1c9df13ba278c4f0826b13ce037408386ab0e8a175c396844108560f9429083a909d22794217843b1582341c2f2820b1b82351402c85d903ce078c524847505160be425a85ee84db2f7423c89dd1a0e23b46e08d591a8a277c5f882bd0bb2108c0f185cb0862045458e828f157a160c3d480af16461f046bc8d650c620acc2878b5306b60d3a0f3ccf313c609ac70f86291bea227c6c08d591ba601641c085d907d2079c0f18bdd0846045423c8c690545041e4f0889f020e0c2c1b7838107d22f7423c858711da278c4f0826b13ce27744f2830919e6341c70f8dc11bea36046ac8d4513be0a6c13689e313c209ac4f389dd13ca084c18489df083a05ac531426d886610f413680b10b1a172c5a987830f162fc415e81dd0a1e04541178abd0992160c3d480af16461f046bc8d650c6231a4159410793c627843a289e504d6279c6fa85c31b0210bc21580dd1582041c1608bdd0846277402c85d903d611e44f183e513c209ac4f383eb19e6341c70f8dc11a8a277c14d8427067205cc323892305f219ac17286d10bf20d3c13d42e596d203f414d847919e6277468389e304d6387c6ac8d4500b20b944f1892314de11cc2ec81eb0daa19aa1f7c9b3136e227c2e180ce82d705ac293876687d31d144b5885f0cad0e0602c81eb0bb10dbe4eb8941020d0d3e05880d88673356417242f98326065412042e583ba11d40c78c6902a50b0602c81b30bb1041e44f89d708aa041c3c78434857f1abc4f342b3987e18b2151c5cb08622c74275429f937a1cd2145c4a114ba12bc24a426d894602c45a9426b8d5e26e41364265845e1b6c10f426384ca0e5a117cb0b0b8d031e02c82a1018e144a0cdc9e707be137421440c793ca066c06389e30d5e279c39286ad0d56175c26e84ca8337031c4ef89e513c61abc4f387230e421c9435686ab0e8a175c4f0844100b20a844ee850903d603fc18284dd113e179411785f70986066c2a285f50b0a1b0c36288270cd62b0417c422f93ba0c1426e8103059e0f141c0881912860ce2037c6f300de0e2a0bec305085505966a28b4882472c4c2d441118e8a26c44bc88aa818f35643038bf1075a2fe42ed82a100b22774683867113ce387c4f28df502221d943ae8a670ebe181406389bd09ba291c08f86e3158e080c30180770a1a200c4e18d451222278c08381fd19e6045409140c793ba19c44f3826319e604443af8c3f11da181c5f883ad17f2176c02c82a113ca14240be8305085e06cc5ee8b4d1616311c0d5865d19f631a468385cb0b8e2af4005858f0f061e2c14781a708560fac213816503fa045433089e30dca18546fa8e1f1ab2132c4ef8d45067e160c3d4822f1aca0a2c22c8b530552031c493843d10360f0c1de840b0942092424a426393ba27940be830505420164088874513ae278422081a10856144c33683e50c7e278a0bec2a100b22774088875f0c0a1d743b28df50ce2387c6838d590c0e2fc41d68bf90bb63604227817d084e03fc284866103fa33cc0b281eb13c604544f08dc10996351409189b318d2054c23a8b070c8e248c233417d94ce1d140be8729088227820bec89f089e279430e85d71582041a091cdc113c2227c6c082a1023e2b1c2eb81571062190463481531a3634743da87e50f7a1eca088c9dd13ca37d43388e1f13ce341c6ac8bf10c0e0eb45fc85db0b1e0a8402c812311da33cc03b8111022a05f44de84dd148e0fbc08f829f1b0231a45c28bdd03461ee43018b4d0a8e2c2c15185d50cea2c74339828f157a062c135891104c6277c6a289e10c52370415085090356069c03b85830f5202bc1178d651af21f0405387c9056637b46ee8dd30cc109ae4f1866082fb27944ee867113ce) (q (ReplayFast.packedGroup 6 0x1fc4357898b137207ea007c00b13be003c4f1804504d6279a022c33f03422772007c9df0016003c1a08045084a28ea022c00b093e2772007c9df001606844ee400b93ca049c0078bf1001601144768d81028a011414d800f010e09ac21c89e7016227740fe81dd05320d6c23d86f501b2195427481e903ca0b141cb84f5011a027407481530f7605ec3018abb09ae134c056874506a6080c071813f04d102b60d581af011a02b409a82c11251054e08f845f112e2284056843709ae134c07181c4828b277c6a185af0d9e07045aa89dd1a0e2da417485250a9601ec1f98d5915ba2c2c4f18bdd0b1a1754245826b0f06099470f844b051e19742c186670f5235946bc87c10f6237d43cb40e98b9e030c32740e387820dcc05b8516815b06bc0d580e2810f278c2a589dc8107173c3af872e801f01144de89b913ce31a4043800f17ba11e421189e51bea387c6c0829b010627740fe805706b607746798dc1022a02b41f283eb069e277c6a1898b0f321fb444b85890b8a341c5488d5902a502b609980b101d2277a041c29b008a26f44dc89e718d2021c314800f17ba11e4211858d13ca37d470f8bf1001623b46c086db13ba07f42a5805706b6077423d8cf31b82374c14f823f022a07ac380847501060fac1a78d430b5e2d54683850f16162cc2041c9e5137a26e404184ba810f278c2a589dc80d3225c136400f808a27944dc89e7137a29ac3a180ad087201a407b8abb001e01144f289b913ce26f4324874305421ca44ee807b13be084c23d81eb03d207940d981ad03620cec219842f07da1bd404383450aae12bc25a845714ba24a41b4814501c5003e2b2885f0756277400783ed0caa1bd402a842f03661762007c9e5085610cc09983030376003a056c04513ca26e44f389bd13c60f7c1d882ef0366279c28885d906322772022c9dd054601144eb87430c920aec0e58439053627944ee807b13be015c058835b0dea02b4336843f138628bc37183cb140a02740a340ad93ae27944ee807b13be02c41ad86f500ae01143a186490576072c21c8abb0536250405686870cee05fc01d81a30caa13a41c582c509ea079c21f89c3145e0b1c2ca42a393ce09ac4f1854a83cf015c0bf867709be05cc2b58b8700be0e5a0e5c9d713ca277403d89df0599068e02b8309039501164dc89bd13ba275c4f2807b13be068c21c8045116a279c3a186490576250402b835b01621bd40f3866d0856217c2ec821513860f944e682f70579079e4eb89e513ba01ec4ef89b913ce02c41ad86f500ae250432487430d0e00ec17289d7137226f44f2807b13be279c1da84e9094a12620d1c9e713ca278c1ef8317076a068a022c9d713ca277403d8d4513be26e470f89e7137a37d45ed8479128219243a18d8116d2015c07e81e706b60a6c05886f51ab20b3431484fd0856176403b8c691ba60fac32a8dc105ee05bc679804500be042430d8d0705450b364f184250599079e4ee805713ca26f453589d70e86192415d894105c21a7421c81e707220eac1ad829b0bb2091437a813305ee281410a83e507960af615e83a285ef275c29b88b685cb19540e542e193ae27944ee807b13be26e44f389bd13c60f7c1da82cd86b602c416642d393ae14dc43b42cd93c60f9c29d838a85830dec134419383260422146c4b50825084e21d828c810727844f3842b04260b340744069810601a2107c8f10d3e083a0c6c9d50b6e06540c642bf8b4e16a2145cb7f0c4a2df20f1c17703c509ee62a826718a509e601180210c35064e0c88193152106660cb81991521091e00c801b0c3501a603489e70d5e0b244f1854b13b901a61048068842b10ac56083e509c5083e54c80f4838b277c52e84a1103202341bd8368836b07140da87ce83871f0470f88be834714ec40d4107910235e203cc56d13ad01a64f28069020e1e6444b8078820f27544ee806900f6275c1c088970f32262c10a89e30fda1624413829b020e068c14c80b10caa05aa0d1c5a51126191c369866a81d31e644c5841505a6225c3cc87ed02f610544e04079838a06d43e78313158101a64ee820f13ae1d0c4a0864903860aec13d89df042a278c4ea8059051609ec45a821513c609ac70f8b55041e2f6c4eb8743128219245f8850f03860aec2518d8113be374c02c85d900f20f9403484e31bea31a415e83a30b2e09e41f689dd1a0e35145aa852513aa11bc22b8247187e172c2188b1d051e160c0d18c47161605dc15380e884f3155c40282170a1627344d989b7109a214c15f4079916a173c13589dd1b02277c5aa852504f20b346348df508560ed418582e1157601e2145c0b105360d6c37a82c107ca0fac32a806909c605bc55d805f0d4217642fd803b07960c1c15e88030ba20e8c2c9828a85830d6c0588132857f217c2fe832e857b275c3a18643090a18ec3368685138615fa123c24d048e109a03cc5870b1a1e0c67984c11ab2387c6a289df0c52370415e880509d20edc3728391048e0d7c2ce85cb05ee2c741d1828f11e2160c03c42bd93be129424c420f93aa27744ef820f07d60fb41a7420f93ba277c4ea842b08660c0c1074079856601e20b5c43302d604ca0f3c9c303cd0a7e123824d084d0a2e2bc848684f727544ef833f03422772136c7ed0acd08564ee854a841f05ac1a741a1860a0cda078c7ed15e9) (ReplayFast.packedGroup 6 0x2da42da8b530a4a30a41408cf318d2130401b8df513ca278c3148dd31b0206740498a4f13b201ec5ee84a301da0d441498b1d164a132455e8b79169235640e140938066350c01b8df500ba0012019cc69006e37d44f28d81000a2d4c2928c29033a12946ac8dc1012635144ee8033006e00146fa84a51b82024c6a289dd13b20a6c02b8427053e08e42ab8355161900ce61f8201163a045c6798d07157a2d4c2928c290502130426489dd13c2278c3148dd319f6057468780330b5227640268194822f09ec5ee807b13b1024e5b485b518d230a45a9852500ba293c0498c690b6a01745278b530a4a30a44ec8bf111da0a6c0f68c3115c2143c5ee8095161a277411c8057084d024e61f8c47186227645f880e080bb35645a9852518520a046798c69098227844f186291ba636040ce89d905362fc40f68351163a13243088583038635b46b782b107b2206423d89dc809b01ec5ee4033808a00cc0e1404599e6184415181c2806f278c00289e113aa00dc25289b90b86047c18589dd0e8e10bc4ec8057053617ec28481ab08e100de44f89b90b86178c4ef87f112f6254c23f4005808a27844eb89d50a722794294889f039e1d242e189df0ae6158c02e89bd09ba277408f87bb061612944eb89410a72227c2e182eb0e9200144de82cb13b100162a884b7100a00dc5498889079604bc0e583a305f600143ca82fd05e61dcc1cb804d126101764f289e313c2011426e81cf13be12944eb894113aa14e44de889f0b860bac3a485630ae6134c294805d100a00dc3d1888906161eec1e5812f104e072c1d182fb0f2a0bcc3b9863509ee276202ec9e113ae25044ea8539113e170c17587490ae6047c18587bb13ba04744ea89dd13c2275c4a08539113e170c3a485630ae6073c4ef80930abe1e540fd836502820d2c1dd829500ba03cc12e82d313b20e8c14d8116823b04740c5821904421cbc44489d905420f2c02b8147087e250a0e5c9d70c8a0ee410c83db028d04be4ee89d70e92250416989d90b56015c196872e823b275c3a4889f128214e40a68434822f015c2428508808b27940e789dd13aa27944ef85c3008a045c19f889507d60fb416a89d70e9215cc25784b513ca276418283c500ae1bcc1e8829b074a1424213842f02ea0924097811c83331e5417a87ce822f279402281cf13be045c1ef8488822f27744eb89e5039601146fa8d451ab227544f0889f13ae1d242e185631b822f6c5a98bf10a1e278c3148dd31b0233cc2928c290502067425183510f1630c46838c6919e630a458e84c9157a160c08b81c31692184413c8198839f275c29589dc839701ec4ec41998332078a08bccf3185235b4158820f0bba072a022c9d7008a277c4ee89e500f62762022c9d505ca27844f282e1022e278c44f8063119227544eb8749128214e42a085630ee2183c41382e90c76191415a82af0cd61a543c783b910f6073c360804485d3265429c860d05d225642f342e98c1a0bec2d942e593ba2794170811713c6018c4ea89d70e9214e41e2889f0ee2276414d8057128616e2170c9d5137215c44ee89d50b86275c3a4857313721d1c08f830b13b20a6c02b89430bf5095e3088d5904ad0b363088256825b1f04589812c85831b04404870683eb0efc0fa427787ee109a0cacd0719e609ec67d8d0f16d230a45a98277032a0a4c2aa419598522d4c2518c31188e33cc4ee89d505822c4c2aa819903290b2e26e811f0f720c2c3a4889f0b86277423b85e910061cd41ae888905420f2c0a38517006e0fe424d4193848e064a163c995155a11b436088b510020ab2160cd070b2223cc13b427b98522da407e8c31188e293c13d428b820a0c72140c19d0361095606b8254830f061c0c285c10d9507ee2af8093102e0d9a0fac3a1073d065659281950c3d05764a4831a8263278c6e981fa825b28cc09840a79bda029a084c12d05160422053c0a702b907a65b4812701d902d66018c05016a03d40fa828082632b346f686b90f56219c0578dc703d2376409841ed83da128a15ec4d90cf10a8e6b682b1039507ee566862903f50a061b8837713e107ee3db81fa8017002c4f0426981820fc20f9c2db0dea051a0f6c93709b1000e0f9800303d9095e46285830f821eac56687b1014e07ea109c1e51ac202bc0f38212811b03f449b808c847f02bc109c7b70f822bca0e5c61119f6079468780af0f6e0684246817d0d7237b456687c1118a072c6b78d6110ae10820e1c7a9118a02bc0e141fb834237b424686b902f907b66b68d6f022a0df41ba81ec83d3131c3e440a7814e1f220f3cd671af507966b287ac839735946bd41c58f021e120d8c5870f0506be70e86bc835b387437041a39c3a1b1a0d0ce1f0d7905fe70f86e082fb387c36341619372279a0a9c17d13c9051631189de81af0ca406b409b90021472006c00d013504fe05684e4826b0f844f140f7841a0582076c0ad0af5038e21d80ec81ab174c07b40ad8946150a005c00b13c902361f98b14801f160c3d5400b8016003c26e89e70d5e13844be82cb050227742a589e2810f20044dc81cc808b26d43b28734801f003c043804500160c144ee40878016021c12b829b018202341f583ed0812195404f8751015a27741e2805701aa2cd2056c30513b90236215800b060a2772043c00f13ae01ec4ee404593ce)))) (q (q (ReplayFast.packedGroup 6 0xa64ee8037000a27840148005005e00dc4f0825f0066278a014c02913c900de0178005006e07244eb4037805e00144ea88a5006e00bc4f08799000a262c4ea8745114a162c01989e313ca13742d785c3038e018400289d5005e162c452874513ca13744f085c3038e055c04b87f30fde13c41788abb064a276439a8b3b0eca0112030c93b09f217141f28894806f170c37889d9023e290c101830b07960a6c02b8943028d00ce4f284dd07f500be4f089e5005e0184002802993aa170c4ea897d0d5e01bc1c683f5005100be002806113b2275408f87bb0f7237044f08df516a614945f881ed0b1a06c46c08d4519e631a43a285c3157613044118735018e00dc4eb8bdd03fa23b40ee850f161604542ea8b1d0992160c2a589e31ba618a4019800500c227644ea811f0f761ee44f0854b13c618a46e98d4516a614945f881ed0b1a06c46798c690982170c3a28abb0e6a031c01b8bdd0a1e275c4768b0b0baa2c7426485831a0e2af441181dd1b8237d46c085bd099e1bb4373883116d2116c23d81eb0e0211d430f8b49004e33ec6878d59005d00ce1598611006602bc3db81a1056e05f435c8ded159a1f046ac88c480bb01744ea406f8d4620042de8999030e077c4f04065893a12bc249406193ca0c1426e800513aa27640308057113e1d142e186af0e6a152c0f880ff13c613b416784f30eea2b041c289e10222033a030c9e513b20c1426e806f13ca13744ea85b713be278419f846b13c60c14002818d158210ac1f280650482209c2f7835900c101be14d835b08560fac37985e0806f275444f87450a72035401b817880c3276414d8057059e09da02ec535114e20cc208403793aa15f42a4402f831e11d4462812c800b27744ec8cf3005e27946348b530a4a30a40ce806104022c7400284dd1a0e2af44ea89bd1486047c18585c304061b3c4f082810982132461f8d8109ae134c0038df500f6274c14d8bdd1b82356406b827b032a265c67d815d057e278c6e987a9118a18a411f400593b233cc01789e518d22d4c2928c29033a01841008b1d13aa13744de800713be341c55e8d45000a135c26985c3023e00dc5a4830b1ab20a0426084c90b0612942da8c3f1b02291c6fa89e10c06370402e8bdd094630c46238a4f19f6343c5898d4d00de154425b8171100a1b8c12a89d280df278c6e98629042501864ec8061005e279402b84dd137a27844ea829b046e109c0b989e30766170c44f811f04fa080c273899f0bd21eec0558831116622bc51685690ee901864ec802f13ca13744ea89bd023e0c2c68389df094a35145a9852518520a046798c690982170c6c084d709a6291c0038df5033a00144f08dc10e7a01844ea802f13ca26f426e811f061600144ef84a50b86015c2a881710c260a6c40280db04e61b8a030c9e31ba618a4030821700ae0a7c04d406196d201745ee84a306a2356458e84c9157a16d401b85831692084c0198d4d015e2c4c3db8d0f034233ec15b8a4f02fa03b435c81090a59017604a81bb037e0892029ca2503cd00de2528d1b1a3a09e412387c301ae1efc43f40339ab20792017c02f00660fec4ee402f93ba00dc3678d5919e62d4c2928c29050206744f289d900f62f7425183510f1630c403085c7099230fc62385b5000a31a45278cfb0a320c6c3d48dc111da014c4f08df500de0184019800502a6014c017805c80df350c30888c5097e04c45b98d611a9a2b6c3198bf10a1d018601b89e513b200cc02e89e3060a0b3c45a8ad080a700dc4f0897b13c600cc4f283050f32275456081d5087211fa01bc03713b900be4f28305062a0b5418283eb07da038c19f84a513aa032437980a50caa07d4029802f033e14f428a8b0c806f00144f281fd00c20fac01983ed13b20174182842f13be12944ea85b7113e040c310803680c300cc0a989dc80bb00cc00289d913ba011614d89e502a6015c2cc83eb00de1bcc04c80610206098a01bc9d5161a0224186853d036e08aa019c5cd13c2024c5a9852518520a046798c690982067402e8201163a132461f85b5006e37d44f289e30c52374c6c089dd1a0e2af44ec807b1b822f742518c31188e293c0ae80450126341c6798c690b6a017461f8c2916a627744f289d900f62f742518c31188e293c67d8d0f0a4a0a04260819d04022c742648abd02ba001401989d5113e09b4185842f087600dc6e086cf0fda37d44f089e30c52374c6c084a51ab21aa40e182bf1626346c592828d01ae02a2022cd431ab20112049c9dd1a0e37d401b8c690b6a017461f8b530a4a30a40ce8201163a35146ac8dc113b20a0467984c10992160c4f089e30c52374c6c08045149e311c6188bf103d90176019875f18d2278c4ea85c3113e278421c88b50b42267c02e89d9022e0014476899f0b4222d44f084390ebe275444f8c2916a614942528bf103da30c42ee850f17ba14e44a08749012a15840cc84d1161a17e4328826701aa024a08bc9df0f3209b43f6827d06161eec2f482d11062295432989091582116c15c860d074606d43054093926a1bf202ec9e3133e00cc2d088b50ebe27542e1889f13c201743cc826d0fda09f418587bb0bd2179441889090ca6116c56082b90c1a182c0da88ea80bb001401b8dc11bea351402e40339b82278401989df0f32275444f87ed05a2341c4ee86cf1a86) (q (ReplayFast.packedGroup 6 0x12c45718143064610b429981b708760e741c480408057000c017802d13c605444ee82a9033602dc001802f005a278c0a889dd0552066c4dc880102e20c144f084d5010a0f9451d802b069a0304079800b000600bc01689e302a22774154819b13c2135416e89b9100205c41828283155608b403e80c513c6277416e89b910020c141f283df1476074c4e4853f07561d5c12980e708061afc09e805b064609d41c1836a818b14440bc81430a6604ec1c983228183278c1c9838f07062b04094852315c617c2015c9e313ba0b7401183230056042c20181d30cd225ec1428a0e816f07f40058003072e0f5c26a89e0801b031403f8399068e14cc0e88ae30019010602080ee810f04d41c5408593c6277416e8171060a10040a1808702761afc360832304ea0e3c1c18a6880fb278c4ee82dd060a08cc1188401080628ec191838f00f900be4ee82690182040c02b829b00be098a016c9dd005a05fc4f0402d93c2000c4ee82a9010a26e44008995060a002c14188c909aa196c1148225105a03cc05b80c5005a13741a382e7158208d4118852302ce277c1d3815e805b03141d588b5005e11b416189df055a0a1401640b78006002c4ee82a9010a13544168283119226e44008995116a0c141c580b7060a137432a842a816f00bc236815d13be0ab41d3833d02be0d940278443016e15620bfc66902d6000c154830509ba2dac215416b93ce26e4065c16b13cd0216005828313ce13740428a090caa032a042c9e7010a0d2406282e7045208ec2494075814601d40ed403396d2049c019412994ea04a425e4145825205120bcc9e70dfe076427d82dd13c505ce40089e682d720040ec41698fe200120aec9e7101a1b04383415781fa22e45998555137228fc5aa41418b6a30fc61483ad033a08040a04153849a1012005c00b0005051e1a885fe80570c8c0158a28828303f41c340e5943218f4072413f93c60f8c471413393c21c6c26a876c8263279400385b0825f024414484ab045103c60fb80f08197032c1a340bb86fe02ea096c9d90caa15da04acb4915fe025208bc9e11b8223bc08b41198016276204ac09500a60462044c94b0111047646287c1159a00fc0be811101521edc057894b0129046605787c1022f1edc56680a5007e05f4088c48d137a0ada070ccf301c1012620c89e3080e050c0b4804881c72d340714109861616c207fcbdb08f2275c46280d31ada35bc15888f310ae083c15e40f183de0e5a056c0ad1b8223a2076cacd007d038e32c862680df356403740d3918a014c36780d280df01bc0298d6103fd038625981bc81b7054419840d791e62c4c57d40d39a8a2bfa067c8e9015902566ac8094819314940f689d8818f27641d680e0815b37bc0c040ab9bda06b2054cded02fd00fe6f68180807b00fc01e40a59bea068204ccdf5035d025e5bc81e4812b166c0f240938b060792046cb790f5102262cd87a880df2c4c6a74065843a2752030c1f313b9017616089e6801b0084006404580662fc42a9855b13b22b8449b80ec806f279c40388d1058500ce04689d880072784001820b0066278c1648208806727742a5401593ce0054383400393ca27844ea889f0006170c01b803313ce20044ab82c8806f2774019800313ce00dc13589e0806f278418289d9006627542e1800313ce26e401b87470536200401781d913be051c3348612806f27844ec803313aa170c00189e71372275c3a485730e8e015c4ec829b13ce23244dc82c7128616e2019c9dd13c6152a017c9e7132a23244bd87f1058500a64ec829b01920d6c09b402792821e3c34d4015951e1b7a002c9df12f61b72001c9dd13aa001401489e10b5e26f400183b5002a0d6c2744015800a27844ea8029000616bc4de89b9094a1242001c9dd000a000c4f0864707ca27941ef89e312461c6c4f1892313b2015c14d85d9084e12140b986d514c1000e4ee800513aa27843a2802913b226f401b89e314d6227c0018b530a4a27645f881ed0b1a06c40028029137a00546c0803713c2278c3148dd313aa37046fa8a6b1372227c3a28cf30322065c0c685630df203c430f8b6913ae2f746a2855311da02b409f85d504ca31a43c584c91ab2009c1664003808a0f944ec8029002a27945a9852517e207b42c681b1000a27544f08745137a360401b89e30872227c53589b7136600cc3148dd30b5e37046fa89b919e62a4402e830b085e2b0410a8d0708d2187c01787990f8a1f1c5b48d450afa0c1c14d828d0aa623b4195843b08f62c2c00181b30baa2f74634878b163a009c3ce825680bb2a44014801513ca0fb44ec8b530a4a2fc40f6858d03622754002803713c21d144de889f14d6278c4dc8cf300ba1be407883a31a8a1e5410a88910dea275c5ee88ed0a1e2c2c2ea878b00c20eac4f1879f0f2a0f944ea899f08b61bbc329830f15720bfc41b4061845e13242c189e113c618a46e98d8119e637046fa8d07157a2d246ac81c2808b1054215830b00ba0e8c3ca84e303aa224441889d7075605aa01bc9e113aa00142d78029137a26e44f28316802b00a44dc801513b900be0c680d2802b27844ea80050b5e0cfc01489bd13ca0c142e1846b13c601943a289d906b60a6c146821508f62b04017801507d604ca017c9d5113e2cd443e8119118200ba019c0cf13a900be14b88a70745) (ReplayFast.packedGroup 6 0xb1204cc00313ba2794033804d13be02442528099068a0d0c06c409993b2277402b8003009a277c252809906161134507810502550266001802f008e01b402689df00ce02442528a65116a0a0c4f2861902c901564ee89e305ba27941ef802f13b2015c185855d02760442023c003009a277c4f280b1008e374c2a8834300fa2772023cd07009a01b40338d59185205a45f88b69018e0d4458e840f0046007408a89e100422c6c13c8d451b8236043ce8125015e1edc04c803f159a1f044628b4919e62af2017c04d13be01b403380030122034c4ec89e513ba35641048169040212946e081791b0200bc4de84d3148e135c6348b1d08960a3c023806d00ce05a41008b1d0006034c4f189d913ca2774683804d1a8a2fc44f08c290cce060421c84230192031c4a08b5516d2170c3a48539023e085c02b815707a61eec40189c300d20532023c187015e02a43e088c51ada35bc15884830cca0de414880f105360342017c00301a6341c02689df00da27940338d59041205a410084a51a8a37040bc8d8118d22c74225828f008e042c25784b5029601540bc806702d208046348b1d08960a3c00189e101a6278c3148dd31a0e277402689df1ab208242da8c3f1a8a37044ec8c291ada35bc158837901ea33cc55e80950302293c211802f053611ec0d4818a80ab049405780a90f8223145a48cf31579011e634800313b227944ee805506121764217848108f202fc4ee806d13ca0c244ec805502f2019c0b48201163a112c147800313c2034c4f186291ba6341c0268d590b6a30fc6a28dc117e230a46c08915008e33cc4eb8abd012a060426c824311e2045423a8125169202bc07f40d3809a277c4f289dd0aa20d0c1a2807c809b01344ee406980ce0a0c4ec82090bb2296440c404d93b20a6c03689d913ca01ec00189d700ae1424034810f009901a600189e513b201ec4eb829900ce0a0c034830b02f610bc32a81a716821184153406980da01a400189d913ca01ec4eb804c819f053c4f140ad9ab2034a04dc4cd0159022603689e501360ccc10b404d80da019c6148b69075a06744f2804d06a231a458e840f050636044ec854b00f633cc0718d590d9e0a3c2978d0711e60224067818d0f821334054419187be02a20a7c14f13c1034e06981931189053e34e830e829702445248a4d04f2091c0a740ad96421f2c05680988127049404981150c221e1c527404d93b2013407e411d847a30fa04ac06d1b0223cc318809503260472036c06d13c9038e5f880c713ae2f744ec8bf111da038a036c06d13be052c4ee406d93b2002403689d681b30c4406c410786a2041a075c03b0a7203aa087c9bd03810436087810c831f088c51a822c831b1b3c59e400f8c22003a0c5c4a50819059610487ed0136123c4ef40ff815203fc3e040a99ba6278c4f08dc10c5202a2067c2090b5a048c6a18279048e2cb204bc8f315fe358443387b116421f2c6e080cf0131023604680970d9e05920c3cd451ab2024a0c0cc3f0c5d018e03187fc82ff31a4527417d8c720d8c09cc1390515055e1ad89df01621bd4252839b04de20141e586e2829f1884097829081db277418184b88157002c14d8a7102e206940f040a98f6e03b404c40a5841a04c2012c9d5017e0092003c007015202aa04cc007014a026209bc15713cd00461d38010825304dc09489e682970f3c0014085810a11b20a1c00b029e052c43086690285054e1a8840f064d04460a98754800f001c088417997e22764005827082d32fc44ec800b18520d5a003c1a3000e05f2006c00d13cd045e0038116823b001c08e4095800e0252052c007014902a600380a882cf13ec4f34005800a279a050c0a113cd057e31b89e6820304044f3415d800e124a066c0070199051626a89e68287074c4f3413d800e0f3209bcad913cd04d62a689e6826725844f34131800e282208cc74713cd042e003881c81cf1bdc4f340db800e155a062c5f313cd030636089e6816f23244f3408b91a6279a043c0070921021646c89e680ff1afc4f34007800e2792031c9bf16f501260a28368804b13d41cb802501d50046450863d13da2222003c01113ba001c00489d700f62762008c00713ba000c1e789de800f2774001896113b2015c14d8007137200444f180630e8e281404e85fa800f001c4ef89d9083e0b6c05886f4800f26e400889e300c6001c3f882ed04fe10aa008c04913be1544008834513ba01f64ec835b053604da024c9dd0092275c03d89d88093000c033815113721fc410489dd096e0f7c141813105ae0c2417686f50796217406d80c30b9e018c2e885d3013e28744f0862b12f605a43fc8465109604cc07c804880cf046400140418412279c400820b13720b244f181cd02e20a6c10382050082277202dc29b13c605c4020c9e3026a04da017cbdb08f222e45f884d8805b173c06189d905361782015c54d13cd002600489d8801b082c35b8a9280132784004820913ce26e4400820b00060b2400a89e306b205c44ee82a9026a198a004c00300160a0c4ee8305055200bc01689e302a2066c40089b90056006400f80210116253c03386690012000c005801900420a0c00f80670cd2278c0a882a9033605c4182839507260e3c299807f15c6021a004c00d13ba278c004817102a2000c154830505060e2c51d813505be))) (q (q (ReplayFast.packedGroup 6 0x21600780ca8107003c0944081801e059a01bc00f006d00560078014800b003c002407f801e028202ec00f00b901de00780a680eb003c0af4073801e0402038c00f028901b600782c880d7003c0424069801e02e2033c00f0291018e007816280bf003c1554055801e04ca028c00f0231013600780e68097003c23189e68093003c0594047801e0312015c00f005501160078172807b003c28d403b801e0302017c00f016d0096007808a803f003c4bf4017801e0582009c07f001f01344ef800f13b20d0c0018047005e005c0368067041201344ef800f13b220140018047005e129410b89bd019a278c0eb89dd00ae176400f830b01ba10bc5c7806902ea010c310812f0c2e0cd403a8012803f01b44f2804d13be003c1a289d9068620140178003003e168410b80cd13c6277402b8245008e075c17185a3116a0244304891305360d6c2e4842700ee13a407d82390176009200bc29b13ba015c1ad824502de017c0394013888a0562007c003009a277c04889e1007625040078185031214c402689df00ce024401784a513ca08240ae823d07ba2d1458682870771003e001801f009a277c0338091001e011c01784a513ca2fc44f08c290026227c5aa80c9117208242a8815d13c60d6408e869d161a270c5ed850f03d2196425381768027000c007802f00da019c02689df094a27946148013137a117c2f4808316d2049c0228b550e920824040824d02b9004e00b804d13be019c00180910026003c01784a513ca27646148127007a00bc3af804d13be1294024804d13be01b401789e50cda270c2b3830b021210ac4f181d705c60434096824d01b501261048565027a1ad4067403d96d201145aa82090536036c11e824f02622d1402880bf01be046a01dc00f00ce01344ef84a513ca30a44eb8423117208240ae811d1619007e00780671852170c2e78b5516d2049c0224017805e01344ef84a5075608440a7813d13c5004e0178067009a277c2528287041212b406d400f810e01344ef806d00ce01ac047801913c20124017800f0d3a011c2528003087228bc01d88031386179442f83a9002601b402489e1005e003c34e89c300ce01344ef84a5011e200c2f283a90872217c5178003003e006400b803d13ca0fac02689df094a0d8201ec11f08be197c45087fd09fe01c40c781b90079004e0098ab7137a117c32f8062807701b44f2800313c20124017800f0d3a10e45178087009a277c035804b094a1b8c4de803b00260fac1b0403d82b2056c01e403b80da2784024802f001e1a7421c8a2f00961b8c4de89410006021c02689df00d6023c1e3899f094a27944ec83a900a202fc0a7893513ba167c24383b506121a8441a850b07ca2e3c01d837f140607ec31d8b5a8027004c02a408780d62784024802f001e1a7402689df0686000c21c8087100a012c017800f000601344ef806b0b3e142c1bf80f8810f0e441d480d500aa016416d4013809a277c25289e500260292035c9d913ba015c023806b072e01dc14d406b93b2277402b85d913ee341c2da8c69149e019c614816917e2011c07a89d910322f6c23c84d906a2087c5b6804d1a8a199c0a98043009a01b46e08d81030e02bc6838d59001e33cc47980ad0f8227644f289dd1a0e2784314804d13be12946a28dc1012a02a41ff816d07fa282c5cf86f5068a0572025cd5913b2277402b806b1b8201340bc8067185205a45f888b516d2031c1a885b5043e112c1478d071a8a31a45278b6d13c2003c3148dd319e60252007cd5900da360402582b1009a351467985b5010e31a45278067185205a45f88b69018e0d4410f8611118a1f046e081790982132400780af078e375408b8a911a0e025a043c20913c627941ef804d13be022425b408180da227c01789bd08be27742f4835c80d72794026808113bd012e02389e513b2278c02689df0096276402689e313be279407b806a80970e5c025808185b601ae212833080ab01344ef84e90101012667985cd1b8201b46c0804d02f2019c614816908460d442da821f08960a3c6a280490c22061c05780551a0e16d40338c2902d2108c1a8821f157a01ac0bf88f280d701346a285ad015901563e080a8809316d40bf404798d2008400e8279004601346a289df1b8205e40b48bf100da019c6148d81022a011c6838cf3098211f40248805042e356409280af00aa227c5aa80c906a22c7455e8b49118a1f0405480cc80ab37040368d810046007408a802102f200bc02385a119e6130423e804d1a8a01246ac8125015e201410b89bd116a019c683809917b611e44eb827902d22fc4614861900d6042402a814f0152142c16c87c1054a23141078b4909b2051a024c0470b9e22d402689df0006024401785a113b2277402b809913ae12940248a6501a202c44f180d300da011c2e78003005e27644ee8057009a277c0338091094a29944f088b50132275c06880b113c610e434e80d900920ebc011802102f233cc260847d128227946838bdb08f2007408a82791a8a37040b48bf1185236044e1887507520a74298810b0abe15d4507824b1ab2041409c8321024a060c5cf80af016a021c0c884d9020e1f0206cc8b50dc6200c20b40d392260c2c2268a0f06f2142a068c02f0ebe01b42e789bd083617a444340b193ca0f7c02689df094a0ed409e8ab7173e) (ReplayFast.packedGroup 5 0x3c1eb81510bda277416e836d003a0f241e08a5c801b275c4f2807b1a8a2784007801b163633cc01e8c3f185216d40e28b69075a0674100878b17b605042648d5902e237540208dc10536011400b8d07157a00340018d07024e002c614802304f20b740818115011a2d240088d81015e231401d80130f8202245668018802300540258080801b188403a85ed04b609640318015006e027c0458025005628bc37a83a900a212e4006400593be225c00f8005109603e44ee805700f607844eb88190012054416e801d0796014444685d30ba21ee4008402184520f7414382ba803b000c4ee805705362814076809f0b9100460248066800f277400189e1001e279401e800b00e201044f1801d00422c6c01181151ab237546e08c3f185216d40e28cf316d20eb40ce82010f16001c0018057007a278c0b889e513c20104038829b008a005c07980110006278c4f2803d001e27840388041003a0b7404f8027047604fc02d4027800600f40b889e513c2010400580710536011400b8b0d04b208a40e682870076004c15d8391000201f2008c503140a094427783cb00a2073410d80c30b86174439580130e3a179400880e500ca02ac4588686800f29c430b885913ae2f6c03d814101fa31a46a284c9117206040498611118a12fc3db8007013e08ec02d4007800627840078021163637546e0829b0a0636043e08acd007e001a00ec1710536002c31085ed044e028c1b689dc8037000c02b829b002e0274074806e8033035c03b400f8006279400d802d13ba0c1401c839308560f9400489d700f6277c1d3800b13c201c4039839501d60ef41e1894104d2013c00e8019002e011402080330cde176407881f9006200d412e80ef004e0a24021800f0269010e4108a9c806722d40228033006a176201cc9e500362774182804f063e010c2ec4033809a01a200dc00313ba015400d801913ca013c019829b003a02f40304033800627744f08071002e014406185c30122005c4ee80510b86030c03989e500f6277c01c800319e6341c01e805518d2002c614801713ba01442e18b5500660604479824713ca01ec4f08d590036006461f85b5038a2da41d6819d04021e2c23e8b1d157a02340918d810ba2013c0618045053601c41308bdb098a18cc35d80950bca014c0358dd4812b23ec01a85088123275c14189a48073000c141803880e70484001406980e60ab201ec06913c100360018171053600f410585ed04b6003404f808b071501e6001800b02aa01e403a406f80a22812029cd4501c22c1402983d500de026a047c00f0a09022e00781428113003c09b400d801e0032043c00f02d5)) (q (ReplayFast.packedGroup 3 0x2c00489d700f6277c02080710b9e011400780170cd200040018669000a01544f2800913ae01ec4ef83a7060a01040058071001e035402c80070c42020c1c7826e800300044f2800502060152000c62104520a1c023800d007600ac18780010052278a008c08713c605c4081829b02260b8c03f400d80f20052003c021000500160018045001e002c00b89e513c201c4020800500be023c035802f00da021421c89df00ba00ac3348a2f0bca16044ee805700a205f431081550041001600189e10536011400b89e513c605c400289dd0006278c0038669001612a4255800d000600f40b889e513c2010400580710536) (ReplayFast.packedGroup 0 0x27644f089dd13ca001402a803d008222d4022800f0022000c4f2800500aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088060000800400000000000000040100040100004a0040080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088060000800400000000000000040100040100004a0040080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088060000800400000000000000040100040100004a0040080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 42, 53, 55, 58, 76, 86, 100, 110, 174, 187, 205, 206, 215, 219, 234] 0x400088060000800400000000000000040100040100004a0040080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 55 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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

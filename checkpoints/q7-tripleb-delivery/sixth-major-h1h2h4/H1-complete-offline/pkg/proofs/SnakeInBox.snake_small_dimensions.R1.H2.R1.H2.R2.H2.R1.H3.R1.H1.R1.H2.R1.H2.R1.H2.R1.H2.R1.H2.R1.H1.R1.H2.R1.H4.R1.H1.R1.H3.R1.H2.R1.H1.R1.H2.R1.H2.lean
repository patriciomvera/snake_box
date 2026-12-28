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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xade3ce89e0826b275c34481350d0d0ad619089dc856716d42ba42b193c21e740e242af8c8a05ba155c32113b90aa6252820909290a9e2528494830738e40c18e3a854b1b0435f816a85271ccc53c8738838f071c147c7a513c509b64ea874904d90a364a089e0850b1e644bd88ea828f051c4ef427f863e277213cc6b713cd09d61e2831e84e3192c4f0426f8926279a136c9d5113e170c2f54143906a050c41d426b82e21002134c16504b5093641e8a811075092e4ca87f11069092646b88d902d5091e4ca89e6848b17bc4ea424387be12dc2474241915e22cc4f94239908a08e211fc3470692058a0a3c147103e08e6424816e846f17cc4ea4235896e027c128423393ce123c01782508463047c090816c845f096c5158256828f277c40d8147103d08861a0833d02c5087e1a2834302c508661e283cb042f1fb444442139cb639aa0d8c1b11969083e0d88cb2840b06c46584203836232ba0c3c187179508060c38bc883ff061c5e341fd830e2f120fbc1871785062e0c58bbc83e7062c5dd41ef83162ee20f6c18b176d07a60c58bb4831b06345cf41e7831a2e720f2c18d1735078e0c68b9883c306345cb41df80162e3a0eec1b31671076e0d98b3683b306cc59a41d583662cca0e8c0ef162d06b60d68b06839706b458241af835e2be20dac1af15ed063e57481b5031e2b6a0e4c1b515ad071e4e882e4838b273416641c3939a0b2a0acc9cd02b100f64e6803c8383185c30c89f2837f27843ca892111dd06f666487a5199506c66548001195506ae02b89dc8353021c03e41a5961e2c4404bc58d012e277a0c6cb9302f22e520c5cbb1176605ce4ec817283132e845138ba2830f2efc0be8bc081ef2dfc5be8b5314422d52079c0f316d1002e0058b7916d203f400581a703662de407b8b2916722d2c00581b301de2de407b8b7b16c22d8c5a98b55168e2cdc0de8b2681fb2cf450f8b3e81ef2da458f8a171641002e0df80f703662cec0d38b2d03622c740d68b0d01fa06240c5818d034a061c0058e691cce2a72005c00b1555061e0c38ab8834b06a4561418d834a2b420c5c18d15c106260c48af081fb06ac57f40f78366069c07781ad035e2d3c5a88b3d167e2ce45948b2b163e2c645838af901fa063c0c58ad915b62b5456480f7158d03f657480fd15c506fe0d981a701de2d945b38b5316aa06dc5a58b39165606f658b8b0f14222c420dbcb5516a62cf450e8b3e836b06d45628175158d06d60c58ac883672cbc0bd8b30834f03bc0d88b1a81df06cc0da81a7031e062c5758aed15ca2b6456d8ad5159203bc56341b5835e2bea0d9c1ad161106c60d881af03562bf20d8c1ad161506be579800315e906b65808177160506ae0c481a715dd06260c6818915bd06360d2818d159d06960d481a5158106a60d481ab1cce399454d41ab80162aa20d4c187156d069e0c4818f15b906260c68189159906360d2818d157d06960d281a71cca398c54c41a780162a9a0d2c1871569063e0c4818b159506260c68189157906360c6818f1cc6398454b418f80162a920c6c1871565062e0c48abb0316063472f8e5d152506360058aa08317061c55741898312062c7308e5f1529062e0058aa283132ac40c3c9d11559002e4e68a9e80130024527800a830b0024526800a83070024525800a83030024524800a82ff0024521800a800f002451d800a800b0014501800682fb0014500800682f700144ff8006800700144fe8006800300044fd800282f300044fc800282ef00044fb800282eb00044fa800282df274c4e789ee82db27444e689ec82d7273c4e989ea82c727344e889e882c3269c005415d92a2002a0a9c94f0015053e462800a829b1ed4003414b8f66001a0a4c7b1000d051e3d78006828b1eb400341438f56001a0a0c7a9000d04fe3c28002827b1dfc001413b8ef2002a09cc667000d04d632f8006826718d400141318c62000a097c62b000504b62d78006825316b4003410f8ade000a086c56b0005042e2b480068213159c00341078aca001a082c563000d04062b0800681ff157c00340fb8aba001a07cc51d000503de28c800281df145c00140e1800e145400240db800e144c00240d9800e144400240d7800e143400240d3800e142c00240d18006142400040cf8006141c00040b98006141400040b78006140c00040b58006140400040b3800613fc00040b189f20022057c4ef001102b626780088157114400440a9889e0022053c44b00110296224800881470f54004409b879e002204ac2fb0009023617c800481070bdc002407f85ea001203dc2f3000901e6178800480ef0bbc002407585da0012039c2c1000101c615e800080df0ae4000406b856a0002034c2b30001019e158800080cb0abc000406385520022030c18d0009017e0c4800480bb061c002405b830a0012029c17f0009012605c8004808f02d4002404581660012021c0b1000901060578004807302b4002403581560012019c0a7000900c603d8000805f01dc000402d80e20002015c06b000900a60338004804f0194002402580c60012011c061000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x33520ffc3c719c507f61e18cf083df07bc0fe81bd19a507f61e38ce083df0f0c67741ed83da07bc0de8cd083df0f1c66f41ed878633b20efc1df03da06f466741ed878e33720efc3c319d506c60d881ed03be32620f6c3c9194d078e10781e303be325a0f1c3c91949075610281d503be32520eac3c91945072e10181cb03be324a0e5c3c9194107260e481ff01fa2ea40f741c983362f520dac1b503fa07b40f18ba6836b066c5e941a583aa0e840d281cb036a07241e6444d8a7600ec4ea43e587ca278c46789e087970f2c4ee436f82ee027c1b7444b82ee15ec2ba407d82ee021403e444982ee02f404f807c85d705e4175437b82ee0dba1a7c37b13cd0ce60b2834e866f247448f8339066d0c5e4ea85bb062d0ace0bb82b2888f26544f1899b04d511164f3897d11a225a2121c24313cd08de4ea85ed14b608da16ac2d5023102ee0bd80ba8887125c4f3443f891e279a21dc49913cd100620089e2800f001c3bd44398d1e275a1b2c36513bd10de000878a886b23b44f04433800a1eda074c0e913a910c62f589d4885f17b44ea442d9042277a215c81d13bd0b0e00082c2884f207c4ef436386c6277a1b3c36713bd0da61b489de86db0db44ef442582ee01f2071c0e313a903b607689d481cb03944ea40e781ce2752075c0eb13a9108e20489e2880f101c4f14405880a278a0ebc1d713b101b6001806c884305e431b42ad800e0ab218ec31d13b9107e21a89e4883b23bc4f0441791e22782209c68b13ad104634289d6881b1a344eb440b8d0e275a201c8f313c106160c289c286470c8c4ee431b86362772004c00913950ffe4b389e687fb23a44f043f992e2279a1fbc96d13cd0fd64b489e687af12444f341e582ee15d20ecc40d082627c20d7c9e112820df41a8403b807614fc4eb40fd83ca03f45c38b7f16fa076407e8b8701ee2df45bf8b890c2a2da45b68b59035e2cf42e28b3e83b3049c4ea40fd87ae07645b480fd07ee0f5c1fa81af16b62d040ea83a1034a072c0da83cd03922b4c5038ad487ef0f5c4ea8b5516b20fd40d740fd96a62d6407e81ae87eb2cf40618b3e87e731fc1ba8c7c87e335b417d8d6e86231d2418843ef86060c240b1424b85c20b7c12589e28197032c064816287bb27640ce43db91062a0c4444285850a27821e6c3cd15cd07660ec8b70876f0edc71743d9876e38b21ebc1d916e506960d28b1287430e8459143d593be1e64453881a87a71e6441143d198a61c1c62a43cf9ada212c6b74321831622dc30481128543227c17f88850f7605aa138c30b060a22120efcc8f031632320edcc6118c6314c62a8c47147230fa0e8c9d501ca286407141b78e861cc20d9c171080d069e423884313e5063629887d083170a844ec414d829a279a0c4c0f1063103fe07f81090f9d061e1bc884b13bd055e19089dc81e705d429340f182ae09c44eb40ef8ff21fd40b540cd9a360cd468e400b83120f3c0c3818b035a2ebc0c681db03a2002c07781a703662e3c5be8b91167a06dc0788b3f167a2dfc5be8b0f162203342eb89d481e32c5c59580f3167a2df40788b1e81e72ce45938b37169a2d840798b7483a307445a381df01ee2d720edc1df01ee076c5b08b7700162e421e7c19b17b106265f68beb079e2f6c0c48bdc879f06b45d581f30402079e0cd8bd6835b079c1e781d916ee06b40ed8b62879f2e340ec8b7116d22e2c5bf8a2316f907660d68b5f16ba06dc0d7c18f168506b60c781d11691063e0ec83cf07a206b40d783cd031d0f460d28b14879f0e8459243cd93ba2764572805915c50f2664d800719390f1e66b800519b10f0e672830b19cd0efe6cf88b71b390ef64f08e03128638021dbc9e11c560df471443ab9c96061472641dd9ca6002472a41db83a22d340ee83a1034e2ca20e8c1db075606940e843ab87422c9a0d2cb0f034a27540498b108337066c3388bce8337275c5e7819b13c906f64ee8ccb199206f417189e2874b023c04589df1136275213ecc5304fa31521d0cb1f01422c821cec1f902d90e6e44f85390f721f421ccc9e70fee0dea1cbc17301421bbc1284391821605ba1c6c9e111de29fc478438b82d20d3a1c4c033006a089a1c3c37d13c10e1624a89e687031a244eb437d92fe129c4f3437b92f623244b843758e9a0a1c4eb43738be227521b7c20700f90dae1f683eb02c50d7e3f087eb02dd0d764ef8799112e1fdc4bd83548617279418589dc86af277c40f8a7f10410d5640d89de86a323ac4f0434f84c2096219ec25104ae014c19dc26302d90ce6310862313e50cde491891f123a24840b7861b0c3a27ca194cde5124a379a193c9df02de15ec11c8820863f222c535888c8633089c506822a862f15fc2f543138d3a1a644f943118cda1afc398430f8d6a1acc186c7b902d50bfe40582fe827b04f417fc7b911090bf63a4873085f7215c428816e85f304cc0b542f7863e277217acc09183d0bce629826718a90bc641f8a5f10710bbe25284a7027f208c4ef413d827a04fc3e842ed907e298441e42eb8c7e18da173ce1303023852172c29b02350b6e45a824c85ab285408a42cd92d629e44b842cb9a7e35520bfcda902fe36aa15dce3505750b0651f8496857f170c4dc8734857b0c7c4ee4183830638fa15dc1831c790ae648f891d13e5053624c8a35091d05260a4814d0f9d)) (q (ReplayFast.packedGroup 6 0x277c292842a841f27847058ddf0926156427841ad841e2fc44ec89d717ba07ac0d68bf918191456107851689fb382c278447d89fa11f20bfc4fd02fd0f2610783c8839714040e541ed8a0207b20f7c50103dd1176280845c8393083c0e441a5841e06b20cdc1a5041e066a07ec20f01f90a8e10781a505450ba60d2820f05d107de10781a503ed07a610781a503d1078610781a503c103de10781a501ed113e005844e8787382c1e142059c160812101ce0b04050efe70583be890f1454243447f8a2a11fa0fec4fd03f907fe27e8d8f03fd15de28a8dba8aeb14546de45738b7616fc0b5457193c615be0b882588adb0bcc6304427885629ec213456b93ae10e453683808ad327940cf456798a609ec62a456585c620fa2b1c9e70d6e26641ff45618b3220e22afcb7f0c2a2df22aec0f10c9208b22adc8c90982105a2accded1bde0ca46ea8dd88aaf1e5c0b745559bca379c49689330481154e0d2820f17e207da2a8c7bb0a9f225c44240e793aa039c50680ea8a9b341c695854b9a1e33cc67d45498306151e1e382bb0a89150e492841b13c50f663a4809113a9002e10783d90a8e2fbc29e85430015151e0e4800a8a7b07ac5ed451593ca36d41f28db6841f2e840788ba2834b069428a89d50a7a083a27ecd931b2213f445689d48a8b39240ee4543835a03f22a0cd071a1d14fe49b893502dd14ee1d683af13e1049e5bf812716f914d61d3839e8a5f1e3c1a8452b8b9217340b54507912e141a0a0c14b028220fa294c7eb04fd149e45083a71115149652d813e8567166c1594523928627820a2c7d3028a1f42290c2df0585147e0a5814110711476195816c8a3712dc24d41b5980607e4602418f97e20b9a07bc18f01ee06d228cc03b0a72039228bcbf1039227646088c1303d62fe45ed81ac8a2b083c01d81a48a2733ec687451198061a5c602450f9bca24dc6f3402381d2008c07241eb980607ac60242f184720bc4126879f0b2e05ba286c8490b2e20ea285cdc71bb114266148c30825b04fc09683548a0f1e6c082450585c220d2183c3070602058a281c09d0175012e02581d68a0332dc15b8cb889ff265425e89e289fb36441d88d9289f710840b544f99aa213de6b28d7885c30b8416141018816040420644f59b9613ce6ee8dec830f061c0b644f187860efc0c183c703ce0aec10044ef9862311a276c94113ad13ae29b87d302160e02274c799020b1f4408287d889cf12941eb44e593be1e644c5835489c714e44a087d089c316740f2410993be05bc11c85890859031e0848105085d031606280c702c5137e12a8a2904ad136e4bd89e7070e08241c244d98e5e29cc39a44d586ea1cd2268c9d5066e13042998236899f27844f982b912761072266c66f0cda05aa079c53101e50bae33682ea8997277c3cc84a68993173c4ea889b0b0e18343a48244898f232c466816a898b1e3c21b44c38326275c3a186710e7100a6012802901d51306490892302dd118e0c989d70ce20bf21bec46306f9025e04b89d4897f12941bec37d07e90a5e14b829d13e112ee3ae873f05250fa64f384a504220e12154c2a913cd0f9e1f483e702c5102620489e286f702141bd437d86fa2782258c5c703c90ec61d888a713bd12ae04889de89532344469816a894f277c44b8354894335246b144999a92357224bcd211a6d125667b8d0a83bf33dc68841cb8396077a1e6cc5918d90ef662c8c72876f30b462143ab985a31220fbc1f7183d066e0cd8bfa87432f845fd42e983362fd2173cbe117e90a8e15183bd18890a8e15183ab185d0a8e0fb83a1184107de0f481f7181507a60cd81e917ed06a60bb8011043e06a20cdc1e103362f8a0dbc193034206dc4eb429585460a520afc2a302bd0b4e26182d282b7130c0ad42cf89ca0ba2109c4e3059d063e0c783cc836b063c5b681b505ce2e120f0c18f03c2084c5b74205840a0eda1e1c3c3076d124e6f18df2892337846f9448f9bc637c2246cde11be1121e6df8dd088ff36fc6e7447d9b1a07fa23dcd6b1afd11e66b48d7e88ef35ac6be44759ad235f2239cd3f1aad11c66a08d5488d7345c69644679a3234b2230cd191a5d11760de8d02836331e40d8445998f606c222bcc5118c9114e6278c6488a33144633444f984e30e2005c00b182d0f660058c14879b2db40f0418f879a063c5a243cd96822d6a0eece4303b9080672081dc83e7390c72341e79c82391a07ec0fd17fd072607e8bfc801703f40058c00835b07245f240fd879a079c10081f301fa06b45d643cd83922fa21e4c1c917cd077672281dc830738dc0c143b79c4a0eda1e3ce2107b108166ff8204878737f410242039bf6080a1dfcdf9040507fe6cd81fe83fb36640fe417f9b2e05fc1df8da282ff05fc6d741bd998a06f20f7ccc303dd07b666081ec83bf32f40ef41b1991606c20f1cc8903c5075664381d48397320c0e543bd98560eae60e83a1980e07de5f981e983362f7a0f0cb830369066e173819b03ee07a45d28b8103c1066e0cd8bd085cf2dac109cb4116ad069656a81a4841f2b4c0d241dd841e07741d58e5083bb077472c420f8426083c1d58e4e841f077472b4205840a38441de8e08840b0b9c70d42038406383c1de8e0684070b9c70c41ff83fe0efc6d341ff82fe36ca0fec1fd077e36920fec17f1b6106f60fe81ff037a) (ReplayFast.packedGroup 6 0x114622b845118a631546258c3f1471140644b87f7111d04a62178129086105861a881610839121e061873088ff346c3f48d1c83ff07fc24341ed83fe11fa0eac1d503d907260e48c1081fb03f460944878aea121a0f7c5751b9906f60f78501037a34122bbc1ef1a010a2e0f78cfe83fb362c0fe4287850e275c145875913a905fe009817e85ff29e417f44f1819e13c22adc55b13c115c625b85828acf26644ca84ff0ae112c63568581096115664f3897b119225a20d9c9e3096e06ca0d4c00d0351095e181825689c3200c2704515901616fa213c42713bd070e15b81c285930adc4e682c8858f0adc4e682c687430f241d0447d913616e44444477932a0fe222dc99907ed0fce1f083e302c50e9635783f484e3279c1b583d684c726544f1425787c2148210bcd8903f907de3f9859d049905fe1f3852082a31904210412b878a0e7a08bc89b042d030e06185c513a9044e3cc84e281c7045c5048118808711f423f40378086120422d825713ae2894020804502a200dc0458558806f29044de80370902116c021825713ae2894022803300822f740788c190906387c23489df19e6350c4f0879918d220144428df50f721eec44483cb1a0e27746e081a5167e0e24095856702f60fcc614844f1a6638c46c089d516a6078428a83a1184a30d422b81b108ba07dc61f85470ab2044c2fb80930e9e129c4c188b516d207a40718c0f184630c462681db075631d462e81e318e207bc0ea8cff03da344c67d854d08c2343c69e84711aa211dc23e847f048235646b28d791b1207f42ba8dcb045615dc0bf8d851aea35846a68d3b1a4a346c3f48d1c83ef2cfc0fb88b516d107de4028d3307e630a45a981e10a2a309461a8c4b18c231d40f181ef19fe113c22b81b108ba341c6898461059606941d089d513c21e646fa87bb1b8238c40f480e3181e0edc61183cd1862072c623849518ba31c40ea81ed19f615346878d3d1a4e354469d84771a9a11f46b3847f1af209c46c4849703fa346c68e85fb0aea1f043f4835f0fd6098c6ea84c1071a0ff4263898713060c5c3a0824082a30114020808f0ab1038e0f481f705ea07ac5f740378902116c021825713ae2894020815111420e9444f89d501c600dc10f889713bd0e261c483cf13bd09c66e0827080b301644ec42719a9e359c6bc8d8904e10cf608b8a0b023500ce01980350451095e240846908b626f4338833d0e9a095a0e2c2b7038917e66ba84d58aee36140bf433d803e005c3998731031629dc19e809c84af007c00b833b013a08a412b808b0e9227521b9c4c7071909c60fe85751b9608ac2bb817f09aa36120fdc89704e1011e60181fb180901160228049045101060208047045109164ea824514a20dca2acc01f002e0cec04e80ba8a8f1ad4359816a8a8b04e40b74503803e007400b833b0a050e266b6837f1add04ae5bf812b16f9098e4f08dc10a1e372c2a3422b93c237046e38ddf09260f0c0c1854505760f1c2ac83be8087098c02189d708b612041c4801f002e11a44de833b04560c644ea875904ae19c20c2c98703090dd61ba873314ee1cc2131c45b0902098c18c85c313a913566ba8d591ac10cce68d81311a390c8668e8d1b065e2772098c33313b9010e22d848102621354021822505060c82098ca41137a04c440283da89ab0c64190c5c313a904c6240845b071211a452089bd07962a242fe8041008608ac4ee8287026217e426f89d88263010c11582870712095c4ee808b13aa0e242d9813113b2015c02080430642135411545fd8902116c11382628bf71f0c68e45f98d6a044a2a3c48d1bba0f0c6f68183077e151a12bc7330e62062c53b82568b6716cc186c7bb0619044e39a818b0ebe276402b81128bef1d6c3a087348beb02540b645f3988e31722bcc9d516aa15e227ac57509e917c64468a651105140e11885028677098419d45ef867e129424d45ed93c219141a845eb8ffe200c0b541d99006167c0f24123824604940ec82308bd3173c40088b507b50d3e4ca834e8b1b0f2c40083da8a9f1fdc2a742e393aa227c29c842e851f0b8c1474249849216322f2c0bd017e058a2f1c5751b9512ae44b84ab0bb50bfe17f88850f760a921aec09106b917862c3816e8833106449289e28bbf174c2e8816a8bbb044450c81128bb7228444b83688bb326644b945d78afe1e440b5436d93be0db450783668bab01fc196816c85fb133417e45cd80ae0af22e5c8a1110917262e489e0809b013416a409793c225ec46485c88127024c04b40038a7e000c0b645c9886a29b420145c78f4210da2e0c97d12e516fe46885b08b5f1e842d745bd84b2285412a4025804a166a2dac151050608922d9c5c3113e22122d8c7b9098916be3d184008b5b0cc44f845ab851608922d4c19d13b114be4f0816b095214ba2d3c8a1112e0d922d2c5d30ba20c322d1c16b04921e843dc84368b37170c2ea858501d916564ee815714160c8a2c9c9d50a7209b22c7c8c90b1b26544b945858b8604844ea414b8fb204140a5816e89c31724270458393ce13fc40083f68afb089402d82288af7048c09289f080b301644ee43e993ce15ec1f683e906d515ee4f384a5088610ec106821e87d3087c1f442e385c627722bcc12703c114962528364870722841e583831119145e39b8a6b0e7113c625484c48857))) (q (q (ReplayFast.packedGroup 6 0x190a332cc0f0cc915d640085748c2327844a08d1b1a3a1fac308835e8cab19544ef460f8c1e275233ac67513bd1ae64ee83cb00ae0bda31cc63913c117fe2ff89e482ff003c0bf458d878a1632278c0b709e10df61f2837c85230a1c14845498a92277a358c19d13b1194e35988cd0ca60baa0acc0f102b10a662bd829913e11ab661f856d0c6a075663a8c710c860752026c12100990f56042844885b30e1c1ea89e0826727846e083290bc612346ee813285870b64161436f8462045204cc09f02210226044836e81030264040418591520612115cd791ac208aa346cd590d1919de0218d790ced04ce19486a51bda387c09946a98972196a1decc5d07791a9e6ac8d60886708e4260843302dd1a96152862a8d4303c4112469f9ba6278c4f08dc1065213ca34ec84908590bd617a83aa8b2f03642cb41e39316078a219c79f0f2e10ca27cc66309f2085a0d6c1ad0cc919a66938668879b05f431641cb879a072a34dc29b02211a1e14d85dc83df07bc6ee43cd8d0e0f322fcc2f318b9083e6bc8d4d042e35840ff85f9041d1a6663a86428d2f37942a18de68beb00ac2fa468f981a1992115c2171aea178c26a822a8b233494334444b8b22112a0e0c1c1098118be106821102c50e4e1e58393063d075614581d508e113964f08799112e13944c586d70c5e175a159c6b505651a366a1847084a728cc129468b844e2894114468985ea30ca32ccc750cb11a1e17a83b68d0b346c68e847f0fca27ca340ccfd1a1d19fe69286691a9919f668d832b1a3919564bd86548cf737646a68dc71ac217e233ccc7103a9020604084248cef085c24685e31bba37b4099c3bf026513ce24685e309e613f233ac79912f604b214cc29902290ab614082ac896316742584673893e110a24bc495092d19ae3c685c68b2f034c11c859705b5109e42484268cbb08c416a460f8a66183c11b465b814202ea2b0c8490ac1162e35a858a8bef12e42ad458b8b3e17da101c203026515262c585488c571fc431542b38afe0aca32ac79906a918ce4f087970ca91736039850289cf13fc25b83f884ef314c13b8c54878f279c19f84e682f705ec0b742bb878e0aea23ec7ed116a11f2238c5cd0cba11c2107c65d03de18cc10741b18b9a19740d8422b8cba08aa326c65d041d154e32d864d0aa513f632e84fc892f173424b44738b9a11ca165c5cd0595066e326819a8547193432d82a285d3193417440f78c9a03da17ac65b05e9113e32d844e8017196c0058c271875060e32e81828577197415d46698b9a34ea333c65b1849199632d8c228cc7173469e4549914a139221dc9e7087628dc1eb41338cba08142a4412f825e04cc1a8466192f602444ef427384e627c21dec3bd03a90e964f3897d0749197e3cc85d68cbb19744f18e31134238ca32ece31097a38ca2e6cd31100a34ca13dc5cd13b909de13d827702d9196e60c820b183515b661f8c4b0ad91966321828a8caf178c6ee465593c224842014651879a072a327cc2905e630c42f941e98c9a2da409381e88af320e45448836886f05ac2f5843684b70cec12d41e18c9a07842bc464d967a030c59f46359866311c31a464b8516344a2afc6ab0d5a05aa0f0c1e101ee157c5b445d793be225c09f442b93be10ac2eb83568c8f06740cf823e8c231304322838c8b8b075462e8c7083c7226c2c5882483ab18440ea41b18c22114462681b118c2117463a846b03c60b2c14584751a26010c694848d1a7a171427e41cb8c22072a321c61103c5116630884588bb318440d845b98b72227c447430f8f760c3a27ac8010bb110c64ea88a50a7210c2238ccfb1a2a19042308d3d08e2354423a8d65008635e4246821709ea13f2320cd150a9914264f389b910020ffa1e8cc6103b60f4428445438832150c0b643e587ca279231dc99f0b3e02ea31cc631151a18ba31bcc030d3e301231ac2f318b918ce6e08dc68007150c00145458202151420646319022203c1fe462f9022203c1a8462d9a363474066851c8c5725ec2c7462993ca17fc517407180e22762313c2ff0d7e177a21cc43914aa1032311c73f0e9627ca281c50313bd1786002816e8007106400145998472156c2cc824c8aeb26e4152858e828f277c0a385870ab5140e2f081468493022c281407393be21142ba407180e601c40378015001e08fc1a189df0002201412486228c4b278c0b884008c47277402b89b90c4517a64dc85e88c47163418d4249937217442e982a504d609244bd89e08c43099412f89f08c3f027419e461d84c205a42de432393ba0c8c50581568c37346c1af8d1c8c33277430bc0570635184e30984208c2b194c210461382e6194c200461198fe0a1c63e40fd81fa2fc45fc44fb895213ea306c9e10c921e64304c3fd151a0d42303c10702dd18161c3897b06d1018e1128063044d180e0488283044a28cc11145cb874e172a2edc8971142176c041836484d7278c25b826a8c03279c10f84e68bff0f7c20f41a98bca06a221ac9e1086a29f420b45fd93b2064a2fdc9dd00ae0f1418d45f78afe079205dc835150a20da020c16d0676023c019c041008a00cc05d45c59aa237b46b28ddd1af2085c2f145bf8f1a03bc21b4583879e35d22c0c97b13c115d63cb842a8ab708e40b7879f107d155e4f0897b0982156c04b86450aad115e629827718a9) (ReplayFast.packedGroup 6 0x1fb445a85970c7a04bc3ae8765041207041ef89e30fda27844a0889707ca0c1430582db108e210c267863f0c8a0c3411c81770a6e0dac3e780550fd609d20e0c507098217241c684db0c8a17da097c10909f201ac1ef83ed0c7a13e41ef89e30fda165c45a89e112820f9408484dd056e04bc43e8507098217241c684db0c8a12e4178412f8212082427c83df13c61fb42cb88b5112e0fb403580c507ca13742e782b7111e136430586fb13c2250431f812f083a261c26d81c10972002447b80ba8df70c340bb836b033d18f6182833f071e08fc164805505a20c9416781c70635182e050807d06d6067a286c28f0635133e4f084cf127e2784267898706a113e645a87ed0212137418285cf011a0adc1048721112e107c32386710a46053421d824309720e1c4f1850d06aa04fc4f08847108618e431f86450296156c43e830d0a6e043c3e784d90e621f9c3b2862289c3359434c86fa898711343e744b18c9e2f6c0c7410982120a6a0eac18f186a15b432781d481df2a1c3fc80ef061a0632084c7ed021222d41ef89e30b2e0f942e782b702c205dc1b5819e8383250426081c101f714dc30580fb0f9d0ae642189b7136627843ae87250572138440885c882c3225c18f87b907b626dc4f089410e2a133431f838d02c2247426085370f9e042c3f186230d21070648e891f038106ee4f08941037610f4144857d02b208920ddc28303760892084c5cf02120c2c44b88b51115042608486708303083410883ee821322d408484f9136626dc2d084b103262f6c20f8c691bea1d7c6c085cf011a225c4458d07061e130c39c8c290e921cfc5aa81e1031e30c45ed81a501fa30a461a8cf3079e356400585231c3e0bcc10487211a8627846e08181096e12e44f18dd310760ca431e470786be08e429b87ce8c7b211c0d8c6850361060639082b7088605341c384a300d2175c16481a705a60604220843c89f322d42e783da8963173c4de83da8213015c0468e1f056e30fc17982090e5226f44d989b70e4237d420f81930a46356431e84b1019a1c1c6e08bdb034a03f40058453079e31a46a18d8119e604240f98d07185211ac61a82cb189611d463080430d3213e2258cd590a4608243908c3f1c3e0cec2b789e30b2e12c2394c8b50b9e0f6a27cc69f051613e2355c1c7055518f603a807f02ad12c66e989e305e62f6c0d280fd0016114c1e78c691a86360415b8cf31a0e07cc0848c29186a312c63086990516344c23082cb08ea27846e0832908e2010c33c869f0c9e085c0c78d7903c235945aa86670e9214e469481350c35042644b85cf0e8612c421686ab0c7a211c42288430e72103408081090eba1a544f9470782e21c1a390c36106a60f5a38dc4b702e2094238bc64507f915be25b856e8e2b225c186888a8be730c42f986788e0f12dc121823300d21c220c7c3a1031e1992046c08d0e0e1fdc1ef89e30dde2782388c897061a0e4a1b7c32506dd197632e832580ea01fc1924707811a1c1c15b85d10ba61fdc4f0897b0dde2504254826b06a20a3c31f87108c3f047c30f47118a2a177a383c707011a0a6c3884713928a107a388c9b90fee07ec02b889705fe1634231831b13aa01942ee8709013d1c3e03a807f063913d635b84a909e91c3603a807f06451c2e13583d500ca058a381c70306351c262b484b28e0f17a4046470193aa170c3a484c90c1e130204cc19f033a058c06580988a37278406c80e10c8a15141fe44b3833a058a158c1c7095a12cc14c408d8fe2278404683df13c60adc352408d8c8e27844a0830509ba1fc415b841f03261a9410489e3036609ac28d808d014a0194251870105611a964a0897b112e26e42c786c10d7e0c343e8866b0a621a92382c2b706b61bda381c06502c6067a380c43d05a6110237fc73114ce1cda37ec5c30e61190e62e86428df70a2c36644f99a2613e237cc04502d907a64ea8b5503d116fe694847286031e643e8422b9b82199c6b28479008608aa0eec3010b7d060e0c181dc8bdf05dc186427384e619422c4c2090bdd109e4c58589084d1bde096814b027d100e49c891d080504ae060812a8963225c25888b5061a0c7a37ac5771a2513e669484f88de708241f6836b047e0f52378c4a50412066410f83d504e10f361e6861a8ddf225c4dc86c2842b085422446c589461b12373c4c70b6205aa372c0cb02551b8e0be835e8d3b161c34e46e18b0e2124412466b919619aa36fc35f0f9d1b7667e8cf30d191b6e10a82428db3174c2e885df098e1b5e3c885c684030e1c4bd83d683cf079c10044f5937225ec27a46d58bf219e2369ca4507ad1b4633c86628d9f03dc17346cd9a261b2e69486668d93356424c42a7867e0a9a107cd131a5211cc23a820e8d8f129404882288d8b127c2bd4673895a19ca107cd0f0cce16446b2820e8d8718ac31387b90f4213c235ec6bb1ac917e66148c31075617e22a0c5410b211a360ef86691a0e1252216c8970bae297421645bb853608d22c5c0d901a6140a13ec5bb0b1509ce6298c5504fa09ca115cd4d0455198e10f868c8857069c21545bf868e14820d4c011002606a222cc7b901a216fa0dec459037917662ec81bc88bb116422e41f38bb211720c1c18303e5079e0c181e688e7198c23946bb8cc6354a333c6631aa107260e4866681fb03f4333464398ee)) (q (ReplayFast.packedGroup 6 0x31a4004835300d20b24169844104260d3416b815f13c2250467983cf1ab2350c3fd8dc116d203dc0468e1f07960e3c1e0831f1b020d2c3dc87bb002205dc108802d006205ac05783e507be13944f18dd30652194c61f808a82830c6c0e383df02820d2c0088211005a00c40178119024a02ba0d7c2890af905061a48708815f01fc4ea89e112820adc20f8193014e02bc21e84a3051206ec21382b08013050400484288263063c29e868e815737d41df4009828213744de89e100ae0adc4a088970e1a00242e184e30a720e6c08b82190f9e1ae418d833500ca071416882cf038e09a4104829b04e5002600281410e1a225c2698a47137a135c02b89d50156082414d813104be02340028141148e1fb438689d5015604c414d820913c225044de8057056e030c2e985d1098e133c132886d0f720c34266863f037e06bc1a8841d04de261c25c800903261514424824d01420b942c2822b0461099614d8209112e1fb402b83930a0e143432e85dd04720ce405084b90af1097e10c827b06361774032809d038a0b4416781c707f615bc1c5826504be0cec2ea85ac84e70cec2b742698b861fb413e830f05f908ae19d82688013247439f87190e3a0bac48088f9107e00240d3413184120674385819e8157050426e87ed112e27844a089bd00ae0adc0558653133e0b6c4428219061e0c34286827b0b3e076422588390c72191438340ab93aa00140a084dd0fda225c4de84d700ae278c19380ab02820c9c4f1800513aa1fb444b89e11282291c4de808d056e030c2e8813110da1ee4187830d099a18fc1d189e1028213742e882b7011a00143f68941112e27544f18327018604c4186863f02f21ee42668df510da049c5aa870d1a0e33cc1e78d5918d236042698a47137a135c5b480f7079203f400580571c3e0a1c3a1874b0e7e30a461a845103e60cbc14782ed1092211c4218273109233cc07b83c901fa002c6148c3508a207cc6fa89e313aa049c5aa889713c225043f683cf1ab2360415b83150326346c5ed846b031e154c61885f9189a076c33c869919f60a2c097864108e608ac6a1835b0122204c01180e905660ff408f82310972150c199427384fe09cc15b81910d060c943e7899d066d09ce5ed818f0aa630c42fc8c4d03b619e434c8cfb0516343c689864108c211cc1b08d4304561644190861b04e6144415143a38e6e1d6c3b0826b051e0bb408081928157221410c830f04fe13640c586b10bca04541b78671036e1c0c0b38375042202140eb857d01561b1216dc6530ba20c3416d4101908a21244f08101081a151411c83fd0d2a261c0d342a397e20a8a1b0c9d5056e0d6c04882b0866f1fa44f9433382ce101a197ca4704d504c62698a4709ae015c1c987d904fe04c41978299093e12b4137820d0422067c0b14327948e019413542c783e2075a139ccf30b221a341998272848b12e426d42378a6608dc083856a8387134419b8587048905060a083df13c60f944f082b71282133c0e18141033e0dac10883d4838727543a488a50a721f3c18b85c304ea04a4063863f037e05ba0a0c9e1056e0b1c0a08897096105064f08713058e1d2415b88a50a720ea44f08713056e0b1c45285390e1a1f3c046814d09721d2402b81c30b861fb420f856903260674338840b074604d41c0863f0e2a05040858361064d0ea618b839b04ea133431f819308150c4e1898380858f02340a689e1056e0b1c18581810e4208041aac9e11282225c3f6813f06aa1bdc322863913c612da163c08d13aa27843898057083e15a43868193033a0e8c1d485e500ca0c8c0538361058e0b4c220843d094610ea1d4c70d083e053425c89e10e2627541928323014e0d8416382d3088210f4251843a807b113401e436186c210ea1d1c3cb0d720c6c0538065038a058c169821108820f5c251843c864b0a3c03280bb02c6028403ec21100f90b6e3f686530db10ace4ea80e90a3208c43e7841302fa05041c842b193aa03a428c82310dc61f3a057c35b015e0b1c1da82d30771070e002808d029a278402b8305078a04ac389832506b622841d483a30a1a0b1c16882cf01820adc25c805510de1ae43ec81310bf6019415841478ba617443734055818202ec05081110535001602a89d5000a26f427c847c800b023402a81470566082415b89d513c2226c25885b70e92183c26483530ff601a445a854107ca0f7c23789e31282133c11c816f08660b6c00287e10142070c26f82d106760b3c02786aa8a83278425887130e1205dc0c986710a060e1c22184b70972278c17884cf026a14b4263450393c201cc28d850285671fec4ea82b30ebe16dc4f082b711361d2433887390d6609d227cc1470c8d133e4f08645124610720a3c9e100aa275415b889b0962051c4de84dd08f912c618584e2828f015410489e1011a12c44f1870113aa16dc3a4860f0992226c15b87ed116a051c1f285c909b612e42ad864512821072258c3df029a12da13ac30d09c5051e4f082b70e260534390820109721c5c0a341c193c60f7c22184070946029421e412f862a346c2a0407580ea01fc0ab408b85e60f2407e8c29186a312c63086990516002c22981f31bea11c433c864f031e2f6c0c94033811600ca084cdf508e2064c258867880ab0adc08484dd09f20f9403583df07da03144f189e11282) (ReplayFast.packedGroup 6 0x17e433c8577001611440de89e71b820f3c6ac8df51c3e36046838d1308c21534239847500861a7c10b8d791aca199c6a184a50875084e4f38212850326e44de8281050b27843cc830b13ce06040a683d7040212941aa4281800a278c4de89b913ce084a12ec9b913ce26f40a684b900aa29ac45a87ed048a09744f18597000a09a413fc9e10fda1e6438a88cd02c109a60bb859d0a0a1c2212ec055137a1fb445a82451372279c0028212848b0c2c44b831e838b06943478bf117f1052e42389e10f32146c0e2405580aa26e44f341458f3225ec180814b0a6212a42f640558c8e278443e814513c2250402a83ed07d603144f083df13c60f9443c886510e221f418289bd078a097429a84e90f32133c11c86f7107e09120a2c11313a901f614785fa80ab0c144de8a6b10fa219412f80550ce227543a4819313aa10c429c82e30b0e04d41c081450c0d015618289bd137221f4438886510f2097c02a87090c8e03041e280570a1a01f208ec0d5023901f60a686a900f9015632383c500ae278400281dd13c60c141708799020a1e640c6814d097202ec02a82f10b3a09a2139c847038909a626384ce84cf0e1c3cc8105094a130438b86f6822722940894265933e158212fc523083d097614785fa83ab30fc0d280fd0e921d0c5aa8c2903c20752115c2dd02d9084e0bf86db00c5001e4f084c1082e18cc1574005800a279c00383050fee0c2c44b831f1372153c2e885d3056e07c64f387f713c205244bd84a9086e20bc1fc41c7912e25040c686e680670cec019816c82a704d436f406d8e9201b20a4c9e1128218fc46982848283279c35b845a826f0cec09b86208217278c0b8840681cf243405d40c7851e02ea036c5730e6101ae0f8816c80d3073c0e9806c800f001403489bd000e04e44f04007800a01a44de89e70fe205041f28563056e278c0b8828d13c20a144bd864507ea0fe427385c9041626344c98007028200144f380c7000a279c3f88069028226f41f289e313c225ec27383f504160f8c2b1806b018a039c4f389bd13c20a34142863f0fe225ec1fa86c10381039e02b829b078a18741b740c78bd2039a003c9d50e92229429c81850dc21f3c0a4816f02a6042c06380ff0fc627cc391800704ce16f20e0c5cf116a07020e2c843047214dc18940f581ea27820e0c30d0a0106fe3a488a50a721a740df87cf070204d452f851f072106fe45285390f9e0e0409a810b0ab506ee67d86411a2a199c2308d6508e611ec33b414180d226f400289e70fe20adc4f08941112e063402b81410d7e057a0a0c2b713c2250444b818d0281057e36082a50e2212a428685b08273279c3f8834e81eb19141fe81390d2101a600289e70fe20adc07a89d50e92229429c831700d20f944f089e7137222944bd82750d7e0fd2034c5c3137201a40c6839b054a118a07ac00502be039c00281bb13c1039e00289e713721fc41f2856300d60a6c02b8897056e2784352897b1282278c1fa85ed09ce05c41f1820b0d7e1b0419c82510bca09d4186865d01ea1f44382844d01cd06ee15b889700d206344f389b90fe21a944bd89e302e2050435f86c1054a0c3425484c509ce16ba0c6c7bb0319057e4f389b90fe2173c45a85010f761ee415281bb07ca057a0ddc14113c1057e2c083f48283279c3f8897b07ea0fdc254844702ee0194031411993e21884140822880bb017411140af93c21c4c4c586490c1102a645a85cf07b5023644b87ed0fb20c7c1e586b90a1a15841af40698a46107a031c19f096500de3a185aa8013018c1488224800b00241a987fb00d2001402b803706160c14164889704260c7c1a683cb069600c401781110535022e20780ae80ff18fc205403780120d4c3fd806913c2015c15b82c912820b4410982cf069a01fc3a485390a9222943e7869d0e1a022c15e831b066a0d7c0e3817d0c8a05b42e180370c5219c4205408b8ff627844a085390e920f2c1e2834b0b860e6c0bb8715099a18fc205819280ff00241a980690592084c1a682d1059e1fec4f0800500ae275403f89bd09ba291c234848106961c34018802f011a0504002805713aa002403f846909021fec26e870d06a601a41648213069a0d2c018802f011a05dc2698a47137a135c16882cf13c202a4002805713aa002403f846909021fec26e870d06a601a41648213069a0d2c018802f011a225c4de89e1062a086408c89e100fe137400487fb06a601a41648213069a0d2c0bb8711005e12040af86530115057e03f8a4704d5046616d89e281530c6c2868119038e049411881670152101c32982db0aa21b9a0a0c6b90b2a0f6c0e382db053605c417281b304ba018411840a9815202be20a8298811b137c17281210675022e14d871a80ff015c03f82bd13aa01fc35c8d1b112e33cc0028c6916d203dc1e480fd00162d54093819b026230dc22881f300120d4c03482c905a61104109834d05a20b3c4f08941079e35646a187fb1b82015c0468e1f071e36041a5831f1a0e1c34155817704220c3423581c71bea17fc31482cb17b611d42a98043186631340ed86990516344c69486671aca35e410b85e30c9a371c26a8d751ac235340978cfb0cf218d461f84b702e2194c0e0407f93aa225c004835300d20b24169844104260d3416b815f05a20b3c3fd800500ae01fc0a08897000a)))) (q (q (q (ReplayFast.packedGroup 6 0x19c40168a6b133e01a41e5885b10d6015c18d828f038d01a60168031137a01540c9825f0ce229ac4db89b300d101ce0d280fd001603dc0c78c3708a207cc6e083cf1ab236046148c31189a076c34c828b08ce0b2c23a80430d3e085c0398d7880d3278432987ed0e2a1ad40ec859f049a20440a54031800e00c41e588b500ae0a6c18d85dd00de00bc384403180aa26f46348193006226e44f382090ad2001c0ce821f005a37d453589b7136601a2039cd651a0e1b32034cbdb034a03f43a18c29186a1d245aa81e1031e30c462681db0016114434c81bd0e7e350c4f083291b821fb41e78d591c3e279c6c08cf3112e1e640ea8dd3096e110c1c3865f099604b40d3827f0806043448580e6806301544de819317b6069407e8743185230d43a48b5503c2063c6188c4d03b6002c2288c690d3206f42b480071372279c0ce821f1a86278401683291b820f3c6ac8df51c3e36040188dd300d222d45b481270aa617e433c857719e611c2034c0311ba62784016865300aa26f40c98bdb034a03f43a18c29186a1d245aa81e1031e30c40058c690e7e15a400389b913ce067410f8d431b8237d470f8a6b136e26cc19487ed079e35646c08cf30e2a341c2cf824d108e0bcc0d8403193c200b4329871f0e7e26f402a8569000e26e44f3825f0fda29ac4db89b300620f2c42d886b0c320a3c03783fb04ca18bc1338442806327843f687990e2a07642cf863b049a24340d38811080500b600389e100aa1fb4016830b048a044c1e588b513aa015c14d85dd005e0fbc0ce402d937a15a400389b913ce067410f89e30c52097c33889e10fda29ac03989bd0ad2001c4dc89e7033a087c4f18629083e097c33889e10fda26dc4d9803100d200c44de80551372279c4f186290ad2001c0ce825f0ce237d470f8a6b136e26cc01687ed112e0c7c18787390ebe2da4093809a80d312dc0d9826b02e20824052806f05ba19cc2218709070e128c017823304aa0a7414b833b026e0cb4034844d026a09cc32f407393aa1d2444d823700e621ac089407380e601543f689d504fa27844de89b913ce29ac33889e30c521d2412f80a680e712dc0d9826b02e20824221806f070e1c24039858b0b9a140c0bb82330a7e191409a879103160e3429682f90e7102ee37680ba814f1c5429c807e805b06742b4841f13ce0f2c45a86b9014e015c30c806f05ba1c2431785e5005e00b433980e3022208c40c5829f0e7215ec36286a3035d02ee13586eb018d026e5ed80f7031e087c6348dc113c21fb444b8799063e0c3c39c875b013627843cc87ed0c920404216409b8136154c5aa827d0a7201fc13a409b99e62f6c0d280fd186e30a46188c4d03b61a64145800b08a207cc10f8dd5079e360404d8cf317b6069407e8c37186631340ed86990516002c22881f30f32350c3f68de51bce143c4998273041e10b436a409b8bf21b42018c9bd083e278c00389b913ce0a1c3a480bb097200c405d89bd00aa26cc4dc89e71c3e001c3a487430e7e278c3148bdb034a03f46148c3516aa07840c78c31189a076c005845118d21a640de8569033a087c6a18df5136e2644093809b137a01546c089b31372279c70f83cf13c2370400387490e861cfc06c80bb1322015c4f1862917b6069407e8c29186a2d540f0818f186231340ed800b08a231a434c81bd0ad2067410f825f1bea26dc39f8749050e350c6ea89e31b8227843f683cf1ab2360467988970f321a141458d0708ce344c1658d2908ea199c0218d651af2085c2f18ddd092613f46f68de51bce24b420d84190c46069c118835705da024c147850d056a040c3f284c301d9026e5b485530bf219e42bb820e806306cc13581710412029403782dd0ce6110c38484a3006200bc016823304aa074c14b833b065a008c04d82bc841f0f3c6ac8d8119e61a1467d8d0708ce083a05dc9bd00aa36044d989b913ce387c1e789e11b82001c3a487430e7e03644f1862917b6069407e8c29186a2d540f0818f186231340ed800b08a231a434c81bd0ad2067410f8d431baa1fb46ac8df5136e084c4de80551372279c4f1862917b6069407e8743185230d43a48b5503c2063c6188c4d03b6002c2288c690d3206f439f8569000e067410f8df51c3e26dc4d9812704ba26e44f385a101760a3c135425d96d2154c2fc86790aee350c6ea8dc113c20f3c6ac8d811a0e344c230854d0596199c23a8d65008635e410b85e31bba124c27e8ded1bca379c4998685041e33cc67d4213836609ac2b281a7125a379c67981d481b3278c3148bdb034a03f46148c3516aa07840c78c31189a076c005845118d21a640de819d0ad237546fa88b50aaa2da409385530bf219e42bb8cf30cc5001e4dc89bd050a26cc10989b704ba2754535828113c2226c4de8671032608dc12f87ed1372279c21d8387094a173406c8645026a001c206852d119a1a54349842a81f327843f68599063e191409a80f906e50976109825d137a064c12f867100ae1fb44dc89e7136e26cc002814d097210ec51b83d505360e1c38482e105120f2c2ee80a1029615e2144c14b107d071e4f087ed0cd6278432987ed0f32063404681c70a8e146c0ec859f102215e2109c005137a01544dc825d0e9227543a1821318d22da407b83c901fa064c5ed818f186e30a46188c4d03b61a645aa81270aa6) (ReplayFast.packedGroup 6 0x13743f680070152015c44b84d3148e135c4f1807d13c6001426e87ed000e02a45b480f7079203f4005812700ae31a46c084d3148e135c67980c30b8617445aa819b026230dc22881f31bea09ac0d9829b051e0b7430f819317b6154c6198c4d03b61a64145807f13c2250444b8799031a13d470f8dd50fda0f3c6ac8c6919e637041e5871101760bb4336863f0d66212428b80030e86379c1fe85f91026015203fc04d05aa05b4092808a80fb0864442831b061e0b7c16e84d903161ac42f28115024a08c40cf867100c606dc0b3808b0c5e0dd4042840708aa15f202ac6791a8606ea018c19902c500b667980f7079203f40058127033604c461b845103e6341c68984611bea37044f0898b185230c46238c5d0cf233ec2a68d0f08e611d4021848d0786060c15d83bf1bda37742f182171af2359435d802d076e154c5ed8192800b00c402a80050fda0fac02b8031112e001c054829b00fa27844a08897006200141f583ed0bca0f7c4f187ed07ca1e642678007015200bc0398df5187e2da407b83c901fa1bbc6ac8dd318d2049c6c08cf30b8617445aa819b026230dc2b6865919e60bcc07b83c901fa002c22981f31a0e344c2308e1f079e278419481271282225c3cc818d1b821ee4186863f06a2262c614864f0cf233ec2a684711a1e11cc6a184750de2010c5ed81330aa6085c1db8d79005a1af203ec2190bba027c031405593ce1fc400389e11282225c3cc818d00aa278c02b807d02ee1744384821905be0c6a03ec9e70292225c4f08799061a07c444640738f3213a403f402f80ae225c4a08799000e0b6c10c850d04f609941af87cf0a6e10ca002c9e10f32001405783290fda00c403e8b6901ee31a402b8d8119e637040038d59079e1bbc01789e10dde387c3cc80af0ce231a402b889719e6001c16d8653133e086444283db06361434187830d116637d426c873102ee167c0f281930eb61d2c384857917b6069c16f881508fe350c039402f987e082404682090fda225c4f089410f3212dc2218387094a175c26586390c8a18fc11c802f0a6e1ee43e785df043214a2046cdd305e60f2407e8c29186a312c63086990516387c005845103e615a4084819d0c02350a03fc239011900164f1809713c627844a088970f320634002809909ea05dc03f87088133278c3f6889713c225043cc826b0366082425b82df08860e1c252812d0bae132c4258249000618c4322863f0e1217bc017409784d6082414d817105be08d4384407f80e205fa03ec0070fda02a202ac9e713c21e641cc8559012e232447d8459054900c64f08941112e1e640c680070fda00c41f2805500621bcc0cf405593ce25ec1fa82a500fa1452018c9e1000e01fc3f6889713c225043cc803113c61a9402a8057078a0304323812b0a6a053410482d5053610ec10080d501ba177416c813f0476157431c407f93ce04e44bd814913c601fc02b83c505360c6c16f809880ff279c3f688b5038205dc2ce86c100c6092c22383f680ab1fb444b89e112821e6400380050b9e22d444782090c8e08041e3843f094e04fc25c863904d218fc1864031800a07742b487090c5e191c1ea400780620c2c02a89b913ce001c4f0811313aa0fb41f783df13c60f943f682450796027c03f80570d0d00c602a87ed079e356401882f3187e26e44f380071b8227841ef89e307ca37d470f8a6b1b0226f467988970f322504683807f16d203dc1e480fd0016114c04d80a718d2034c082853703e6184443587cf08d605843f5817704f60c8c1b5819117b6063c61b856d0d320a2c6898d2908e611d4021869f042e35e46b286bb025e33ec33c80a50c9d029e02a89b913ce001c1ef89e307ca27844a08799099e08e401882f3187e01fc5b480f7079203f40058453112e33cc3f68209065237046e983ed07d637d470f8d81137a17940938c6903e6064c5ed80a71a860234435824d014206a403140a781ee0f2407e818f186e15b434c828b0fda0f3c6ac8c3f0d5a11c42a9867916aa078c32740a59316183204dc9e10f3229ac4ea8593022615fc2c3886b02c1023614d805704120c7c3ec83cb0d7214342ee82d506560284118857909720ce203fc9e112821e6426788970fda29ac45a859702c207dc2ce82b9047203fc07d4069899a01fa018c0551372279c00389e107be278c32983ed07ca1fb4018830b07de091436b894102ee216c034816a806327844a0803080d31e640c6403180aa26e44f3800707be278c4cf87ed13c2194c1f288970f32133c018886b061a166431d853700ae0a3c3e787eb02ad00c602b808c805f03bc37b402d8b221b7433e80cd04ee1942003c055000e00b43f68245079622d44f0830b0226275402b829b0bba00bc1ee83ee805b278401889d5005a21ac089402d80aa26f40c98031136627543a489b714d600b44f0889b038619c411b8569000e26e44f3819d043e097c6c0806911361d243f6899f04fa03e2034cc3f05e6082404d403180aa26f42b480071372279c0ce821f04be00b44db89b31b0200c40348c3f05e6082404dc19317b6069407e800b08a6350c634867113c20ca46e087ed079e356470f89e719e61e640f980af185230d46258c610d320a2c04d8387088612e425b8dd3021203dc0f08b69037e2d5204dc9e10fda052c32f4069806226f402a819304be)) (q (ReplayFast.packedGroup 6 0x28bc20f40eb83fa35d46bb83cf1a8a1262073c8c908ed03760be83f081ab13fc2b88a8f07fd03466f48e1d040503364f1842314561012063c095055502b600184b70b1102666b78389030d021e0c989d680cf277418285fa80bf28b40eb405b93ce26e44008141151e158a02ac0870429014e3c785c68007000c4ec403793ba0b7c18d4003819a275c00189df000e277201ac9df112e27844bd89410cbe19d40a24003900203344eb84dd137a000c0bb8035006e000c2418087042900de4ea8311054100d600184830b8627540438214800703344eb8035137a00dc00189e111a6234446485df13c610a403189dd05be037201bc0cd13ae26f44f08037090a117c0788649004a200424184dd00c60004214867100821cc44ea80f500ca037201bc0cd13ae18fc2ef800100c500d600389dc804b0a1c1ec8224800701544ea8091090a117c06689d7004a01544ea803713c203344eb8671019a275c4a0840b0a62000c4ad86c10d7e14ba001c05513aa0094400845f090a26f437f8517090e062c001811f00ce00d419e89dc8007145c0c589bd0e62121c37f80cd13b2015401288010906117c236848509a6135c52385a900b6062c2e889d71282102c29889d50076103400189d90132017c02981ab03ad000e2e884fb02e6062c4ea821504c2000a02dc2270ace016a033c22700ce016a04cc515051e1ee400089d5015a278c204812301d602644ee40ad8f1e0344073400393b227741f7800300ae03b41ce81d680cf276414d856680b71abc2e04055900203344eb84dd137a170c18880550d820a8202ac0cd13ae26f402a8670808b0a6c30f4025808a00944ea848509060f544ec8062808b009426e85c3137a03344eb8311100201140bb85b2808b276403140418b860c4402a86c10541009e00389dc804b03344eb802513ba001c4ec40258002200406689d708be11b424284dd148e26f4077895b004a0b14032806713c2009c4ee82b713ae27844a0841d00ce019406380410e4e276402b80d4808327844ba897713ae250403282c5000201544ea866100821cfc38c824107b50106398840b0ba617442ef803b09f6184c0b985bd0676086c2cd402792fa13642e185d113aa13343308737050e15f4020859b004e0c8a012c0ef12b600540008013019a275c241845f090a291c4de89dd07de0b0c0128a47002600544ee83ef090614844f182c305c203bc4ad89550002200406689d708be11b424284dd09a6135c4de867100aa27541b680ad114201544ea89d903160d641d685e900ae011439884870bbe108430a817304b2075c30f805a815b01544ea809106c9009626c85d10bbe1334210873713b205cc143874307b2015c14d857d008200940eb405b872e016c2fa86b9106901164ec82870e861c642be8045045222240b680ad0d720cc408c40ef8002200406689d70906117c26e8a47137a03bc07c874913aa03d44b980fb13b903e606689d701de0004400848308be11b424284dd148e26f407c80f512e626544f1825713b903e64ec89d701de00044ea85c301f225cc15f82fd01fe0d944508101110903ee00a801307de03ea080c30b01f6277207fc09303ca087405086e909bd03ee290826281f327542e189d706221b042d940f581220d94450862681df0adc1a8894113c103b6386836d012a01e419140e79002168a071c97d01b103764ee858d0c2d0366400858e81ab163418d40cd83262762063c91d125a108a05dc283067600cc0aa8318815f26f44dc843a814f30c42b68c4d07a102961d3812a8137027c34d406b980630144ec81b500d502664ea85e5013220041c1409980ae0b5204bc9e7132a1422045c3cb07b5001e001800701161fb40fd408d92820c02045c00306060c142e785c313aa1fb412283cb00ae0a6c2ee809f00c501fe4f3897b00fd020618685b880ff12a41fa407d866a1472039c1630c5e1794040406f85ee01dc18d40558e921bf2017c5c308c500b60b282c68057279c1fa83f90416159a002c2cb08e9000e00189e112821e644ea88a50a721f3c00387ed0056275445289e112821e6429c8749078a09ec338800502a6064a015c9d5114a1d2429c831713c225040c287990b66164c2e182e30cda18fc2c38117029e1a4445986b902ba04ec1af89f3130603d2002c9d50b8604a2001c00313ce05244f0897b000a25043cc80070fe2225c0c6805700560f940af83f4805727844f3897b0fe204e44f1802b051e0b7c28a816b02ee018a015c9e313ce189422384e707ee1b042544003800a137444b84d3148e135c4f080070fda02a402b8003053600bc361802b000a13743f6800713c2225c52380a9000600bc3618e1f065233cc63482f316d203dc1e480fd187e0a6c1048127079e35644a08799031a360406185c30ba22d54263819b099e04c40398c370ada21b418686990c7e0a2c1a8838d00aa374c016402b84320c6c286827b0bba01dc050809f013a00ac0378062805708243f6889713c225043cc807f00fa05f43228923046205b41fe832d00560cc41c3862104de12bc15689f080ff15e425c82ef04dd01f6424870680ab1c6c47f89030cb500be10489e304d60b7c0b885bb00c5000e00284dd0fda001c02b89e11282225c3cc818d000600bc16d899f0c8a133c10c8885098e1434187859f03b218e42bc4003800a) (ReplayFast.packedGroup 6 0x12e0cd868e805b00b404584dd0095022e04580a5005a02a40c8829b018203741f583ed025e0dac04f821502a227741e28057023a1b920a8c30513b9037605480ef005a0c144ee40a98116275c00389dc814b279c3f881b68117277c016819f033a088405289dc8097279c40081b6808b173c061861e8067173c3af84d8805b00b44f28192805b012c4f281a113ae27944ee800713be01541ee83ef00ae06fc3a18649036a0374029855f053600cc10e802d033e0dac10f816302ca08c402280a90bd6177c04582d48097279c40081b6808b015c016821d02a205cc02586ff008a05b206ec9d713ca277400389df01b906fe4eb89e51372279c4ee800713be01541ee81bf13ae279400389df1372279c4de8569043e129421d40dd829203720dfc3eb00c503761ee805513c60f9c0df816281a7034c06e41df8a2218dc11940e1826e077a06bc021003e07e2069c0d301ae186a06dc0db01c2186a11ac017003207e20dbc9e513ce25f435789b9036e0fd422288d30bbd08ce2f0806a844f085c70f84f283e313846bc41d383a6275a052c3050149077e17a81de817307f40c980b8838307046a640cb97f207c2007c0cb001e058a112cd450d950876061873084331bd40ed41ab99f606aa017c9b9005d077634482f4836330c40ee41ab835606c205cc9d70c9202e20a8c8cd02a1084e46682ea841f22841d3888c84070cec2b341cb987e0bcc0e541db8a96076a100c2f30be5077e17985c480c3018426a41d581221492099c13313cd049667e81de80c30754092405d80c201720fec1a113b107e631689dc8363076c6838d0e825b0f1402640cf8676096c050812c817b027c02b8231017a0b9205cc9d712820532036c0b9019e1b04036401393ba00540098307036105e60bc866517e206620fbc2f50b8a0bca0f8c68f0a7a03da0f5c8b11126223a0f2c3e105be10020f1c21f0385078634c81b2838712dc10481c283bb311c32140f781ee19945f886ce838f05fc34481c717b504262278108833703b40cd41db9a56199a0d7cd2b08e506ae2bb8d14834f0a2c0d34113822630d207ec0fd1869002e07e800a8353154c1d541858aa60eda0bfc553186505e60f083a0829707841e440f781ee0e82079c1ab13cd039e07389e6812f025c4f340c992f605fa05ac0b501e500ee064803a828f06a44f340a98bd602a2029c7b90ffe014a084c451035e1762076c0f70791038e61f82f3030903660898c29001630d422840898296275a043c007010d021644f85c3029d00ee1a08088806710e44eb400f878a0212006c00d0b862752006c9e113ba27940068801001e0fbc0bc8146801f279408489e1137218ac4ef89dd03ba2004006814702f200cc00781da8067087c0b18165041227940f189e11002051c08489b901b219841c385cf0c56038c46489e5001a030c4a0866d0c7e03b42fe8413081a00ec143857d0b3600ca0f1c9d713b2064a0eec9e5001a0fac0edc9d900c5051e2ef87a1028d042635f85df0f4214544f040ed93ba05e41f789d900ae10840b9829b008a012c016816d00c601c4076409b841a16d2042c0570135003602a8013001a277c317808508920d2408489e083b31f543e982b70b4d0756250858283a7062c26c404b93b207e4025405f93b205c414d805700bd012e4ec829b0095072639b8a6b0e7104966a284a1024904a64ea85390251071e0f589d8838712940d4800307be126a0e0c6691a0e12520dfc9e305be09aa0ddc00713b1052e0a58412836b275c05b80b3128214c408f41b3834e33cc14541b193ba0f140bd407793ba019c18283c500ae01dc15e41af814e1a620d5c7ed100a277c25281a9870a291c13740dd81ba02620d3c4611a0e344a0ccc1e105cd065602b83c50bb9063e5fc868e812f232404b418781260d720c2cc4b18c104de31b813682ff0e1c330836482f7277416f8618829b05344eb416f847a08a20a1c5a1116a050a0b3c23d0d8d03fe4f384b701fd059616282c2826305ac186813082c31e540b7415f93ba341c316846a82ab279c35f8096829f221c5448884829b14e4205414b94e610420a4c9d9033d05166a683cd0b2105064de85cf09b104fe295830d110d04ee05689e281e702cc18680f2826f14440bd806a826712a41d241318bd6014a097c3ed047d01fe4f387f700fd04b62b388348257094c12841258d9235da08cc4dd060a0462079c66f01e5048e4f386d30709047e4eb84cd0815046619f80a481ab12dc06a41178e622764338819513ad045625e89a113c502361ef89e113c60424046830513b902363f8808d0f7204544f0897b07be15d44f141158fe2277418287bb011b122424583ed07d6031404689e1000604641d883a70caa024c212809e811b0fb41f580c50912000c3f8811907da0fac0b183b113c202341d383b113c21e644bd812d07be278c08b83ed07d6275c08a89d8811b02344eb89d9032104661cf83c513b9045e4f089410a6e155a08ac1630321044e0e48c0301fa06945ee8bdb14623012088c9d5115a0eca01ec03d13ad035606a89e6821b018c4ec41098fee1bba056c3df0159041627589d680a7232c02940258e860092016c02d13b1040e182824482030a9c4f340ff93ce0b0421f40fb859a279a02ac34500a9026604c8d6c81f3006c00b806a81eb00ec07240ef93ca))) (q (q (ReplayFast.packedGroup 6 0x17a44f3410b800609c2082c58d13cd040e00183e8820312ec4f340f38622279a077c0030551037614989e6819b1b044f340ad9192279a054c97713cd028646989e68127000c1eb408d91b2279a038c6bf13cd000e00189e480cb15f437c404d81ba0da2006c8a1041e16944444003800627740cd89d7000e2762001c00313ba002408c89de8007277400485e9011a277c02a89d900ae0a6c400809300fe02442528209137201344f1800d0006163418d85dd03fa018c1f5807100ca126c2d3823b05fe02b43634093811a277c1ee805507dd02364ec89b9009a278c00680030fe207ec00389d7011a03ba026c04d13be070c0388345021901364ee804d13ae001c4ec404d801201fc0cb89b90fe208244ee84b707be0a0c0b98103061207ec1f783cb10ba052c06185cf001a17442e9809f009a27841bd897b012612a4232884b02f20924066407f82a6002201dc20913ce200410589b9012e278c06a8171040e00ec4ee407b93c605c401dc0a9021900d60cd89d713ba00d408c89df000e276201ac0350ba6066c4eb89e7054a276401d800713b900ee4ec800113be00ec031405d854a279a01ac0350336275c4f089410ba206a408a84dd0412174c09d810113be1e6402e820909ba06a42e8813b04860d1c1a480f313b101764f18131098e18fc10988fd083900d601a85cf0182277201ac19b0352279c4cc899513c6275c43d85d110fe00d41d389e1030e0454440886710e600ec2e98133095201fc25f89d9053605c409580a1013a01740a483f280bb278425489d71282042c312828f00f613c40b584cd107a150c0b6863f02fa017420e8287056e04140b4413b90f621fc0cd89d7006a265409d41a9910221ec0d4800f13c106a60cd89d713ba04644ef800713b1066e0c989d881cf279c4dc80c981ce279a041c6050106032206ec08301b9064640089e681cf200407340938fe2024a0c2c0f709de0ef40c289b90b662d520c1c2f3187e30a407680fd01c6060a016c02d0011060e07b81b081cb17c410780e482f3278421a81870d4105ce4f280030c5103ee365867f01f505a617d836282a700b44ec40fb81f6002c0a9416189ee085c32b803f025e0544088848d0086152c07d41538086085c2468657021e00fc097815183ce26f40c1412599e60492034c06913cd03362a189e3080e03340b4822a829b1b2c683864a815702ac6e0850a827b195c01f40db9ab2036a075c4f700160f3c09e40db81b6002c6b080ea824b04940e0414b832e078a0a2c5130b2219ea09ecd450cfd03ee6ac80fa826b052c0d489d88197276407680ca815737bc05541299bda0642088cded02a100fe6f680aa807b00fc01e410f9bea05ca083cdf5033503fe2df81b681f706bc0db40f5859606da070c5bf08e9036e2c88d4e815b0a1c39840a381ea2752045c20513cd00be0178bf105d2071c4ec82f50a7a022a02fc9e712ea26341fc404b93ce201c46880fa805f012c4ec4009801208244f289d913aa002410589e7005d003e4f380a307fd00264f289e113aa227c00485c300be003c4f3880105fe025a02fc9dd13b2064c4f0830513aa170c00489e71372227c4eb874905c604a42c689d70e9214e444f8106801f27744f1805f13c227544eb80ad13c6276400489e71372052440083dd03fa036c007804081b727544ec89b9100222d42dc87bb054a00ba05cc03b021902b64a0878f0735028e54783f68127277c4bd83d280d312742578146801327944ec800913aa27843a280b880171a9c0df4009801227940c989d88013279400584dd028a277c25289d713aa14e44de84d304da00241a18345015900264f089d71282275429c889f0b8604f43a4806913aa27844eb89410e9205144ef8093056e07541b280a302220eec14a800901e20534338406980d2043c3988670815b2764031406993ae1d2444f89410a7201a413a400b93ca05144f289df015a002c1e383eb13ca276401d806280172794056814513be002c1ef80fe801727744eb89e501c202b46fa8d451ab227544f0889f13ae1d242e181291b822f6c5a98bf10332278c1948dd31b0233cc0a58c29001603f40bc80a708ba30c46838c6919e630a434c81a70c960b2c09a81e50d9606ac06b80da828b275c0dd89dc81c3001c4ec40db81b6038209accf3185235b41c481df03ee0512056c9d7015a277c4ee89e5000e2762056c9dd13ca085405689e3001a27844ea89d70e9214e418283c5113e04a4217810793b2275c4a0827b0ce215ac09a8153020e058210ac9e513aa170c44f89b910020bfc4ec8462840b1b0440483fe81a708d406941f980f20c72005c0fd0015075615b8093102e0d9a068cded03aa0342096cb69024e022a009cc03180a011c03581f50259003e4ee8013001d06a60d48178825b0dc41bb89f0805b00b44f040c1818204b20d4c53d031d012e07b853d009505160d58cfb036e343c021848d02e6079c09783bf1bda195c10b84f7035235bc6b088570289079623a84f70086089a0eac5e3091d06fe6b38d7a836f359423c41a99aca35ea0d0c44f08a5002e0058450833738741e141919c3a08120bfce1d057505ce70f83c282a3387c102412f9c3e0aea08ec9b913cd03ce03189e481bb07544ef40b5900203ca054c1e513c5022e04581a8814b174c05a408b82f205fa016c02d13c9) (ReplayFast.packedGroup 6 0x12e002804a801f00140074075800a033a039c005011501c600280d080db00140a5406b800a01b2034c00502750196002809680bb0014046405b800a016a020c005008100ae002802a80ab001409c4051800a04aa026c0050209012600280f2808f00141be89e6807b001402e4039800a0372019c005032100c60028278805f00140664027800a02b200ec0050151005600280a08027001408e401180e200164f2813113be00141a289d90686018a002c0090262277c04889e10062250400280b3016e14c409889df00fe024401c84a513ca08240a3823d03121b1c3458287023d0016004801d0262277c03f80910022001401c84a513ca2fc44f08c290026227c5aa813509de08240e1814713c6045407d86530d1617ac5ed8199025a07740a18136802700240088039004e01fc6148013137a053c187803316d2049c0178b550e920152009c0150262277c03f80090122004c0088039094a27944ec8c29024e00f401c875f0262277c252804713ca07f2023c2090392048c35a80d2807b2da40178b5504120a6c077823d049e042c3638051017e037c08d4031802201fc09889df094a279461489d7035a13bc104814701f61a2a00ec01100fe30a42e185cf16aa2da4093802e802b00e409889df094a05dc10880eb0246278a009c03900fe04c44ef84a5050e08240b780ee802301ac09889df004e01fc026808f002e27840098039008e194c00284a50012014c2ef8031100617ac18684cd02ea0044013801313c200e402386530bd601fc09889df094a023c401830d02ea014c26685df0012007400b8015007a27941f5813113be1294057403d810a053c1ba88a1095607440248111037200f2008c0110c5e26f40a7837500c900c601389e5001227840098039008e194c02985df00d604c44ef804d00d212941ed89bd006200441f580ae807b05640ad803c806327944ec819e80230044018406b809a27840098039008e194c09889df13ca0d0c004805300d620140348039008e002409889df009a167c126837f049101ae0b5817500620f72008c13113be12944f28011021d0136002806b1b82009c6c0813118d2044c03f8c2917e227944ec819317b606940c7812f05e617146838d45014e190c10c8169008633cc28980ab042e03fc02640699ab201346e0813101b201fc614811317e222d45b480cb014e0bcc32181bd0366341c6a28c690b8a1bd44f080470652374c679809a80ab009c44f8039137a053c1878116809b2794098804d13bd011e4ec813113c6277c4f2819d008d01361ee80478292078a018c13113be087c039401393ca27644eb8192800b31a44ec813113be00144f283450686018a002c0470b9e22d409889df0012024401c85a113b2277402b803113ae129402685db00d201544f18075004e011c2e78009007227644ee80570262277c03f8091094a176c4f088b50062275c034805513c6014c32980b5009a0ebc010801f01b233cc0f9815f128227946838bdb034a006c04c80d71a8a37040898bf1185236042f5887502ea06342988103056e07641b6807d1ab201e404a8157000a02c40c080430026024c08c818f02ce085a05ac8b507b6200c09f40758a4e0c2c03a836d06f20932034c0390ebe009c2e789bd02820c3c443405593ca0f7c09889df094a27642b481230c5e06040b240318012279403f813113be02442528055068a0d0c018405593b2277402b80090262277c2528055061601d41b68079018d01560048039008e009c09889df00fe024425285db116a0a0c4f2831f0169011e004813113be279402a80471ba6070c1a1810c808f341c098802700fe3564614811317e22da406580a70d320424010801b0132278400f869701ae35146e08d8108d60014021848d020e00fc32b821709ee1b2c679864a807304c44ef80090122082425289e513b2067c0ce821f028e01a425a81611806301407c8047039e07340fa853b009a0da401c806a82c301fc09889e513b2036408980e318d21a640de81b303262f6c0d289e102c2278c1948dd31a0e35646a28dc117e230a40c781550dea33cc04d40398072096a0b0c13113be27940e18343068a0432098c9dd13b2279404340d381d6278a055cd5901a502260ff80aa804b275c044856b01e2009208cc3df01fd03ae08c89e081a703ac06984f68233194c09840ab83de1244055810681eb001407a80990356115c2e240fb847a30fa04dc0271b02144c0ed80fb01a60582013c9e5004e277c08c89dc804f27640cd802713ad00c604d803082cf029c0f84111844628d411640b584121fb405a816713bd03fe6e989e313c23704194811081c3038407f83cf044905a66a28d5901e9055661f820080cb019425541518e1e0d8c04ac09503f104060f5810113e504f64ee830302f504a6016860303450446246813d020d043e106810a8007000c0888128820f000c087810681d30a1c2f380e8826706144f3400d874e0032041c1330106279a08cc119001102360468154825f029c08481e08007000c0a840d997e2276401680d882272fc44ec802d1852044a001c17f000604ba0b0c00302c103ee00180fa80d3000c034410f8006043a088c0030221054e22389e6819f033c4f3414b8406279a036c06d13cd051e00181468277061c4f341238006048a020c04113cd04ce33089e68257)) (q (ReplayFast.packedGroup 5 0xc02a808d00ba009c032808300a6277c039803d070e177c18685cb13ba015c0268151067602ec006400393ca00644ee89e300060e1c016800b13ca064a005c9d713ca001c6a289e1000a005c34b8cf300b630fc61482f303422da407680fd01c611745ed8183034e35640b88dd50076370414d80330026341c32580150012341c093802d1852008406b82dd00ee026407086cb0036360402184f7005e004410b808b0cae002a00dc00f008e01e200ac33b00da096c015800f0096027c0ce8015007a177c1f78175009a05ec018401993be2774043400d8452062414381b48007277400489e1000a2794009805b006600b4034803b13c6006400f8697004202646ac8dd51b8230fc61482f3034233cc5b480ed01fa038c22e80030012015c02d89e302e227944f0803b00d20a6c019801301e200344f189e5013e006c11d807a8037002402d817113ca278401d802d00d20a6c01980130d16096411480d5050e00bc00881b502d60004086400d832a1774128822f0796013406a821b0186170c2e8872b00221c74186800d01ca028c09484ed0815000e301831913ae2f6c003818301ee31a46a281a709de055407a81ab09ee07b42468003013e08ec03d400380122784002801f0d2e37546e0829b032a360410b8657007e000a00cc00902e20a6c016833b017601b412d82290312003c04f8287036a00f40008062802f002402b829b002602740228060801705140384005806600244f2819d03fa002c4ee819b13ae001c4ef83a7060a030401a804f13c201a400988b5003600244ee800b018222d44f089e50076066c4eb800713be067c0ce822103fa0e9c4a08305006a020402780690032005c009802700ca020c029805d00be00bc01e8387003a0c342988025111e07640ae807d000a0af43b2839501d21cca002c0050201006e4f181710036008c1ca80370189008e0118029050e00e40eb401b809201aa005c08113ba013c683823501f2006400b805b187e00b461482f3034233cc00989e51b0201445b480ed1ab203f401980e308ba057c63486990c96038400d809113ae2f6c00381c51a8a05540a681fd033a010404781e91ba6072c005409193ca064a00dc009002601444ee804d0ba627840198019003602f44f280630002177c01e805d001e045403d408182420022035c06b0101023e00489e505aa04f42f2405b80b62782018c171053600c4105825b013e06740b14089801200b405d81d300d900e60c5803880c301342ee400b892e351409286810016018406d8088811b0014123408b800a04ca042c00501cd020e00280c880ff0014041405f800a017a03cc00502a5) (q (ReplayFast.packedGroup 2 0x173c019800500260e1c0008009070e000c02889e50336275c00389df074e0c1401d802d00d20014052805900160cec03f838f00dd000600089e5000601dc0284001801a00f400080b8801f02144f1817100ee0a6c033828f00e90036044800e801700340044003801200cc002802d002627944f080690076) (ReplayFast.packedGroup 1 0x27644f089dd13ca000c028805b007622d40198005001e279400180510336275c00389df0076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088060000800400000000000000040100040100004a0080080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088060000800400000000000000040100040100004a0080080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088060000800400000000000000040100040100004a0080080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 43, 53, 55, 58, 76, 86, 100, 110, 174, 187, 205, 206, 215, 219, 234] 0x400088060000800400000000000000040100040100004a0080080000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

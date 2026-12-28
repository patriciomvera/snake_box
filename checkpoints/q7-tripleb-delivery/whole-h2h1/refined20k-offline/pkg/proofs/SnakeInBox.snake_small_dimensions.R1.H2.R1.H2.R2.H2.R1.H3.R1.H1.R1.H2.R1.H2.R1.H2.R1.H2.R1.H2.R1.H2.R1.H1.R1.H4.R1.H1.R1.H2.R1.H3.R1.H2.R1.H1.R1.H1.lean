import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1b434865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x14620c11803)) (.fork (leaf 0x13225c4a889) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1e61dc39863) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xc758730c)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x114621440))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xe35bf37c)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21a433865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xfa1d432855) (leaf 0x13be70280))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xd65a5348)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1bc3584f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11b806)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x10ea1b)) (.fork (leaf 0x19a2b44888d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xf05d9256)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 10 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x103e00260))) (.fork (.fork (leaf 0x720d412815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14e29451883) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xcf597242)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e63ac71863)) (.fork (leaf 0xe21b43284d) (leaf 0x1378be))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc728e3)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14624c41803) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1298a2)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1d21a432849) (leaf 0x1348b8))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xea1cc32863)) (.fork (leaf 0x1762b45588b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021e43b869) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdcdb2362)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021c436831) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x5602c)) (.fork (leaf 0x12e25449883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf85e925a)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1ca1d432845) (leaf 0x1308b0))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xda1341680d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1e61ec39833) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xcb58f240)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e63ac738e3)) (.fork (leaf 0xe21b43582d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x10e1b1) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2022043c861) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe65c5250)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21a433829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xa213c2684b)) (.fork (leaf 0x1d22a453889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x114a27)) (.fork (leaf 0xfe1dc39867) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12581a)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1de39c53867)) (.fork (leaf 0x1de1bc2782f) (leaf 0x125643484))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023fc60881)) (.fork (leaf 0x10d18f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xf45e1258)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b235464859)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xea1941a825)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfa1d439855) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd2d9e33a)) (leaf 0x10d1bf)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3b472865)) (.fork (leaf 0xe21bc3584f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb355f2bc)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1922a444809) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xecdd2254)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1d61b43584b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfe1ec3986b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe05b924c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23a473869)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc3d802fe)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xfbdf025c)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 9 7 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xd219422825) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x15222414809)) (.fork (leaf 0x17627c4d893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d638c6586b)) (.fork (leaf 0xf61cc31853) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x120890)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x115623444))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e22c456891) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb215429815) (leaf 0xe45c1380)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xe21a433849) (leaf 0x133836))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xba15426845)) (.fork (leaf 0x1111a7) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ea1d432835) (leaf 0x13de74282))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xd85a9248)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13a844))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb956b236)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19e2444788b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xf25dd256)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 18 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b235c64859)) (.fork (leaf 0x1ce1dc37867) (leaf 0x105603262))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x14227c1081f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xf21d439865) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd159b244)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1da3a4728c5)) (.fork (leaf 0xda1942682d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb155b2b4)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15224444809) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xeadce252)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1d61b435863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023c440871)) (.fork (leaf 0x1d62ec558a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1021e434839) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdedb624c)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61dc3a873) (leaf 0x13c848))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11e88c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x6704e)) (.fork (leaf 0x1aa25449815) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12e8ac)) (leaf 0x1ea3746a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x420740c815)) (.fork (leaf 0x17e27c4d81f) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1e61cc29833) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xcd593242)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x118629450))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1be36c678cb)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x20220430841) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe75c738c)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d21c434865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d22c454889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ee1dc33837) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdbdb035e)) (leaf 0x3883906a0cc19031442044)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021c43786d) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x107147) (leaf 0x11d80a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x85)) (.fork (leaf 0x14224447889) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12d82a)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 12 4 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be3746d89b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10960b264))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ea1d439865) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xd4da2246)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1bc35867) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb5563234)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x112a23)) (.fork (leaf 0x15623c45883) (leaf 0x14785e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xee5d53a8)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2023846f8d9)) (.fork (leaf 0xf61bc3582b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021f43d86d) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe25bd24e)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de3b47586b)) (.fork (leaf 0xf61dc39853) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11f88e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14b866))) (.fork (.fork (leaf 0xd219431845) (leaf 0xfcdf23e2)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 21 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xda1a432825) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x12222408809)) (.fork (leaf 0x1b22e44c889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1e61dc39853) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xc8589310)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce394718a3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1822c456891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x148689288))) (.fork (.fork (leaf 0x10c153) (leaf 0xe3dc037e)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xd219c32829) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2dc53827) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1de3ac7386f)) (.fork (leaf 0xea1942a835) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x124898)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de39c71867)) (.fork (leaf 0x1de1bc3584f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb8569236)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023f47a8ed)) (.fork (leaf 0x10e18d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x10815f) (leaf 0xf15db256)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 18 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c23646b859)) (.fork (leaf 0xee1a433847) (leaf 0x131832))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c629c51883) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x122894)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da39471865)) (.fork (leaf 0xfa1b43284d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc738e3)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x18628c41803) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe9dcc252)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf61bc3686b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xf61cc35863)) (.fork (leaf 0x1762b45582b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1021e43b839) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc214427811) (leaf 0xdd5b3364)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021c434831) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc157b2f4)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x5b036)) (.fork (leaf 0x1aa2644a893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf95eb25a)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1e61cc31853) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x121812)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d639c718a3)) (.fork (leaf 0xda1ac3284d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ba36c668cb)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x20220438861) (leaf 0x14585a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe6dc6250)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21a432849) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722a452889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023c4778ed)) (.fork (leaf 0xee1cc33837) (leaf 0x142854))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdb5af24a)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ce31c53867)) (.fork (leaf 0x10716f) (leaf 0x126645274))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xbd5732e4)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x20238460881)) (.fork (leaf 0x11518f) (leaf 0x149862))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf55e3258)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xde19c17827)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da394668ad)) (.fork (leaf 0xea1cc32855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x123896)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea39462865)) (.fork (leaf 0xe21bc3384f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb4561234)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x13623445883) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xeddd4254)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x116a2b)) (.fork (leaf 0x1d61bc35863) (leaf 0x13583a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x10317b) (leaf 0x145683504))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe0dba24c)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d239c54869)) (.fork (leaf 0x1e61d439853) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc4d82302)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfc5f13e0)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1ca1a432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d88b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d632c5586b)) (.fork (leaf 0xf61cc29833) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xba14426845) (leaf 0xca58d240)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e6394718c3)) (.fork (leaf 0xe21b435865) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1be35c678c7)) (.fork (leaf 0x1e22c456831) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23d4728b5)) (.fork (leaf 0x2022043e879) (leaf 0x14968b288))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1288a0)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d21c434867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xea1942a845)) (.fork (leaf 0x1622a453889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1101ef)) (.fork (leaf 0xf21dc39837) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd95ab248)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de39c638a7)) (.fork (leaf 0x1de1bc3382f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xba56d236)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023fc778bf)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12c8a8)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f23646b859)) (.fork (leaf 0x1ce1dc33827) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xda19416825)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3ac668ad)) (.fork (leaf 0xf21d439835) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd1d9c336)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x138840))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb255d2b8)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15226444809) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12a824)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf61b43582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x144681286))) (.fork (.fork (leaf 0xe214426849) (leaf 0xdf5b736c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc357f23c)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x73066)) (.fork (leaf 0x1ae2644b893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfb5ef25c)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0xba1540e815)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xce595242)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e63ac718c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1d239c728e3)) (.fork (leaf 0x1762d459893) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14622c41803) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe7dc838e)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21a432829) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xd219c32863)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023c4748b1)) (.fork (leaf 0x10a177) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdc5b1360)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021c436869) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x87)) (.fork (leaf 0x1a224447889) (leaf 0x159eac556))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf75e725a)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 12 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 20 3 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be36c6589b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e23bc758e7)) (.fork (leaf 0xf21d432835) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xd5da4246)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d239c718a7)) (.fork (leaf 0xde1ac3382f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb6565234)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023e4748d9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12b826)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d61bc3584b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x146685508))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe2dbe37a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc6d8623e)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x11620c05803)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xea19431845) (leaf 0x12f8ae)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be3646b8c7)) (.fork (leaf 0xda1a432845) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x18620c21803)) (.fork (leaf 0x1b22644b889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1de3ac6586b)) (.fork (leaf 0xee1cc29833) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xba13425845) (leaf 0xc7d8830e)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61ac2582b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1622b454831) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x147e88288))) (.fork (.fork (leaf 0x108153) (leaf 0xe3dc024e)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xd219c32849) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1722d41c835)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1de3ac738cf)) (.fork (leaf 0xfa1d42a835) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x124818)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d239c638a7)) (.fork (leaf 0xde1ac2782f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xb7d68236)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x110a1f)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x10415f) (leaf 0xf0dda256)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(inc h 18 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c23646b899)) (.fork (leaf 0x1ce1bc34867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c629451883) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x122814)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d239471865)) (.fork (leaf 0xe21b42682d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3ac738e3)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x18624c41803) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe95cb252)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1d21a432829) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xee1cc33863)) (.fork (leaf 0x1d62ec568ab) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1021e43b859) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdd5b324a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021c434851) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc0d7a2f2)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x5702e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf8dea25a)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ca19422825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xe618c29833) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xcbd9031e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d639c718c3)) (.fork (leaf 0xfa1b435865) (leaf 0x11762744c))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1a233c668cb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2022043c841) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe65c5388)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d21e434867) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622a452889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1161ef)) (.fork (leaf 0xfe1dc39837) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12589a)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ee39c53867)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x125e44274))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0xbcd722e2)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023e460881)) (.fork (leaf 0x11018f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf4de2258)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b23544c859)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1d439835) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x123816)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da39462865)) (.fork (leaf 0xe21bc3582f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11a804)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee39c6b877)) (.fork (leaf 0x11e23445883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xed5d3254)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d61b43582b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe05b9370)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61d439863) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc4581300)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x610a212422843084)) (.fork (leaf 0x16e27c4b893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfbdf03de)) (leaf 0x1ba3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 10 0 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1ca1a432845) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x19222424809)) (.fork (leaf 0x1b627c4d893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d638c5586b)) (.fork (leaf 0x1e61ec39863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc9d8c240)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1622b448831) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x2022043f879) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x128820)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21a433829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xda19426845)) (.fork (leaf 0x1131a7) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0xf21dc39867) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd8daa248)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3bc73867)) (.fork (leaf 0xde19c2782f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb9d6c236)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19e27c4888f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x12c828)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f23646b899)) (.fork (leaf 0x1ce1dc33847) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2a4528a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xf21d439855) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd1d9c244)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1da3a472865)) (.fork (leaf 0x1da1b43284d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb1d5c2b6)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x19224444809) (leaf 0x1468dc))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xeb5cf252)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61b43584b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023e440879)) (.fork (leaf 0x1d62ec5588b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e638c59873)) (.fork (leaf 0x1021e42c839) (leaf 0x143856))) (.fork (.fork (leaf 0xc214426849) (leaf 0xdf5b724c)) (leaf 0x19e31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d239c728a9)) (.fork (leaf 0xee1d439853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x6a054)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfadee25c)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x390360680ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xcdd94242)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e639c718a3)) (.fork (leaf 0xfa1b43582d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1762d4598a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x12622c41803) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe7dc8250)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21a432849) (leaf 0x10e615266))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x20238440861)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023c4768d1)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdc5b124a)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021c437831) (leaf 0x13b846))) (.fork (.fork (leaf 0x10c147) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x7)) (.fork (leaf 0x16224447889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12d8aa)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 12 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x10e1ed)) (.fork (leaf 0xea1cc2a835) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd55a3246)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d239c718c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x139842))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb5d64234)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19623c45883) (leaf 0x1478de))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xeedd63aa)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023846e8d9)) (.fork (leaf 0x1d61ec3786b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021f43d83d) (leaf 0x146685286))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe2dbe24e)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1da3ac7186b)) (.fork (leaf 0xf61dc39833) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xc658523e)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xd219431825) (leaf 0x12f82e)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 10 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be3646b897)) (.fork (leaf 0xea1a432845) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1322240c809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d638c658ab)) (.fork (leaf 0x1e61dc39833) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x120810)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822c456831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1021fc3b85f) (leaf 0x148689510))) (.fork (.fork (leaf 0xb215429845) (leaf 0xe45c124e)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d21a433865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x20230440841)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ea1d432855) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xd7da8248)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce38c63867)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb8d6a236)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2023f47a8dd)) (.fork (leaf 0x10f18d) (leaf 0x148860))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf1ddc256)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 18 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ce1a433847) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x13e26c0f81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd0d9a244)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ca38c62865)) (.fork (leaf 0xfa1b43282d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb0d5a2b2)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13224444809) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xea5cd252)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x110619430))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d239434865)) (.fork (leaf 0x1d62b45588b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1021e434859) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12689c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11e80c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5d03a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12e82c)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xea0d419815) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e61cc31833) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x121892)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d639c71863)) (.fork (leaf 0xda1ac3282d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac668cb)) (.fork (leaf 0x16e2d459893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x20220438841) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe75c7250)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21a432829) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d22a452889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdbdb024a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x108a0f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xbdd742e6)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x5)) (.fork (leaf 0x12223c46889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf5de4258)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1141d9)) (.fork (leaf 0x398370680ce18823026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xea1cc32835) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd45a1246)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca31452865)) (.fork (leaf 0xe21bc3382f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb4d62234)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13623c45883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xee5d5254)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2023846f8dd)) (.fork (leaf 0xf61bc3584b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x104a07) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12789e)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1e61d439833) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x11f80e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xfcdf225c)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 21 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ca1b432825) (leaf 0x130830))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1e61ec39853) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xcad8e240)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21b43584d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de39c678c7)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2022043c871) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe5dc4250)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21a433849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xde19c27847)) (.fork (leaf 0x1722a453889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1121ef)) (.fork (leaf 0xf21dc33837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd9dac248)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1de39c63867)) (.fork (leaf 0xfe1bc2782f) (leaf 0x125643274))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbbd702de)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xf3de0258)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ce19c23827) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x15a29416825)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfa1d439865) (leaf 0x140850))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd259d338)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d239462865)) (.fork (leaf 0xe21bc35867) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb2d5e2ba)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19226444809) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12a8a4)) (leaf 0x1da374668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfa1ec3986b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdfdb824c)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e23a473869)) (.fork (leaf 0xf61d439853) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc357f2fc)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x79072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfb5ef3dc)) (leaf 0x1ea3746a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 9 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b235c6a899)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xea1541a815)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xced96242)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1da1b43584d) (leaf 0x13783e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1da3ac728e3)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x18622c41803) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x129822)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1d21e434865) (leaf 0x134838))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xda1ac32863)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021e43b875) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdcdb224a)) (leaf 0x1131c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021c436851) (leaf 0x128649276))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbfd782ee)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x4e01c)) (.fork (leaf 0x16224446889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf7de825a)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 12 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe21a433865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x720dc1a833)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf21d42a835) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xd5da4346)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1de1bc35867) (leaf 0x12163b272))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb6d66234)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2b44688b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x12b8a6)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d639c728e3)) (.fork (leaf 0x1d61ec35863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822c4568a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021fc3d877) (leaf 0x144858))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0xe35bf24e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1de3ac718ab)) (.fork (leaf 0xee1cc31853) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc758723e)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x12620c09803)) (.fork (leaf 0x110197) (leaf 0x160eba296))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xfe5f525e)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 22 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27942fd80a687930bd41788240878b105c20f80b7088609121a4c2f90691083e406820f10210f0e4f289a90da90f0612686a30c5e189a1d5c9ef0d4626144b743a58cfe1a141b543a1849a18bc32f8626871b1db4406438b90262a44408438983aa278a1c3c98513120e521c2c8991136090a1bfc9a513dd0dd6409881115220dc44f683d70a4d0dce42d886313f50dc64db89e486d7206c1b5436d90a621344fd4217842e1fec1b5c81f048d0d2617b8240868f046c1a2c11d04890d0e4d489e4842f27ac3fb82170ff50cfe1be837b04810cf61df884486770d641af824486733a3474e42998532331a19bc29919890c7e14c8cc2860f0a646604301853232fa07cc0f917ad0bee07c8bd485df03e45e942ed81f22f42175c0f9179d096e12d8bc885d3096c5e342e784b62f12172c25b17850b8e12d8bc084bb09745d542e184ba2ea216fc25d174d0b7612e8ba485af09745d142d585362d32169c29b16950b2614d8b48858b0a6c5a342b183422caa145c28b16350ab61458b18851b0a34586429d851a2c2a131cafd053a098c57742ab853a2baa154c9dd0bf90a9e4ec85c2854b276c16a40a793b6029a02ec9db00b90a8e12585e70bc50a7e66d877519b90a6665d800119790a260e889e282eb276c0b98174850b278c02c89e884cb023c0424261913a227c121425f8652011c198425d973e09345d0425b977a2efc0b9c9e302e6279432289ec834b2eb45178bae81f32f2c1288bcc81e303c45bb400b80162e1c5bb81a5001609ac14d8b8701f22cf45a68b5f00162e245b38b70834b2d445138b5281f32ddc5998a231669002e14f80f905362d3c1358b4105322cc41458b21034a097412f826104ca096c0058e9b1d322ac2005c00b157d096e12d8acc84cb0a1456b426184ca2b9212fc26115e9097612e8b04834b0a2458940f9853609ac0d0828b051a2d8c5b28b5116a62d3459e8b3f16662cb458d8b0d01f2098c12f8aed15de2ba456e81a515b503e657e80f915ed0a7e5b38b74853b0a7456c824915b50a7612f8adc85372d0c1278b4484d7068414c8b2e83430a6c14e826b04c6097c57f8b0115f22bb45778ae915ba068456d429d851a2c3a14dc28b16390a6614c828d05122c4214cc28b163d0a36583800316110a2e58a824b162d0a2612e826b16050976130825d15e50986132826115c50996142826515a90a1614282891d323a5c557428980162af2142c25b159509ae12e826315e10976130825d15c10986132826115a50996132826b1d2e3a54556426b80162aea132c25b1591098e12e825f15bd0976130825d15a1098613082631d2a3a4c555426380162ae2130c25b158d097e12e8acf04be09847488e8f154d09860058ab484bf096c561425d84ba097c7498e911551097e0058ab684bb2b1412dc9db1581002e4eb8ab280130024537800a84b30024536800a84af0024535800a84ab0024534800a84a7002452d800a800f0024523800a800b0014505800684a300145048006849f00145038006800700145028006800300045018002849b00045008002849700044ff8002849300044fe8002848f27744ec89f6848b276c4eb89f4848727644ee89f28483275c4ed89f0847f002c4ea8008847b002c4e88008847727340054239938a002a114c9bd001508964dd800a84472574005422192b2002a10fc9570015087643c800a843321dc00542178efa001a10ac77b000d083e3bc800684171d0c00142098e82000a101c73f0005080639b800a83ff196400341fd8caa001a0fbc653000d07ce327800683cb193400341c78c4a000a0dfc621000506ee3028006835f177c00341a58b6a000a0d0c5b30005062e00385b10009062600385ad0009061e00385ab0009061600385a70009060e00185a50001060600185a3000105fe00185a1000105f6001859f000105ee001859d000105e6001859b000105c62c2800882df160c004416d8af600220b4c56b0011059e2b4800882c7159c00441498aca00220a2c5630011050e2b080088283157c004413f89ca002209ec4db001104ee1e8800882730f3c0044137879a0022099c3cb001104c61e48008825b0bbc002412b85da0012094c2eb0009049e174800482330b9c002410b85ca0012084c2e10009041616f800482070b740024101855a000207fc2ab0001037e154800081af0a9400040d385460002068c29f0011033614e800881830a6c00440bf8532002205ec18b000902ee0c480048173061c00240b7830a001205ac183000902ce0c08004816305fc00240af82fa0012052c17b0009028e0bc800481430514000409f8282000204bc13f0001022e09d8000810704e400040818182001203fc0bf000901f605e800480f702ec00240798172001203bc0b7000901d605a800480e302cc002406f81620012036c0af000901ae040800080d301f4000406780f60002032c0770001018e03a800080c301c4002405780de0012024c06d0009011e0358004806301a4002402f80ce0012016c063000900ae0308004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2792327c67b13c10e561ca89ea8c9b00043a2464b84aa257a323c8d913d9191647089ec8c73236c4f6425784ae26fa31bc8d713d918ae46f89ec8afb09642be462781ce277a312c70d13cd188e38489e68c0f093c30346218ffa27aa30dc7f913d50aa61e782a88c330004157460f8ff627aa129c25310f9051e126814687270e4c4f54397872e27aa1ccc39913d50e761ce89ea87a7094c1e9460b84960212070c0e113bd03ae07589de81c7038c4ef40e581ca277a074c0e913bd1816124803283af075c4f14433886627b221dc43b13d910e621c89ec886f10dc4f6418d84a20632273c25509cd074e0e989e2836b06d44f04073800601ca0d8c1b113c106de0db89e0837306e44f0460382e6277432342a1849a189a003c00705410d361a689e88c0319dc4f045fd8ce227822fdc67913c117d633989e08bdb09644e4435586aa27a21a5c34b13d117964b689ee8bc31c3c4f345df92ea27ba2eec97113dd176e4b789ee8a3b14744f745d98496178a2c4c71113cd113e38589e688931c1c4f342df80121622164c449089e27e2146c2df051a2e545c68b8b0246277a146c2c913be2d9c5b5828d16a203245a945d7991a09ec64545d59afe137c6c041b3836627822e9c2fd05fe09022e8c9ef134e1aac2ba45cf8d160daa2e6c83f152a21121f0c3e10481172e48b8a97121d16362c68afa88ab115473045c988aa397a164c2c9170115fe2bf8b2683ab075459b45c5927a245a2e1c231146208d225ac4c7096a27e22dece3b128a38f22ddc159017a08ca2dccd2f06c234c22dbcc5f0dd631822dacd7f104236022d9c26b10ce16c630f810e8b5f0ca4085832a8b5b1e8c42045ab994209ac64f45a98daa27922d3c9df01c6289407045a590aa214417983288b47184438345a18e321c22262c4c513d1167e1988a0f0659167604580830511166e16083948b330b044f541d983b2278a2cbc26b13c6132c02c82888b2b05ac4f1459392fe25ec4fd4591930a26244f582c1082d163e1b68844886b0b042a2841686d3207440c89fa86a30af4221841a85a7277c0758a0f01cd0ac61608535082d0a6e261819309150a4632f8667048509ae14889e284bb0574298425b875220844f541a586a227a20d0c6690cd6090a07cc3dd092a105a078c43513d903be12485bc819734bc1b48d30801706942c780f904b60a2c5dd825d05a60ac400581a104d60a6c5cd8b8b173a2d445b380ef16a22e2c59180cb13bd03be5958b3f01e22d445c580ef166503c65a68b3b16962d845b880f117050ac61588b5b16ce2dba169cb6705a62dc45c2800b1739163e2bd8be4834b2fe45fb858f17ce06945f4458f85162edc17482fb05c315ec5f1428b85c2163c1648b8505160b4c5b9458f97320b245bf8b77172e2e345148b8a85930a2c5b38b6e851b098c5ab428b84c60ac45ae42638592163c2c8828b051a163413145918afe2ca22c7c1d51671163657b805b15f1162e6568007195d161e674800519d5161667b87a319f1160e6dd88671b7114e671884ab1c65115622a8e5d0a72396a22ac45513dd160673e82591cfd0b5674280091d0d0b4e1588b6105aa07541358b3c85630b4c2c0857f056116060ea8b3a8aff2c8c4ef809b164915ee5ec89e70cda2f6a14fc9e919ba336c14f82d113d915e604989de8aef278c0f1804d0711075659983cf166907464f181d1014a0752226c92b12210de6707844d1c210dbe1bc836f048915d64b689ee8ae701b4038822e8adb020403d822e87fb27a419d8245009e0ff22b5c9ef134a22444b645699112222c12145678cea27822b2c66513cd158e198825f083e105c09580b7048909ee390827b13c11586247849913f1157e4f0815503be06e22acc27f01cd016e02d89e28aaf125c1ef84168aab110c22282448aa727a41a88a1506a9153e4f587fb15161ff22a6c33b0655151e3fb89ea8a871c844ef83b30a830264071453f84fe1c2229ece0f11da3842298c22f143608ca295c44502ae1072293c43b146a10d2290c117048e00141a3451f9aaa1f7c6ab451b8d121a144fd45018d0e1a344fd44ff93c627a424d84c308ee0d2c0e88105014a0912275c6a90d4e13963c4824289c71e2442044559cb6397422a898713d513864f387290d561c3226fc82f1052091a26ec78b113a244226dc76d13d9136644a889304850d3e1a789e889ab305461544d38ffe27aa264c81514ee204a260c9e303b628d41c444bf8c62189a25cce4504aa391a25bc3dd0a4912ce12387510ffd12c6432838a895f35446b344ad9b8e094c6e444919cce1242253c6df13c9128e1ee851c85b3135c16c449b93d2130c1a7443d887a39c2248c43d1cdd0e6e1cd89ea88ff239c47289fa83ef278433a81f70ce511f6331891688f727a4261835082ef135c0bb439b873229341cd447793c6130c1c4446984aa11a223ace0f088e3842234c48d087e12bc27344559cb6151c72e443d9cd6095c736442f897627b2215c6b50d66090a212c9e5078626a410786db03e6091a211c1bb048d104e35886af048510460b983cc8817198c48b41db83b6278a152c2a5080f1dd44f643cd879a2792200c41b149a10721ffc9e70cc61c3a10bc21713d50ff64f48353149e0d3a1a9c35313d10fd635589ee87a3095c2b643cf8bf627921e6c6ab07850f2e28f89ee814f) (ReplayFast.packedGroup 6 0x7ce32981f30b511dfe49689108efb27b46fd84750dc2381c70d8766837717c440881bb0ca51d8e22087628ef718a415046e38dc61dea09ac5e7048504be5c68b8b025e04d4122477b8dd227ea3bccd771b19021e043860a8eef36346d0477399920b0c66542cf859e18620d7c5f5035e17ea3b8c921125627ea3b5c29112211da612d8244899b38ec2668e3c8ecf1bdc2c1843d0d220b8424882fa8ec710fc4fc47618dce091a3afcc3d18a51d762f385d88eb717ac40044b393d6085c1b585eb09651d6629d851c8ea7125c14d413f827e27e23a8c49d00860ca22d7c9e10b5e1c440da474f889229fc31247478cc2197412143db87b60f6412043f1914227bc1f8889713d91d160a7874382d6051a3a0c32b14960cba39fc9eb0bce265c344473d8cba12fa344c9eb0eae1a2239dc883110a090a39cc74b0c991cde38c86630e2516260c989e10e3215942c44735894e29f4329473391d223ac12343e18cc6249c48d43df87be0f822a0c9df04f21502398c15b09520b0421a8a5d082902464f5853b01220e52397c2b90c310a0e14186248e5b0fbc1f682408e472784254815b036306c451c81b28e23077c0f182448e1f02641ca470d858212a419445278a4e27b2385c9e10082078c0db470993de260444385da8e0b00e40ce86048e0718242ec4701813227aa37ec88d111e090a37dc7a1107d0ed642a83b513d51be6101820b0c6d1a264f588510a8d1a1e04a86268d0b37a4702467f9bd237fa183cddb1b5e0c1a33ecd851b3119ee6ad8d748cef356c6b746759a6a3522339cd091a3d162e6848d248b0b162c2c2467198ca31ea336cc651901135e26b8c4e8cd730e462746499872315225cc4b918550b5e16b8c068bff2fb4603458185ae3002180cbed18010b9617286891b0d0b9615686871ae10ab615686851ab90ab6156867f1a950ab6156867d1a6d0ab614f867b1a410a7e14f82ad05ca0c04668429f853e342a156c581055a19dc64945818af619d463e457b8a7219cc633453989ae19c462844d789ae19b461d44d7897219ac61644b985d615ec60b42eb85ae0bac60142658496004c19f826485af0b8c16b8bee8493279c0c9819f0b422782019c00f001a092402a83c9006510461e7826b08210966391825910b224dc4ca89c8878f26e4324429d9386253214bc9c30bfd02b614b80ac81570f1c055405f89ae017a131c26316f60a742c08b9285c7098c171853916f9115625c84548d1f1a3c22a46a189721a8237bc68f0d411bd67068e208de7382c71046eb9c1a387a370ce0b1c3d1b7e6f18df68dbb378c6fa46db9b4a0cda36ccd7d1b251b5e6bd8d928dab35f46c846d39af63642368cd511ad11b3e6a98d688d9b34ac6a046cb9a5a3502360cd2d1a851afe1778d148b0f161c68b4299990e0a6235dcc89053119e664486788d6f316c63846b598ba31ca357cc331889002e0058c228d4b002c61042638d4a098c5ac46a596aa2db216ace7505a90bee73982d485d339d473c42e19ce639e2145c28b18150aae1458c0880170a2c0058c0c851b0aac5f8428b8d4a0b8417d82e9051a0a2c5dc46a585562fd2351c2ab17e50b5673b82d4887b39a421e44559cb21152350ce5708a9172672a85c88d23394c2e444b99c5e12e2347ce2d09711636715858c8b0738a42c6457f9c4a15fa19bcdb7066d0c7e6da831e895b36cc25685831b8112b62568dce8d1335b4343cd590d0b351c33fcd330cfb347433dc29f1a0d0bbe66b82ee8b0f336417742ed99aa0bb2173ccd305cd161666782e4853f0c042c28587199a0a7c66f45878b0e33b22c2c58519f50a6664d82988cf3327414c42dd99320b722d5cc9705b90b1664a82c48b17324415643018cee0c042c58c8f0b56328a2c5c58b196119de63c867598c619ce6268671986e19b6614866b982615ee5ff82eb85ae2faa171cb9105390b5e2c0857b05d60b8c5d88b8f05ad15ee2bd8bdc8b032de429ccb5516d1075657481d486732b9c0ea42d586720b542c08e8285ab0b547454339867214e42c08e808a730b5474444b98972390c29c8e38897312e4726458d8b1a390429c8e368b1b12e4725457f8afe38fc29c8e348aff12e47244337866e160c6e24337895a374a18fc31f0b06370a18fc4ad1ba10c1e18385831b7d0c1e2568dcc85df0bbc183829f19cd0c1e2c38cf485df161468142ed85da0bbc14f8ce485df161c67942ed8b0a3402173c2e705da0a7c67142ed8b0e33c2173c58519fd0b9617282e7053e3382173c58719dd0b962c28cfc85330a6417285ab19550b962c58cb885bb0cdc16e85ab19510b762c58cb6858b0c7c16285ab194d0b162c58cb4855b0c1c15685ab19490ab62c58cb285570aac177828d176a0b9a155c57b17c10a7614e82ed05ca0b745d9429d8af62f7a0eac2c503aa15fc156829d05561632333c04513bd19966d58da90cca36a41da8daa8ccb21544f543bf877e27a2290c5f9079e17c429045e98a6e15244b845e3849617a42f14085849602340424599930626244c28599083d16464c18590896f27bc29a84b6897f093425f42af80020adc1ec82ae8cbf248449e89148cb70bcc4f4429384d60a4a151c6130d3a0a8a32cc84114f62122061c24f0185148e29189ee8a4b14944f74431886227b232bc6dd13c9195636c89e48ca71b6c4f246518dae))) (q (ReplayFast.packedGroup 6 0x1932456c03f0fc122862d089ec90f7000c123487793d61d344c084d289b70464094859e805700ac26d476f8582158a2d0c76d0c99136e4f184c313d10e464c189768057125443b856f0ae213c428584fd0a22143c01541618e32054c46b414f8c2e21f4463402b8056196a0a5c76d115904ce4f181d714260762052c14f011709e4116402b8116278409985a113c2065c3c689e70d3e1dbc1c88119058600ac12686170c2a184c4ef8829048609841a3864d029e058426d402b93be00ac052814a805720fc4f483bf13c2065c312802b04d604ec4f1476f93ce1a7c45089e08b43053c116827913bd04ce04589e1058204ca0a5c14f028d04ee02c84fe8057006c4f081970c4a21ec46c89e904d600ac23b413393be03061d987508117279c4ef88df01161c640a988d68117279c0458615049a184c12189df0c22185c33185e104d603044f3808b0c2a184c099819b13c504ce4f386630bc209840998083116e0ac2099c147029604cc4c18873115d04ce099826b13c6013414441338b420912060c0c10dfa1dbc1d988db0f3e1932060c9df02a608bc1168417083a05a40608391023202f41228347027603a40158111022e04cc1e7876313da26941c648df8d56279246ec153082d236e161874d07291ce63c487388edf1db43b789ed0b2a10c2463c9df007e0ecc07448ad8ede10c22d0c119025a107a1b3c3b310dd022e4f3866301161a7c2d0408b918e279c39089df045a02d4052808b06ce04a445683b310d90d9e12288d9119a076209dc3bf13d2013c1a7813b06ce27e238ec83f0df61c7246cc061006222b419583910659231e4f386630c461aac4f2471d8f3e10aa052c0970106279c46b87190e3a20c40dc80a5118d235e13f822c91ab02d41a348d3806200ac0eb48d18e42038401f89de919b279c13587070e9d22b62e683bf13d20d3c454804f1159232e3b6876f0875232601f8244918f020c1228119025a22dc20c48c582be278a461c61710fa03aa45dc277106922de4c189e70d3e225c4bb888113da05ac4f148af93c609ac4f6859510460764218802d115b042412248a993d2069450a83549143065c0a88417130622844bb88969143051c44089ed02d6278a44bc9a913c92256440888d934a25da43ec11d13bd21ee4f0862513c609ac0f181b70106076243cc7190e3a06d243bc09913bd21d60a5815f028d05860b08197028d01be088806f021921ce4d2897690e3269c2f2438785820e1a437c2c1092a0ca205ac22d016a08c2436c2bb066121a608f812113f1219e0a58161028d2186096824490bb278431d89270be9128e4f7853509451e7603e807704550b4616889e88efb1f1c17147678a760e52066c3b5077e212205fc0cd017e0e22146c4cd17fa278c4f08be903ce0a346028c188db713343ce433986721df2347c3390ecd199619c868e8b7b199436d43078b7a1994183457f867215fa256c66509591a8e26686a28b0b1dcc2c2429f899a1dcc0ea829f1a490b9e3b982e68af713340ea857b19010bb63b982ec8d7f1dcc35f42ab899a0aaa423c4cd05190b5e0ea84cd05ad0a2e266828a855b07543b984cd055a35ba26bc4cd03aa135a29cc4cd03aa14e22c0c1d5099a1602421c1d5099a15ec63d44b9899a075425c42eb899a075417542e3899a07541714263899a075413146af80161aba37bc3390ded115619c84548d430ce4350458d867216322c1c3390b051b7e2de86de8dbb16f436e431f8cca0c7a19bc6651b4e0cda41cc5bd1bbd20de2de8de0891b27e43b1848d083920d64ef811d007a03aa418c1b3006206e2417c2450aaa0af420c482981d228343134823897a05ac1444817823209120edc1d31476076a391c9e1008609e4391480980721d02400cc5f04e631823ffc6ab07fd1ff61af803f065d1fee4f580990a8a0e4a3fcc9ef0d5626a42f247078d562792270c9e70d56279c270872914fe1c1a3fbc1d5099a2ff425c47f386561fc61ad835d13f11fb619d82cb06a91fae04c809b0a8d1fa63c787e390a221023f0c9df01ca286c074454193be010c1d985408f0715143c147df93d216e469e47d78b7234e23eac3391c121ed437a86a10b061f3621e869109221f323e9c651150616a23d3c7290d521e9a3e8c3bf06951f2e4928918846b053c11a46a58132277a005c4cd0d4a1f445fd87cf0f96002a3e8c2ab00151f3e0f38be68b7b37541f88dd6899b2eb40ae8bae867316f44f684cd13c507560ea866706711f3673d82d48f970a34145404b897610c201ac04b006a18121dbc3af076e27e23e4c9a7112225da3e3cb8d02462e2a1d0c24309b2190c1d0405580aa00da3e2c88712ed14964d489b70a4900de01b86048f8727bc4d485dc8f8312f424547bf895212ac4f0829112251ef615c87bb859a18621b1c36304891ee624689f88f6b386c70e84751bf2380a3c1c0990f051ece7018e168f5f303c0fa8c108ddf317c3778c608f5b306c3d5cbfd06011ea60b284388f4f17cc2d4426396ce098a3cecbfd0556278c60e8c1f03ce30145f3828c8f3734e43cccd0d1a451a0e6078683182100be313802f01c5079e60781e7182106ee0dd89e481e327b40788a4f08711e5e4f086350d0617ea3cacded1c051e4e04982690b851e1e17082fa8f0b30d461e478382b608b23c0c2910ef51bc662f86f118c1) (q (ReplayFast.packedGroup 6 0x15a424689ec87a7044c08a8a1313c50a5629889de8527123432684d913d905c62b4805f8e9a193202ec50d09de15b403e807910920ed42b9816f045a05b41348271003201741dd89e880bb044c08a83d300b600945098293052a017c3f8805c82df05c40b7811291db279c30b83b501d20ddc2eb8c75100230d45a88b8b17ce2d9c3088b770fee19ac33885850ce6346a1bbc3b51a0a21441908392826f34bc698813706ee27e2475c67d060d23a641b84ad0dbe20e46f988e491cf279c30886170c2a184c4f3879f11be27a412186a70bc2278c1358059022d23966f787d491c726c44f648e18af21434277822d04f2277a46fc79f0341236e4f3844f0c462a244f244e58f1e1392087c72913c6016408748d98c2a184c26c489984861e7c41f48299052277a446c129048921ee1168079046520c64f28c490b6e314c634481393be2d9c3be47b9906e0c7c6d08d8d1aee358c6a787de8eeb00f40f181bc8e1709843cf864c8e03277c021827901c11ac640a881314ee27921e1c9e50bee1ac41e145978bee17622cac5950b2d1bbe1bd82b505e21eea2a6c03906510b2608f812105920d1a22cc61108b1124e24987b888bf31bc6248c5288b321942e64453877e1732223c6ef0de2091a203c45313f10b46168840688470cb4524832a83e707cc3298423101d07ee1c2888c82d320841e8413f93be2144380413b892a04fa04bc1f903f627e2041c0c5018e0902015c1530a22142c27885710ade279c04b89df0056020c09d86130c2a153424a80f9083a0ac415e844708c6116422f89eb048a0d1c4f6803f070a27a40b4833b009e04fc4c2807307621dd4298458f888e11844f6824511e621ea2a6c6ab13c9065e1d889f88107279c04186ab13c9020e24a815301f2107415882bd088e118c4f5824513da23bc47889e313ce066c38589e50e9e1c94395836d0b1e21043d188308057143c27e850b09e200ac04b89df032e153404189e914ce03c22a6c54d13ce2a7410589e4912f363470d8da11c0e0c7c38dc8371be1065e28784f10056277c04b89e70a22142c4f1854d0e8627944f68a9d041505a64bb889682971c6c49885ec8277279c309824d0c2a090c3c4850f09fa142c278802b032e025c0a5889913da111c09d808301e227a209dc9df027605a20a5c64d13d2052c3b6859513d9138e27188410f1e10aa2a6c9810a99231652483988fd327b425e84388f4f1854309824282c327ac15f84c4827725ac4b3802b09e2142c288850f049a279c4f1874313da226409d82430e8e185431187e90e02058209dc9e30336051c0b989e513ce184c3d385cd0e9e0efc13588c5079e176404d847910821e8c4f48831027523161df89e900b222be0868a25021d21de1e7880c8e87066c3a14479876a21441cc41b393ce185423c409782a6025c0cd89e2812f025c2858511036622444f6477581a227e22a9c6ab085f26a44bb414b82961db421741978c2a0934309824313be0b0c262874d02a623620b4c9e1032e09e40b444c593d60e7450e839686cb042c1b28244812f00ac278850f0aa6025c4b084f10a1614444c2898113be054c24a841d0a6202f424384c48aa7277c2a6c9eb076602641cc44c5828e06cc0b989ed0c7218ac4f48775098a0bcc19d8552812f15344f3809688f305f40bc847913cd153644b897689b7016424d4139876a210204bc6ab13c900ae4f3802b0d562792015c9df02a6025c09c802b13d609344f384f10a16144426d85cd0fd221441df824310821e8c2a6874f10ee20c40cd89e290ef279c2a6874f04d627a44f1819b0275136e0a981390a16144426d8877076a210442287a3077e22bc4f4835f13c6013424d48af848a23140a3819b13c521de26d85110a16054c43b819b13c521de0a388c5048a00fc24a813f13d121ce4f1865b027520c613583bf0cb727a44f1805109860d3c03084768a9b27ac4f08197028e153429880af014a09e4418809b13021a222a6c9eb10a226142a644db89fa142c278802b02a627ac08c8109025a03e44c084db08ca10ec440889712ed136e32d84da8137026c4ef483193c2125c4188817082d153639f85e70a8e125c161841682d3278424e816888f31c643a38622829b1a7c4c28976812f00ac4f5850b09fa14440a6879f012d082e35589a712ed025e3a6817d03021bf4326820b012e11e40a5420b8416020c3b6840d01e227a2105c1470eda16544f641b38b2a051a0b4c0430365053609c802b13d613c4285854d029a226410589ed10820ed442889df092a054c20e8555088a00fc09f89e8829b1e7c09c802b13d613c428584fd0a22210432683b510a2277c24a814d092a020c07c841d023202c4122803f027e27a20a6c9e905e6136c2b1814d0812051c23c814a829b10740a681688a9b054c46c4169919204fe179854c827300ac4f5824d13ce13c430a8613048622bc1c281390106279435589a712ee26043cf88d90eda193209cc4f1005627ac4f38615049a184c12188af070a1444285861710e627a42b7857102721d34410876d10ed04e64ef81530a62051c236841d025a02f41228347009e02f4096824502d2277c01f833b0fc201cc09c813e91b30b0c07c413f81a204fa439c9e70d3e261443948b7809e0452457c50b0a2227b4457816b13c522be0a981470336278a43bc8771076) (ReplayFast.packedGroup 6 0x179e34e85e70e051b6e0c7874485f30be43824265801a0992207c2fd0db5101e0c1840e806f014c01b43ed87da1bba1bcce0f1c220de4203458f88c6163a1f5c3eb0e85076e0ed89e28e9f1d3c4f346978d3618bc32e82a08bff1a8c2ff46878d0e277a246c69709191ee63e989e48f5b1e843cf82428bbf26942ef477d894a12844fc4777930a1772397c9a90bb91cb634f85da8e43056c4f046db87d21eea09bc1371be11b3e6d0831e875727bc44f83aa8407090c10188148d63277c01c80e88d3327bc3d082610bc919f639687ba8c4f189c4f746798e5e0902313c9850d321f0a30bc9a91021175e31982a08b9f05f43b681708b0f26542f6457984c214222acc419083e057425585f48a13261434c842e896b103c12143e387c60f94120448d8bce165a207c17f02f61a541d040c98192277a089c1131426045202ec5bd0db9009602e802502b6278201bc0c7032200da1e8c53d13d90e3e24685b513d50dde0898a15022d08c6036807104610b764ef809305a50a4e6c4821b907236742564025804a279c331816f13c9009628684ef00ee009404989de80fb01ec040823080ef01dc03e8230821f07c40034025804a27a442283bf10821e843cf850d09de08c403889e5004f279c14a874f04d6043a012c05d02b62f9c423815316a60f4c40082dd0a1a309461a86af1a8a13e47318d950a1e394427783b50af2009471180270436198c4f3421b82de2792013c231010201f46248d7f0d6e277c5b380e10c4e1df41bb8c75004e1b6c2ff87ad04360a6419f8c31185e1afc6b58d55188230f44328c5708be314c5bb89e91a36320c63487f70b721b342d58c7f0cd612bc17682c50ce21b4c68882e70b0a16f46938d0d0b1619cc3ef8d390cea353c6a686771ac6357c33e8d771ae60c1c149402593ce198c01243498b2e1f741c5427b981e304434185ce804b15e41da850d09de0e3c1a4850d09de15e41c7856f0ae201740a9827b13ca05bc118807104e209a4012427b89de14342bc827b18ea01740ad8be71892086a1a4c0e102de2792012c3bf10ca27a401283b510a2277c31380c5010612541a487f107a100964f5833f004e009408a43d1856e0cc214ac6a90d4e090a10dc2951aaa1734286883f09f236542878e510f3e0f444f4805d02b6054c4ef87a30af20ed40ae84f909de14342b8856f092a243447e89e7071e086c333840f0bea0adc390833104621e4c13887f087a3388c6bf8b6713be398c6a28d0505ba30d46128b530efa1b6c6188c4118ae211c2ff87ad185e30f422f8c830b560bb468886af10021adc14c86bf18a631a463f82c505ce343469486c1095e1f7c6a78d630daa16f44f485b91a36348c69c8d4d1abe35e46c68da1063e20dc36f83d31ad635cc6c48d9d095a20e46f988e5060e19f433b86750ce61614338866b0fee279425a8b768437277c3a0832901c2102410d827507a21fc2207c667007217d4120806b0ab10a562e6883f0f460ed402e837d06f60a54711815310de090401c89de852b0b745b3829484f7279c040827a871f279c03e827b846209ec46d42e383fe091a16ec5d713cd0a562e68d05186a14346128b5307a60b8c36d8c311882315c42385ff0f5a30bc61e845f190620046298c6918fe0b741768d110d5e1adc33c86bf091a35ac1bd837d107e1e8c1da805d1a8a13e47318d950a1e3944162829505ce355c28f8d0d071e34a44ef86c10d62080c68d87df1a46353c36786d30b7a103c2c286710cd61fdc5bb89e5096b279c394874f0d521a9c3d08242881f34144f48d1b0b7219cc69c86751a9a35846b28d791ae636346c48da11b3a0c7c256883710721b7c6f987d502a637b41208de50072103c194448d9afe0eb46c043d38042007c09789de852b35ac2e68d05108e2d4c4008c351a8a14346128d9505c61b6c2ff87ad186230bc6208c3d18ae117c6298c8318d216ac63f82ed058a34441738d0d1a521ee468d8d950b9a14341bd837d107e1e8c02e84f90a1e394414a85b913d10a566828801186a30944238b5305c617fc3d68c2f187a314c6348c7f058a0b9c6868d231ad6351436d8c311882315c22f8c830b560bb468886af0d6e0a6435f8d290d8212bc36985bd0dbe0ed47318d391a9a357c6b98d891b3a12b441c8df302a60b043ea82411bda379420783290072277a02ec9e70a1a13bc02e88e113c2279443d866302dd0a4e6c68d891b42367418f88e882df279c13d816d889e2a243114137906e01e66bb8777063d0176277850d052a1434277807d0ae6279c308861700ba0efc08981151426278a02ec4ef0a1a15cc03e89e70c22185c1e9850d09de01e4116816d04d215cc03e89e70c22185c0b782710c2618545b38c35100215b447089e51892175c13d88e710920ed4074850909f23094476805d1b2a35fc63a8b5116ee098c36d8c311882315c5f389e11716211c16b87ad185e30f422f8c830b560bb46298c6918fe0b141738d130fee19ac33885851a1e34a41bb858b1a7e1abc35b82990b0e1b046a28d4f0d9e34ec6a68d650daa16f43318e630a1e39446b581371aee19d46c68d611b4235cc18f8d89106e367436f84ad107237cc4f48a15022e09ac2f086a70f4e0a4c3b689ed096a1d8c46542939afe1ac428f86770cfa0c1c4728e23091a1f640b88292891b0e4c161864d09b2)))) (q (q (ReplayFast.packedGroup 6 0x351436844af9a8a12ba16bc95d05ad0ab66a2895d131223ec15644d792ba262426b453992ba262429c458192ba1602421c95d1312210a25cc95d131212e2175c95d05d5098e4ae826289ab262426a46af93121aba005c989001630cc623443d933a10f2248c99d092127166a28d4c9387262461849c1931230ba4dfcd451a9d26f60ad853708411d8626c86430c6d1b96372876082a305440a349bb82b614dc20b47cd933a1a843e647c187e222443e089ec937331ac61a866a936f249c3318910936726244ae858109aa1f3c25c466d8cda0b124d7c8910ba126b652883269277054c49d488d825a02f412247378e521a4c39b405780fe015c44649ab8eae255a4d0c4a9064d2676731865b1cc9266e62c845e89b7136c4f4499984d61892139c273132309bc122498d832a278a4c4cc25184e1ab64f386ad13c9261e20f8a3108350126024824492eb01041af842292e71c6c703454d87661532199c3b3066525c616080f88ce319c42c2413b848a00fc09d496f858214d420f4333807e0cca4b6c67711d525a64ef8095076620a24b3c27913c125964ae8b770f8e0baa4b0c64d0485257e409895d96a203245a9465990a219624adc7bb1a4d1e463c587910485256634d869d048509a619d82690fe1255e4f5885109a5255633482a092a70af41a88a31083d254612282bf07890dbe697836f1a6125361628c6918fd1fae4ef87e101d60ed43f5478f82a2105a03dc39500f60e72162c8fb0589161647d85848b5723ec2d546bb91f61aea14cc8fb05310f7e1ef8495091513ae3c784ea9293196c4bb49479a521f7a4a2c88b0bad250e0ac844508391e16636845f0b6e1e120a0c1430282107249dc545045924de25588a507e2105a498c3b51081241e4d885f710192416607868b18210b8e0d782e30bf515f6299857c91ff23ec6fc89ed0c9231a463f82c51a1a348c69c8d4d1abe35cc6c4821b095a381c37a866b0ce2161433986750cee23ac6f78e031c3a160c22a843d0f0e12442e4857f11db385c70c853d1bca19fa1e1c17307850d8e7078e1111ea23b2065cd2f1a62032c1b1488f93022252271c4e30d661e9a327c64f14e217ea3e9c7170e3e27ea3a8c3b510a21d423a1c005048d01de03b82dc8e43036c06e832889eb17ac10b435586d61d942f8838a862f03e424a8313816e107a025c04b13d90a4644784be832f0c5c18981018236024c07040ff93d20cec23d40ef879e1952013c02713c9035e4f48355142a0692013c027135213d428c837b13d6035c06f80ff02020004077819705221aac4f34291935224dc4bb87c5091a23fc48382910e861c820cbc1970d56279a0cbc9770f9227b40cb87a104c217dc2ec89e913c6132c02c834b077e1f4c19e419793d2065c4f1490193d2132c02c834a8fa71f7430b419780b22402077c0ef0c2a279a077c0011352009c2098977113e1e9c4f34027804e13d41bd89eb1302258c4c280010a32259449b850501ae037c07f810113ce184c3d380ef13be065c13a827d13c624140ae825d082e059c255891d13d201641a587d30349241648a89e8832f16ec4f189e9122a01640ae841710f612ac48e81968fa70ef43f8440593be046c16e419786760692077c41f08320574202405b8772065a013c4f506f627ac4c08985000214644b289371276278406f80ff13d2016c0bc85f70bb2178c4ef87ef067a03bc4f3815913be27a429f802700b2278a013c35306b20cec1a38231004d03be4f3853f0459016e1bd89eb13d213d44c08963130a000428c8965126e24ec4f0850501ae037c07f810113ce24143f183b513be14fc02d89e9122a057412e8417083221ec05e84ab123a24c202dc2430f421bec3e9815d080a158c194811b04620114077805b0b661d3a482c841108a1e84121891502ba105c255891d12091f4e20b80f909561f4a48ac915054110162558405092a24743e9843b048624fe32182a08fc71e343f1493b81ae04040ad84a9082d24de49d89e70cc624dc4f0493b9276184c4f3493b8342279a49cc613034124de35581a10bee056c2f1822d04f2277a498c9e3067601640d2491d89a2119c48b491582e6190c4f189ed099610c2390c721082d24161df80df01fe0d2c02c89e2920327a441f83bf0696134426584c313da224448746e98dd2195247dcc8d04fe322a145c28b17fa3012476ce0f0b1e3842268c4d113d11d662a48981073111e642883b508f204641ca419993de0cfc3ac405583320152474c9df0766010c2d3460d81060992304c6090c1a090a473c9191502243a470cd771c0e3634367871a91b71d2432648cb843620e62da8d88846708cc43d80b9067520de04c822c8ecb0dac12387651029208e432883e8fff317c1378c608fe71e7c3d084128fab1ca4224476b924e1daa35ac6b518ae31223e9c7a112211b7e06486228dbb15843f945bd8b7a1b7a19bc3370dbd0b9e19b86dc858b0b1417342ab85563072145c28b183d1b7e41b86de895b20dc6f942ef895a36146cf42ed85da1dcc1778d168f7f0bb468947bb85da3442256c4ad10710c7e6d1831e89a313444f1465b936e279213fc27f13bd13fe32d84fe8cfb005433e4171830205c23a2c9df023a020c0744743892a1efa2e7c1810b9d1c164f585450e1d1c0e3ff89e680ab031c02a46ef8336208a1ecc3d90f79) (q (ReplayFast.packedGroup 6 0x144406486150c26277c4f284c3046e0b0c541861309860164064851109e213f42b7857109c627b454689ed1352214435589df09fa01641a382450222045c00183bf077627f41e7881109ca20341b582d10c52035c2938915008e1d8c4b187ea952b0d1c4a189ec9527040c085834c846f26a442886ab00b2024c08d806f022e0efc1dd89fd079e01c4272880d05a22a444f685270ec6102413a823695230e142848a8f84ba24fa546c165088a03c2545c6ab0dfa29723f5c2750fd5138e4ef86130c2a0e1428484e302b214c405c80af03b5138e42889df0c2603241a382450222045c00183bf13fa0f3c27288510c2618541c289a5071a0e2c271836b0c7f18fc3bd4a838206042c06b4a8181a6090253ec51109e2143c4f286ab02de188c38c89df056e0af44e48a7b0056054c43d4a7b93be020c120808500c602d41a382d294f323540884a778c2213844f243df856e0f7c53ac19b048129ce0ac853094e31a7c38c8a6c94df177455285da94db188c53c85e094d731a42d545cb8342172a2c7c6f11002163a39ac73513c918ae4f688850c8618aa0e5c1cb022125964ef8b6712c929a669e86d094cf19c42db82ee942f0bbc26b85b70ce124de49b890e80770bd401d42e993d2346c2dc8a1685ab0ba416a4a618f1a244a4cac611132919b61a38116865b19b419682c494ab362418f430b8f7e349a182c30b060a169a3adc81f0eb514ce2998a54894f29dc2534a4d9302293252fc6150c261e9c39d874d0b410bee064840485c30b8417d4a5d930210ba418c83113ad296e131830094b334f44e14a579ad619da3eac7d51abd295629688688e93152c3a4462d91161a9c316863d12a9294e18f8336949f37bc7018e1d0b06115417482d513e215fc23a8e16919719ec4654a4d9102082a37cc9ed1362123437c82429493013c0394a479af23632522c2d10a4d290e4cf8256948309343d342ef986a31242c242e591d60bbc17249d390a2255c310ca730c4109a643286111089099e13482670fe126fe4d487c491b712b470384751c361bd44e9460d80260054306470b8f12236a35dc17d03021c2a176c6bb05d90a6614c82ec8d7f1aec35f443d85321afa174c43d05d10b8621e82e08da326fc3684a3f937e35924e1c9bf1ac50aae15589c285170a2c4e145ab990a16aa4e0cc1b1381156630485588be717cc4f340e784fe039a2d1c5a313cd28ee4f483bf00b20d3a0b8c17d02e119f6008867c8baf22142eb4033818e00ca4ccc0c913312476255891c8ddf1bbc4f1488d8d4e2214321873c810302044464a37807a04740f1804d00e528d622d845d068d1e4626c879091eb21a447a89f89467081c046822c8f0f1e1c7084a318a6e1472163c2c70c3128be1a38110908709fc3114089813a02220c7c191031e09022c2c8430b09173e2e781a0939b27347074a2d8d261c4a515cc690cd928a66b58d7285cb12b4172468f8856223a2bdcd6b0d1d0b162bd82c4932b21944ca47918f2217bc1214a2787c626ea506c4d50c91153e42a83b30a9d12c60c484b0892321443c688488373160c24841b7837228340db428d851a27024e2cd3b1389289613585e086731c6c19c45c98ec61722511c3f107ae1cb2510c6130f591f566868a168b9314bc304449188aa15fc21e85c905d2124416a4609883e28b420c45f38c121f522f3c5f30bcd172e26c85ca865b16dc625403b80760cb22d1c7290b45272e0f089ca8d2b12b470345d78d2a175a20dc41b14c2105250fcd0513d2346c2dc867494332fa44f08a0193c62ff40f38a00942f348c5024a1581921122509c8510f1a2102508c8690fc1283e64185aa937b0f5c2aa89bc899b13341804a0b98322702504c913153e243a436c35910d9281e25489bc940b34e44e24a0381260cea500c30109a927fe1028207048127f61df8848939b2734708468f8dc235dc34749f789aa30fa49bc9371225151e45988b10a8d27d626a866a935f26bc4f749f38afe27c62e484909373343c69147d79a7227146af44478fae2712002c8ed000a111a44bcc3f13711a3e44b868e93ab1c6c72889d493bb0b1461f8c7f137331244188c531371276e6b9829293b326044bb49d798fe0b12044c0890c1527567038e1b13a7160c3e647cb90fe1f2a3cdc79b1389274629b815b09520f8c20b49cf895226ea4e6c46108c609124e5c2770369175e32185d69393014c06382f891eb0a1c088464193da190447a8646938f101419d499d927e1e9a019c039006515f613e83b90af9237629b88dc932b21443c6884a931f26544c789fa931322444d2814c8e9314b429146758ce619d22f7c7490b4112c60c2836b0bde12c24aec9df0b3e0b4c09583468e5b27bc4c2872c91ff279c331869f0c451a466fc8def1026380c348414782a6051a348ce1d0d2123ee4f386630c450f8643f83e08f37346c4f48d050b721e6a3ebcd1b13d2343c69187d691db317c1398c6091cb093c12344bf8c8612fa3c3c8ef11e227ea3b0c9ed0ec2090a348c58d0d421a4421e84910f0d204e4f68df91c0623b23b9c691092114be294852f13f113364ae8812860f26746a288fe85cb267447241d59a8a25744c488fb060e1dcc0ea84cd05ca36623fbc98912ba1fda19cc99d06711a3e4ce868e8ceb351433a429f9312257447d829e8af725744c4857a8da3) (ReplayFast.packedGroup 6 0xadc4ef89c91496198c0f581c107760efc15e80590586033441f813b07ba09341b287a713da224c2d0413b84820234136813b08f509c6150873d02ba10720e2c43f08822ab209dc83f0c261854424884d0ade15c429b83dd05a2132440e882109ce0b443098615027628bc21388d9083a25840ae84568277277c271834702760b4c1bb80c304ea09c43b18aad01e2071423444e793da26c446c89610b421a9c3b0893d12820db43e987250bc1115e353864312a905a6243806481b70adc4ef89c913fe0af4525856f0ae214dc1ee830d061e0d7c54d81cf1422169c4d88347031a036c0ac845d0a62175c0b4820287bf1c642f0426d857a292c4ef856f0ae214dc1ee830f1536073c2d38a2f01b507061dd83bf057a292c4ef80590b9a070454c861301ee0d1c27289e502b2138c446841d08ae117455641eb877e0af415b89df0a6e0f7427d84f906e207ac0648083067a173441f824d03360d940a38153076a27940b9815f0276240c3d0816f0df221ea0f5c3bf13be272415e82b707ba016416184c310ea073c0f5824d06ca27944f688a1120e1eb441f88d90c9907ae1ee82b713be0af44e48875039e0efc02c8a4508f5073e186830f0fc1070618e83210fc10636138826d04890526340836880cb130c1ee8a4b091606741ef80470a6e081c28e806900d6148c15e88d300b2277c24c814913be126426183dd1496122c0238537033a0f7c103851d0a460dc4034806b00ca092c33182bd0ea6234c02c82c3077e0ef4555818d07760ef402c854b155a0d7423481c103d619b20c6c9ed031a213442983b5039e14dc1ee8aab13be126429182bd14960c3c5448a110fc2169c3d680db14ee20fa0e7c8a10656205433389e5039e240c3cf87a10ec1073e4f6883f0c2a23644b085a1103a27b414a8643127e1d841d0877b02ba23e44a088d7155d06364f684c314960efc55583bd091606741ef851d00d601941258059067a212430a89030f3e1eb454488a10ec227920a4c8af022a0a3c14381cf038204841a38159029223d43f8845709cd05260a1814903192abe53e836a9513277c15e8a4b061a0c3c3f085a71512036a555c85115552ab643489f9050e0dda554c44b15512aae3c688488e930f9c3a44aa988a223d236dc2050db52a9e3d587cf141514b62968a7707952a9606487a7111a2a6a326c6130f4e1eb432645e3861e198c0b7879f0f421eb42d382950bee178a385c2670e161fc243ac0f7068e28cc120819b040a21d254fc7250bc12a764ef83470fc2199c01f85f5048a024c0734a9b93da277c2b78a650ae20c341878a110fc2152c1a3816508a21fa254cc31110a227f424d4a97911a184c2728a2e952b05943f44a9182ca07b40ed4a8d93621d82545c7ad14be2102544c88d13c929f628d85668ca3194432a8a8913c929de2a589e5145e27b2522c2d101a6203412083cf1467081c0424a1193be0c3c1ae8a10945f223452f499d914220324c8ca730489234e33188d292c709fc07148d390ca2794308883f0b461a9c35487ac91430b440d247eb8e322564311410182020cea32cc4eb0cb115f624e829a893312642be47ab8bfe1eac4e0470b83d2001a023c3dd0cc6011a36ec3850b4118a60e88a2e8a4f214427289fc8263040c517404794ee016426180470262032430a861313be0bcc17c89e50d5626a4545853714960af41ef8207011a15e4284834705a609fc2f0826b02220ddc1df83cf013a203419d82d101ad14260ac8531017a10721b2c19b040a05ac0a341f3868e09140898003079e07cc40d880e846f0f3c168880c8207040c08583568263277c53b8047119a0bcc26189c913ca1aac0b786230e3214dc15e83df1466081c062815900ee01641a38245022200fc19e83b50fc1011e53b82c30a1e144453e80c913be27940988a7d13ca1aac4ef80c90a2213c42878a7700b2130c428804704d6178413f8719046e046c11881130f1a27f211bc02b046e1e8c24185d313fa02340428a93016a104407a824511a603aa11bc4c314ee2a0c4f28047050e09ac4ef80c90a2213f4287856f0ae201640158365005626a442886ab13be184c30a851109e20e1411b83bf13fa139454886430cae1dec139800306a908de30a8613070a1aac4ef84c3069608dc1688a330e1605744ce436593da138c12283650776041c3b18085087603c406981cf0a4d0d9627184c315060a1c02c84db13da0d1c1b281150ec61044078413193920adc52582bd02620224120824d02a61e9c1f5889d0f3e2282098c0c913be2724355851109e213f4287856f0ae200ac120808d010a04c413580f50db904c606489df1392090404283cf011a26a41798059098604c406489df1392090404283cf0c2a184c54589a905e61aac02c84c3070a142453d80db02220efc1c6880d0f4e0b4454880d701fe09b4133413193da138c1a3833b027604441698a3b026209d4314880c8dbb178413f82d28c531d8c52240db84ea0bcc090834701ba036c0ac86dd08ba1072293c0350481138e54689ec846f1aac309861509860e144d382370206277c06482d101a61c2c12087a7033a190c49f80350cae264412e423786220d5a023c85113ca277c30986150192144427884fd0ade15c453b805909862a2c11b80470f4611ac4fe81111526138c54a404794ee15c42b784fd09e2))) (q (q (ReplayFast.packedGroup 6 0x148c3a4870b0aa21ea2218c3dd0a6e14740648059098610341df8aaa881b04341a5806901be01aa1a4c9ff13ca00043d3873d111a05cc4f68577059a140c218427b87ba130c3ed87cd1b2a30d45bb82630d460a2c62083dd0ea62f9c3d58c3d18b2117c4ef8c75141e2d9c3e387f7112e275c3df86af0d6a0bb413f8e51008e06740cd827b0f9a0d240ce805907ba130c4ff89e5081a037c1a583bf15551036023857713da2a5c509434993ca0f744ef819d033606642c487170e3e01642618a131556032454b83bf14760dcc4f6825506b61be213dcd05091e16e424a8d0d0d96167c4a386d106be0d644768793008e277c24a859f06b20d7c4768c3516ee098c351828b18820f743a98be70f5630f462c845f18ea283c5b387c70fee225c4eb87bf1a0a34344a386af0d6a0bb42dc86cb0da2130c24c8d9500b214dc4ff89e5189200046b5866b0b6a1b4c338858b140a28fc6bb8d8d0d9e0cdc13d850301be103444687a706960efc19e875d06921eb2206c9df00b2138c21d833b081a024c1158267077a0d2a13dc35906be23b463a8b770f8e1fdc33586710b6a35ac00085b91a0a39442bb85610c3214944f68df9066a14f444686e117fa346c50f87a71ac21d3c6b9826b1b1222bc10d83cf095a203c703827b0d220ab44754793833235ac6aa8c490b6a1b4c4e1866b1aee19c46c6858b0d9e281419b8d5f1ae6362410d84ad0e1627b46fc853d0dc2381c50f87928fb712542454605818e18123c9c96d0d211c2e29b83dd0a460d6c24c87490aa221a44fc8793050e1c2c19d47cd8b462792397c72f068d1f064ef875d115d1ee63948a2c8e6f184439b47b3868e1f823d4c27513f11dee25786d28eef1aac447448f891e0d742cf44998ade12623aec3bf107d14ce41e8a2e869317dc354834884cf0d641af826689cf05bc4ff862308921c6413588af0dde0904041808d00d20b4c2998a7a832f272416689ff06b60d7402c84c30cc61d7426183e70cc605bc4e482cd13fe0d7c1ad835d00b21aac37c80c5010601ac273819709151d76224875d04d61bbc04188870df11d764e489ff0892297413586f90dde020a397c9ed15521ea237cc4990e9223d42a8828f05bd1a6e29d809907660cfc1cf466d86e2152c40883cf1559188639486208be706040bf86a90be5193602a82408c431aa43a745e38e3218ec2fd4267831a099a2d9c72506d115864f782cf0ac116264c5881d135515de4f7867d0ac10c9619183250b4d0b6640e82d88ac327fc51844fb8fca203a273c867091b0b2c12244698c861a5a22bc7f10ac20cc2023c2f3008d10fe4f7869f130a29ba1c1c09301850e063b18436808f198c023435793de1aac397430f85a220320f6c1ed04890c3634189050ec90b6e028834e85b320641b585c114f909b64f7869f0eed040e05b822a808f277c02389ef13ca1aac15b8103018a020c50a806b0b2a0c32081c103008e27941df89ef13521aac2f2826d113a227c16d4103808e27bc4f289a90d5617744c082d9054a15242f283f1112227b452582bd00b2130c08189430bc20d1c13f81cf05ba0d5c16881f2861b15ac4f642db8f4e20fa16cc04713de27944d486ab0bba26042a485e507e20af452582b70f82066c035826d0ad6227444f89ed0f4e250c31189df01060234498834701cd0a964f789e513521aac2ee861110ca17e430b87db04da212a098ca250219040e081826b026218a4236894281bb037405a426d92121fe20f5c4751c2d07163ae874f079e16ca0e0c613091906ae3e6813b0b1905a60c9857703a20e241a382450356045c03682d282bf219430885cc8283222c50988890f4d04ee4f68dfb08ea1eca080c8650c2229b441f869b0f5902b630880ac81b712cc1b58620815b1a4c394858880d7067453a4065816202ec099404785e60f7402c89df056e272433189ff00d6011c06480830336051c4f2815f02de126c186830f0201011e469806500d60adc4ef89c913fe0f7433182bd0ade15c429b8059008e04ec03582b711a6277c4e489ff09860f745258663057a01942b7857100b213e41b880ad002602340448085079e05a4186830f15360cec06d85a702b205044f28371057a05bc53b8aa5107a0e320b4c3571476291209dc3cb0276023403489e5021a0454135811d068e056426d89df061a0c3c06d8963031a1784349853082770adc4ef89c907ba0904056836511c6279207fc1730511036e1868a10815b0adc4ef89c913fe0af41ee8059098609040cd814702a6036c069853707ba01642618365028e0a940b9815f05b604c41a380ad04d6044c1e780a70f7215ca06dc15f06ae0d1c0e7406b856e277c4e489ff09860f7433182bd0582019429b8059008e0efc0f583cb01b603240358083067a20fc1c0824d06ca0ed41c189e50bc60b6415281a481b727941ee804700ca130c33181eb0a6e0adc4ef89c913fe0f2c1df805901b60f3c03480f70482073c1b289ed1362267206dc3dd02d2234c29b80650ae215bc15b89df139227fc2618a4b0cc607ac0e0804707960eec1df82bd0582016409d879f120624243d0829501fe092c04687ad01b60694168826d038a2a344f6426d84e205cc32187e881ff277c4e489ff07ba0e041208383049a0d940a382d90f4e057c152853f080a03fa09dc3dd11a614dc03285710ade) (ReplayFast.packedGroup 6 0x19f430c82cf13da0cd413d89e5142a1b7c14b826b0e561c9438f88af07120f3c406880f10b620741b487710a0224f4477864a8407085c12041f3838e080c02c84c302d20f74023853701b60aa420b8987016e0d1c088826b0e9e198c0cb827f13ca0d2c16881f305f20a5a0f9c2fb03e50aa623782a885c722bc0898287024204741a38159082e106407e84928553130c1ee80c3092a122a0b4c16909b5080e1df8aaa821f02ec05881dc820b0e9c1cf40fd88ba059c0b1845b068e0e0c12240c38a6e071c02c80db07ba011c261819b0aca080c06180fd0186080c0e3819d0aca14dc02c84c310a215dc26d834b0192037c082840d00d627fc135808d00d21784089827f11a903f624a8317130e167c095833b068e09ec04180df0695030e10180c3077e2aaa061c487008e036c29b83dd062e12542cf833b0126071c4c3812b068e0ef424c826701f205741dd83bf0aca064c061849901920bec13f8275041a17843f8826b02860ddc2918069004e01aa061c53f0e9e15dc41f895d04d60ed42d288fd01fa199c061860102c6043c22b42a1870a24fa101c48704050a5e1b889a913620f2c4f6867d13fd080e02383dd038e159429b805901b60a5c10180c91425080e0e3804707ba080c26d805909860d2c08285650a6e036c10a826b0bc209fc18b89c6852f125418b89870b3e04ac19d8361068e088c33e8619059e27b419a827b01921d3c311826b0e3e1c5c45783cf13ca1494395880d101e216c40e83690ee224f447786410c96146c1b5427b880a09fc0cb422383360674035821793fe020c04442158a6e0f74088834702b2106405d80b103b5080e1df8aaa84031e5c1c441ff87ba09341b2879113d9071e308874f0e5227920e2c89b0541065e02c8a25022105a6082834a81b7198c06d414190a21d3c42085cd04d613941df81c5023613fa06dc0470986050438c86df0bc229b431181b304d6184c4ef805902d2130c0a0871900b2178406d80ff0c46184c0d98569032d05a624a859f124e15a41ac816903fd065e309873d0df21e9a06dc0db0282277c38c86230c2617840d98a6d0dbe15bc2b889970c760f74023819d032611b40cb88a5114e228c37e873b035e17d42fd86670b4a161c10a804702821c6406d8a6d033a0f744ef86230c2606cc0cb873b0336178413588a508da18ec0c985f50cce16942c385fb040227b40d786fd114e016436f89970a6e170c4f2872b04060cfc1ec83cb00d60dc404283cf04460efc29381c7042d088e088811f061d0856247859f06520d6c1d984d306d614dc2e186810429085e32a820f0dc9080e4e981490965065e0cb804701b611b40a089df0b3e0d6c2478193033a1c6453685e10366188c36f856f0ae2265c1ee85370e16170c0ff8933125e22ac459821513ca184c3958725111a28bc29989b106d2080a10ac19b033a27b44f2872b0e4a0da410b8059067e1a6c1e58145042a19b210bc4d30c360db435e8a42842b0efc47a41ff932e18ec38c81af0bea17ec33385a506520ecc0ff874d0eaa1e9c34b81e509ea091a0ffc99711721d6c269881b05c5065e0c981410e3217844cb863b0eae24d412c88b90bf608040c985fb044607fc0d788510eae265c3ad836b05c6085447b89e506e6132206dc9df09860f7413d8141049206cc3098569032e050438c863b09860f7449387530bf6265c3ab88b903fe2144124819b033a06bc023856101b60d240cc4197808e050431d84c307ba249c38c87530bea199c24a8329076606cc0d782a70b8e0a5c2d281970bc209ac12486130192067402c85fb132e14dc2b083490a4614741b8840d077e03343d6869703ca0dac10b88110bd61b1c154427b892a122a0cbc1410e3229b20a0c047098609ec0a0857113be065c02c84e704f6284c30986150ad1139e24784951392167c43f89091112222c1ac89ed0f4e27943ae834b059a139a23fc9ff010629e20cbc5a313c905063e6827b13be065c0a0827a832f011c24a859f10fe2424444888b13da1e9c4f2875d032e240213dc9270e1609ec2b785710f9a016429b8047098618ac399862b04f615bc2b887cd00b214dc1ee8047098609fc38f871713be11fc4ef827f04f615bc2b887cd0a6e21443c6852d0a1a284c4fe82fb0d22136a23fc4951392167c2c4850d13fe170c4f28619059e19f43a7872b066a27b41358289136222bc0b983cf0c7211fc40647338dbe1784311826b0c26277c07f873d0f4e1be43cf84951392167c2e1835904ce18a40b4825d03a2033454e470b9302154c4f246f990a2139439c89fd0d970b441a540ff84d603fa23fc85b08fd1a4619d826714e514b64e4856f0ae20f7402384c310a201645558a1313fa28ec06485c306ba0d6c29688f4861f0dc42b78571098619f42a5806b0fe228cc51d88a9079e0c3a315c48704f5170e28689ff13ca000433e87a7111a27b22c4c59f04ce14c42e18159140515de0cd805909861d3c19e826b086310c41a542e58cee0b92218c40d01be020a13dc56107ba130c2bb87cd04f60f743a980590a6e011c261819d0c461784064861304d6277c1a485230a3a0dc4218848f092a12642cf835908be27b420683bd04ce097429881af0bea0564333833b153a169412780cd15161ccc4f289030c5515de24a848a8ac326044bb834288bf0d6c24c853707ba)) (q (ReplayFast.packedGroup 6 0x37bc70188131c3a06e219ac27f0e3223a44f0432d93d21344142834b062b29441a6431395462442187c9eb118a0e5a17cc6a313c62ff46028aa685c730f44f28c590f090b160368075072d0aa64f0849702b61c440c981b6854b0b041cf415182d6054214bc95f0d463014505889684f7272c4f04259924e244209ac6330269089e29c832c8447312c2c241cd8f0e383a0dbc1b713c1072e0e681ca804b0234012421796ee1f1c2c041ed981e30444f187af03d904361e7861d021907fe4f786ab10e107ce35585e483d3065c38341dd93de26942f241c783ea159a0d5c9df013209e4474414396ce277c5bb87c705dd05066fd8def1c0638740d5410f9bf6236c4f6410192be1a8c6028a0b0602135444b8c35058a312207ec6ad0e9d0026179800881b718443dc40c385e60022045c2cb0699011e2aa82cb08750026004804707e20f544f685d113c9011e00489ef13ca011c44885d0808f277c4f6800913de279435580c301b623340238357135217a44c080df01fa0efc045875c81fb0164261834b059a01a406280830e9e01ac2ca40df82b2111420c40db8012279430a89ef0c2609843fc40c380120a92045c9ef0e3a24242ba402582b6022a004c9df0012009434989e4804b00944f24069822205a41a34025818614dc01280090d5a0f7402384c30d4e1aa403480090d521a9c01283dd10a213ac06d88491082032430a80df09f20efc02c84c314761e440b4831b062a138c3d940df87ba130c24a848a80d312544e484990cc6167c24587ad06be15c42c4826704ea1c840b785310fe203243d3815902a6000419d8241040601a427c811301fa0cd420f8a2f0875036e00486ad0d5614dc1ee851d09d6130c42886a90d4e030c02c80471082149c1a786150f4e00044e4852d03fe0f7429b820303e5030e00480c30e321a7433181008187279429b84c30c22009400486ad07ba011c32c84950932198c245857102de162205fc1530481009600480250d262792012c9e5090e02fc00486a70aca011c01280c30a6e126406d816d0f4e0004035806901921aa435584950b3e0d641af835b091e1ab41ee845f0a461eb44f68a2f130e14240a18215051e2ab206dc059092a066c35684c304fe162414783bd0861030e2b280090c22219441f89e50d4e17cc3d640bf804a011c2b28009017e1a4c4f240bf892a167c05f827f13ca126429b835906be1ab41ee86ab0d4e05b428e87a70ae200041338223132102fe24c8537092a1ab41ee85890ae22794355851c804b009442880090dfe210427589e4804b00940cd815f00b2159400483dd008e130c29b80bf02d20d2c16880df010601ac206806904d60a3c171844f13ca18542758171052902fe1df8aaa804b0024012869313c900960048025017e21441df884909d6279205fc4db13ca0f740cd819d0aca14dc35686ab0d4e05b428e87a70ae215bc00082030d21009642880090dfe210427589e48013277c01287190012032447d40098cc6030c00480250e32071c02c80db07ba011c26180bf0186009438c81c700b2043c1df8aaa821f04c40cb80f503b902fe24a859f09160d641ad835f0ae215bc27781b30c46178418b841f0c2609ac1a3824504b20ddc05f800113ca1d8c1d089ec818714dc06d81c70186011c24a859f06b2159401287190bc209ac1ee831701f2107c1a3833b06ee01b4113895c8187009400484c3038e159438c85e104d6016420683bf1555002601287190012032447d40098012011c24a859f06be0d6426183dd0cc6123c0128719038e016406d80c30012011c24a859f06b20f74331848f004a1c640e3805901b61784135810f06b60d7c1ac849500b20f7426183bd066a18640358215062e14bc0f4821703a5043e08883470a6e0c5a061c48b0ae215bc2f0826b0186050412c83470c320cd40cb40c386b60164294852f155a21a405f833b021e07a4061841a817f01b405f82d284b3272402c84c3028203e410a859d0481085e05880a3083508561a38245013a0dda0f9c3170675077608d84fe8283043c20c80b30187028c0ee40358626105a004c0250e32016400480c90492188c32e81408013030c1ee80db038e14dc0f983cf0012016402384c302d200d407a834702b2043c20c40358186071c02c8111004a1c6413586630bc1002629b802504b21c640e3805901b60f7402384c3032615942f0819704d6047c090834b02d20b441a3825102b200d420b80090ae20b7c24f837105b2203a0f9c059008e130c457828f05c605a2061c3bf155500d60ac8417083211742494025838e036c1ee8047098614dc06181f3042e009401a80c9142500d60f9829700d2085c06181c70a6e016406d83dd008e130c1a5816901be0854135827b0a1a11bc33188dd0a121784120827f006a0aa213dc3dd092a122a012c495062e198c245859f0676046c01280c904f50aa61188244852f085c0e3853700b2036c1ee8047098622bc135828f0e9e03241718168842f07cc061853701b60f7402384c3077e0eec1de8217077e2aaa10bc495062e03e424c89870cc6122c2cf815d09f2143419d835f066a162401289e504ea1fc43b180fd13da0f3c46c89b1122a0e343d341f38186071c29b805901b60f7402384c3042e07cc0648a12842f125418b89c9130e198c46e859f06b20cec1b083470406) (ReplayFast.packedGroup 6 0xd262a282b9069111be01583dd0ea511b6345856688d736041c7876888cb27ac160870487130ad41ca428780a20e220e3c63d0f0104960f181c6800f0a1c092800688bf113c542844886270c4c489445d81fe116e51c81d287470e8c4f74457924e010c4f0443b93d2132c02c83151201103e44389b687d727bc1d1c35715421fe21c8c2d106950abe16682ae86cb279437186930e690cc6331877e85ef198c4f042ad822e04441e783bf1352203212fc431045602e405781da84b7209441689fa828337ec2568e07028108de3a585a0838b19740e2420393d22a0c1ac859e805700ac4f141d5855a23ac0ea81eb8b6a355a023c9ed008e0912073c46b08ca035a072c245057a0f1203fc9df007e04740724063852e275a015c02b13d6018c4f0807e8187050c3388087900207b203fc9e7018627a203dc9f103721a140f5857e80a70adc07c402b8a1e13c44f3856f0ae22994073802b0c2a0324309838513be1bf44f683b3013203cc0a782c1092a0a9420f895100fe0e8c34382750ec500ae4ef8099040601ec01589df0766272403189e10a1e13c44f380530496090415a8395018627a2029c07b0056014c4ef83b301ce13c427e8a65010e01ec4ef83b301ce25ac03189e109e214444f386610366188c13f80b50b4e00fc21d8244810f0e1437e89ed01e60b0424a808712a20bdc01f874480f7277c1d9850f09e201ec03189e113ce030c4f4407b858201ea101c3b30a1e13c41524087892a1dbc198825f110204a41c8405393be080c2e683bf13ce018c4f08237119a014c00a8013001a143c2788511011e020c04389e50d5613844f484c300b2096c124806313c2138428784f1090615941d7816f08fd096e27f862908f216b20fec25b04ba07f422d82728407279c029824b01ce1854130405380c6278428784f113ce014c01582030c2a184c0a9851107d627b41c280e68407277c4f382030b9a233411b83bf08b227a402c88af00ea0c3a101c09513bd014e03189e113ce014c06189e880a7277c278850f00c60d94073896b13ce278422b820308ba27a42e984c300b20ebc02986150c260982029c8cd081e13fc02982b90589117603582b907660e5222bc09913bd0e464f682450aaa2a521b2c06313c2279c1c889eb01ce227c1b24391818627a21b2c9e7077e17343d3889d13ce0efc2e686130a4e039c4f5431790ee045a029c0830482014c314422d84fe1a941164237801227a2101c9e70c22173430f874e81cf039c4d489e48233277c15a82bb010609141a388c681cf039c4f4851113be13c44f3897104060ecc2878099023215b43ac855313c9080e34f8390823300ac4ef809905e60ecc27889710a1e14444f3856f0ae2279435589771302260c1ca8531056a099c4f184db1392130c1df824101ae08dc30640f385820c5a073c15913d2279422b89df01320d94079806313c2143c27889e70d5611741d9839502320d1c07389df068e026413589e300b227242ce82030106231c12240e78e9e032407386630bc1117626189e288b7000c26f445793be02641b2850f09e20c3a21dc43b00b227a221dc129021227a4179847a8863028c05981da881f27a402c88af13bd0d9603189e113ce27a406189e281ef277c1d980390b4d03ce03189e101e6279c4f480c313c503ce15a850f09e2277c1d9870e81d70ae420b408593c6091438880af026501de122833b0596035a031c9df00ee018c27885110056024c052407780ee0bcc4f4407780ee064c4f140778a22018c4ef804309e209e41b2850f010601dc04289df006627a2042c241011a021407580f701e603d427f43af95061314094810901ad0e8604c80a502d10d0e13c88368547278c388824502ca04ca031c06313d109564ef81df0e220d1c0a8c0951051018e4f1815113ce1a7c12a82c100c509564f5898504aa26a44f2425592ee242444e889f0f4e20fa0a8c06313ce05444d28891029a0b044f541698ba619320a8c51100c6277c26183bf10ca01645498a6509fa143c0c983650ade15c4179805502d227b40c9851114ca05420b4c2410106021c388816913ce044c0888411026505a6090872e80c727a4031825513d605a44ef425580c60ed44f483650a1e13c44ef8169072a01ec047802b0ba60154120416985e61d420b1c9450f59018e207884513be21940b4840f0b5a018c420884506ca020c126898313ce1a7c3c687c50f5a0304405816282d3103c2d68845077e21044f489e70d3e278c0c984c300b205a4314826b121a11220b1c2a313d5018e53289e9081e21042d689df09e2125c3c7884506ca143c28884310a22143c1b28a6509e2125c3c7808313d2015412080870c12105c05b89e70d3e15bc2b8834300c62794431885b074224244bb814d0b2627ac262839504aa0ebc0968163048a22ec4fc443180aa020c12089e70d3e183430589eb013626143078909100a25da043c09d010d106e24b878e881f279c30986150d3e106c20783428837299424b89ba881f260c37e8976881b01ec2b143a7930622521d0c9e70e2a1c94312436586ca27ac1d0809913bd0e861b289eb0a1e13c41d082b513d50e861ca83b313bd0e0e4ef8279007a169a1b8c0c913be09e405a883504890d9615b89e706e20d9453289ce86e3143c4f6840f13d10d9652689e48693056c2ab41b99bf2))))) (q (q (q (ReplayFast.packedGroup 6 0x14c01b89e1038e05dc296846482ef277c4f189c91c4600dc4f080c716ce257c3e38b7705f22ff44d9865d0a22146428b84f70d5a37940bb8de513be2724711803717ce27840638b6712be1a8c3e38b7705f226cc32e879b0516310c61f899b141e1a7451f8d1b0b72341400586b5087a1b3436885110a32141c28b84f708ea35ac2928d770db201740dc8de5029a101c6ab8dfb09c6156c17041b9986a037c624855b0cd63634367871b0dd60a946aa8d5f1ae6362410d8ded1c121ed42c1845505aa27c42bf8e170d0a23ac33b8a1f0df2050a0bbc9ed127e101c0ae846518921bf46aa809907660b0415284350d62106400f84a1094a02c42b1405397fa278c35689e711be168c3d687a10f1a31d44ef8d950a321e8c029851902ee1ab429689eb040e19320bbc9ed149a1b72029c053055e27fa029c2610d5a27b449f815d0c86269c6fc8de516ce257c35189df0f8e2ddc17c89b30cba1e6c1458c43187e266c507869d147e346c2dc8d0500161ad421e86cd0da2146428b84f713fe18043918c4900a60adc5f383c10c7e35ac71182cf058e106461a8d770c7219ac36c88f308c6030c02e81770ab6287c6c68d610d9e35cc38d8d891c0e086c37a81b90b1e075237ec9df0f8e2d9c5bb89b3186a1e6c4af86a305160be46218c3f1336283c34e8a3f1a3616e4682800b0d6a10f436686d11abe35e436c805d0de337e44f68d1b1ad616d46c682e10d9e0c1c378880106c51be633880058966241400242a593be00e404c83b3054a03a402b880888cb27ac1d984648dbb27ac1c489fe888b111419d45d5802a1752300c20713fe175615b89d08b7f1754300452393ce0a542d1449980b211da151c1930046007c00d84bd054505f624c89e082f327840be8179126a16fc29146db858212541ea8035078a0cec19946cb81921122363c93d123e246a34ecd1b0d391b0626884bd1411116e22d82888d7b346c4f485b90d991a763df869c8d4b0af4122469d9a4e1f7a1c4c3b307111a6e04180ec8d2f0b8c507469193ca129c39585b28d171db44b0425184a211aa12dc25b1afd1a1e254866313c11a060668828812327ac1be809087df0fbc36d466d8d82346c693440398da312462b430192be0c020dbc403081206da333cc051415198663a8a0e8cbb31d44ee43f987f2383a32cc72b0dc5195e1e08a8e8217015c1a3810b0725191e4d289768c7327b431c8aa30c8d19363d689e9049a192e1f682408c83315c636463d8ad2096222bc92508ad18ae39289fa8acf1c943894177920a159a0bac17702e918961da88448c4326dc44687ac8c131e343e5440b924e102a23ec92708f9155e26884c308f9115e22b84ab0aad0b8668d87bf1a4e1b043ef84af138635dc36c805d0dc23634367871b1c0e386c2c1845505c227c42bf8e171c0637b410d8d890c1235ca30fc9e9059a240230ec5f7101d186e4f180590c1918663d6883e8c1b278c0b584cb0511155e4d6860c85670acc16342db93d20cec26582db0aad183e19d82cb03490cbe1ac832e8c1b12ac22b8328871327ac04c853b0711032e4f48d1b01961b32304cd0d0c11182e3c689250625175e33485d686af0d5c4f7460985d2357a12dc25b1b0117f64bc87d28afb24b42be45f38ee211f226dc3b300861c32245c4950986122a143c9e303c60a1a26cc38509b50e9626c893e82930e940a445ef8ee217122f4c9e309d6198c4f0410f9ad616d46b98d8d1b121b3c10d8337021d0b26164844b08a221a22efc49d05e625d20eec1dd13d9176e4af8a18865f0aec19744e197fa0aac17c8c431336279461f84e11431175653f85fc8ba3279c308874e8b87032441f45ad82a6005c4ff853710f51696010802313d20bcc19d82cb0976035a2c9c3d70ec610722c4c87313d1161644985ee8afb1e342bb404981760122058c9e913c60a3c05845778cc60c4a1efc69307bd15d64f386630b45159e34188e503d9133e04d85d88163278c2678059077a0d3c19d80bb0162074a2b1ca3510d10d5e44383568ac3277c08d89688ab71754001846a86af260c2ed41df8a9214d41ab41bd93ca190c49f86b90cad055e0ef81570379155e3f682448aa7002427589e089b7269426d8a870bc914fe1d983868a67086c297ca571b15117e135845e8a5b26a444389d88a5320fc42480c9076a0542293c1730b51148e4f087470be9147613083308a3700244f0415193be0d1c0a882448a1b09e43c1450193be020c20240df9286292c06f44ff8de22792155c2ab181e0a2c4238be917ce28f460844b993da27944da855a854f277c02282a685b30b644f042718cba09c202fc8df00bd089e1138100838f05fc0e3429789720a5a150c17b0541018e25c80628303060436e44fd8d5629720e2c6b3038908de4418236845b1c6411644f594e2279a277c62113cd13ae179857c8373293c0dc44e789a2252a22fc45f13cd0e463d18390855f0bc415744a793ca129c32b410d84d60432272c3bf0d9505b60b689e689bf29b44f3405585fe0152235c46b1afd136e2ef89ee8967007400c81ec893f008c00f81ec8933010c0d8405f80be068219ccde5067106c60d889e089270c7c6c48d8b0b6a355c33b4389871227aa0f9c1f313dd123e4f386630fd5120e3f589e684a309442ea447f89a2245a23dc9a5102911e64f487a30af9) (q (ReplayFast.packedGroup 6 0x1a3c4f5854113c218844f240139bca03742da8989112e1c8c2d5863f0f76349c69e86d10da60174009872312fa25e42da8de51ad6009c120803718ea2f9c4eb879b147e35dc6c686cf0e36005401c83b30fce02642a188090d6217841b0812304a618ac4f240159aaa357c6b98d89043637b470486f500f623ac33b8a1f13ca050c482835480272794321865705420d540ae8003002635541d982c101320e7c0408418802716d46f28d6b138604dc35987230c7e25dc4be85b50a9209346b586430cae004c1aa830d0006049c6f2803718ea2f9c4eb81430f36287c6af867b0cee20e4475821b0029049e12082b7058e0b3c139869108f5037644886b312ee152433489eb09b6278416083b3049a119404c833f10121ac408589e502b2190c093865681b30d1c06c80dc824f02f420c40ef8cd2060c0bf817b13c618445bb82630d460a2c00587c71122388c0068d6b134a03242e5890f122e34143d18177095616e45b38d1b1b2a0be462186b517fa26cc61f899b0d7e1b340248de501de142c1eb83e31bf231d450787bb1a4e34f4368808d13d635542da898913861b4c61a88971aee01744eb8d8d05c21b3c7078e1107f211842cf835f11da312418340ef91221acc4bb854909561e8c12680ef131216442cc89eb08120ecc2a6833f081903be3d1824d030605fc0bd80ef11221acc4bb8549095619a43d180330072049c168814d02ba06fc138841c829b19a43598891127e2792093c6b312ee15240a687230a1201640ae81bf02fa105c09385e1068e09ac0e7837701ae15cc0e1852e829b24fc4f240ef8482009c15b82af059e1d844f2408d85821532024c18302f61a3c49389eb0a82278200acded1c121492009c189030a0d52006c9e3001a092c30a8385002627ac4f2820b0a9226940a6802513c225f44bc86ab13d200244738941127a144438b872507fd00364f48d95107a257c351828b0c221f1c5bb8b6705f2310c00989eb134a092c30a8385029a30d4171800b0d6a27941058549004a2f9c3fb88970b560bb44f08c49187a355427880c900920f3c2f889e300121ddc6f285b51ad61af425786d300ba346c0a68a330a2a082c2a4802513c21aac00a800d13fe023461a824b1c4615f43d6879f038e341432181c50eca16e43dd815d0006349c46b8d3d138631d41ff8d7713ae09ac378837701be046c4174049849618541c2801313d627941058549134a053401289e112fa1aac00a800d13fe0e341c587a70e8e278c321865700120f3432a86ed0a7e1cac1b44013861e0dd4448808f001a004c19f824b002a2694064861113ca06dc1df8615041614d40de89e9134a279435585351122082c30a8611061e0dd412580c9074e0f7402489890a6a023c0068013067e060416183b3072901260d087a70c860a8402486b901dd06f651989ff01120f3c4f181bd0342198c3b6818113c2203c16187f506e20ea41cb41bd934a279429a88910416185406481bd13d2016426189e50d56224432182a1079a19540ae825d04d60d0c1378069022227842388481068e223409341bd8f4e060416187f507660e520dbc00d00260cfc06481b7079e28ca0dbc24b134a0e340d089e50d560c3c448808f001a004c19f80150f4e082c29a838b0c860a843f386550d7221241da89ff03fa0e62024c9e50d56224433482a1080e06f40ae89e104d6125c1bb89e3082e107408d8193057e01240db430f9122023c0068013067e092c4d280c913d220f43d688df02ee1acc13283b30a6a25dc1e789e5070e0e2c32182a10fce19540fe830e86eb22440068013067e13c400a89a501922794355850f1312191c2a487e7146627fc01283cf06ea278440783bf11ce0b44196450f811e0034009833f0a6a154a012c015001a27fc01244f189e2143c4f0455393d60ecc2cd453f92421712287c50f019228cc1e7802b0cc6224412589a513ca1aac105846512f225f429f8553107a1eb430b8643103216a439585ef06d1154e331865f121e2504288453f93ca1c9438b85e08a230db41b9884889e32244278850f0a222694012869f131227ac047853f12ed0d9639283648a5f01cc12245258dea01ea27ec0bd0a6101ee6f28ded0f6a160c22a807b05a913ee33d883884e3109c31b412784e2049c20b417d84fe0574337817c89eb198c27a44f7808a010c2fa44c793be020c1a380950d61120e6ab867b0a5d0f0634987150acd0e262f586e7103e181a16fc1e713c507564e28d1b0ce5014e02989e482ef014c4f240fd877a131c16f405396ce257c4f3805305f22ff44f186130f1a1e7c3d089df1b2a146428b86ad0f46119439185750cc6120c5bb87c7136619740ea8b6712be279c17c86ad13c6277c391857516ee2ff43e389b30cba016430980fd04d6198c0b785110a2e146423285531c4631241028c751b2a13dc1d986251aaa0efc45783cf0bb205dc15782b713da0b3c4d384fb0f9105de4ff850102ee379437e80df05b507560ea82af056e27b416789a70f9217dc27d859683ab279c4ef87230cc605bc35685750a22145c28c84650aa6388c47d8c49040a31d427b89ff0106140401c81771012150c6f2833b1aaa037c37e41b9871227aa0bbc039110e279c063803713c223ec2a184fd13d5014e3c6879f0f42279c63a89df1b2a146435687a30f5a098446f85a313c6) (ReplayFast.packedGroup 6 0x1e8c1da88408833078c0288072881b05fc61a82e2854b3434152440984861db439c428180860ee414080ec87f7343c2c543f989f6120a1fbcd5f1ac219d46ab88511a090fa64f6843314c610da081c0bd0205067e0cf89e287bf194c009865487b716e44f443c7878e0b3a1e6c24107b6054c21a42f985f20f1e68d8d2287571aac4f243a984f2278419889e6874f1844411417d86b205f21d2c7a1074a1eb21cfc65301fe19421cbc6ad04d61122133c26713822ff418043918a5603921c6c45b13c50e26331872313c50e1e01f8740870b17042364375941a0a84194437194161f3c12e436193ea1f3c1384355879e203a025c3e9059a012a1a1c5e313c10ce612b882b104e091a194cc4913e90c5e20e8a4b08310c3e4f3800d0d561122186c96f006a2182183cc5314d5097612e89c117fa296a16fc26f13ee0b7c5f341b78d5e06da16bc18305ad0be669f89c285c334fc51f42cf9a7e1b42163cd3d147d0abe3df866c855b1efc69442ab8f7619b2152c7bb1a510a8e63585aa854331ac4eb429985563102145c28b18810a5e1458c4280170a2c00542738fee1922138c7f70cd509be3fb8c3e84cf257c2ff426392be1a8a12ec2630bfd094e17986da847f067c2f0423989b227ba11bc3df13cd089e14b8226837b06f44f341e5844207942738603078e253a117c49913c5082e448820a8447221c23e414b9326052a0b9c17313dd03be07789e683ff13d44f341fd8be20e220fdc2a313c5071e00885d4837f003c2d641818f1616120bbcb6702ee279434981bf0e32198c26f417798ea257c351828b05f205dc14c8a0f038e06020e7c789046d06f663a8bfd0556257c17c81770532283c0c081c70c222ff415582f902ee31d427081bc838f2ff44f18b770f8e26ca0e2c9e713c60534682895f05f207145fe845916ee1f1c5b389b2838b2ff4155817703020bb463a8a0e837f2ff4155828d02ee31d414c8a0f0bb606020dbc6b5036d06f65078298836f1a5c14c418d925a1e34488418987e2221c1a84185875622743d3418384c61a8a0c0cc43187e266a0bdcb7704c60be20a6c9e5029a211c145800b02f630d462086b50d7e0b8c4af87aa82ff279462485b70c8105ee0bf89e102f61f1c0a6884705161cdc5bb82630f5605dc62186bf133630fc5b387f682ff0534423828b12be1eac0bb8c430d7e266c5008c3e82fb0af42cf417b829a211c1458c77087a05dc4af87aa829b05344f141778016310c35a4173912207fa0a6c14d17ce2fa40f3895f0d460a2c00582f918861ad435f82e313ca266c61a8c3f09aa2ff439b8b67042d05364af86a30516002c63b843d0d6a0be46214137855630d40058c410d6903e62df89e081bb14e406e40799bca1b5402e8079067103be38c88fe802b193c4f0400d801a277a009c9e304d605cc22e400d802627a4006801501de278c23789e10c2618541c280f9026e22344f24137801a004c4f4801501de278c3098615070a03e4359846f13c2198c09b800d002600ac4f483dd002a03bc4f180a513d614d40ae8970826f0a844f241278c261e9c3d685a081f318543d3868b0c261eb2077c6150f46174c0c08a4081d71e943d8884881b3106c0b4401580260f744f4802b001a005400080d913c5005600983dd13d200ac2f486130c2a0e1416187a7085607ec00a88b501f2057415089e481b30bcc035848a814b1d4c28d4037813214ec01b4013802627a203dc111077e0c5a009c0130e46278a01bc2050149004e01b8663002622445108258806f198c0098891006e12ac5108910806f00dc35589e4806f22440098663006e00544a084d11122198c29f801313c6184400689a5019201ec28b83e507c625dc1e486130f5a1e9c2be844d0eda1aec101808d058600e44f58329131225e428880cd01b21c5c0cb407b8026003403d83c90f4e1db435d82c311b901ee009861113c6134433180590192184c30a87ad0f4e15f40c0876d04060b0c2cf803506760d1c4f282ad04d6178413f82fa80930f9446e40379442243a00ac5490c8d004e4f18891001a03240bd817f049a1acc3348013122212ac00a89e30026224433489110d66191c4bc823901de24f44a08511047e1c8c4f287d30e4a178200ac9eb0a6a00541d38037049a0f2201bc049049a00dc075404993c2147403d808d143a02541f1876e802b27ac1268535079222443348911095609340bf817b009227ac04c807b13c2143401b80150a2e146433c40eb84820f8c075815d127e279206eca67044501ee4f5851d0aa6023419f4015806e09040698a268027004c0bb80ef030605ec4f186111c4600344d280c90a2a20f400a868f08c90056285851511221acc4bb84f31bca0f5c1f18df918ea11945bb82630d460a2c17c8c430f8e2ff45b389b3187e266c507878d0072341400586b50d7e1e8c6ca84d100b235ac2da8989112e275c00a80591c1e38441fc83fb07ee118c45f84610b3e0ca4298834707720c5c1478266802b0b846aa83b30fce0b04152808d01321ff43f0847b0046056425284a1045e063443483bd0721004e0bb87a30c222ddc13186a30516002c07782f918861ad45fe8d1b127a250433486b3049a05fc4f187c71122388c0068d6b134a03242dc878d107a20ec5b389771a0a36544d98549187e266c35f86cd002622440c1817f02f6))) (q (ReplayFast.packedGroup 6 0x924389885b0cb20e7a02fc9e113ca1c6433186930bc227a44f684cb13c2279402c87190cc61a4c2458013126a18ec0d780150f1a052c13587250e562a4405689e10e32198c4f289e900b209ac1ab89ed10ba011403183e7001227ac37784870d2612041d9805e815b11dc10080ff0d1a148405680c081b71c643498402818327ec1b9884f109101a61df8068815b27944cf86e880c701640ce82ff0c09017e04c85a704220662009c9e5015a004c06080130cd202b40ca869306ae017c46f8a21049607042cb89e913d6026c031405f80be004c3318be9108e0a3414b80ad03ce2ff45b3830113ee266c34984811ca216dc7118d05029a36543e380db0b6a070427081a113d2346c0b885b9099601643668d6b05a2312418383150876314c4ad8b77077e29a426b88490da628ac63a8d0d0f36285c69182e107ee35dc08740db815a06ac4f540c193da159c0d589ea80c7144447485950505004e06080db038216d45b38263015a079c5fe8c0514160a5c02f8693090239447118d05029a36543e381411aaa05443d087ad0ad235ac4f48d1b0c6624fc2dc805909961b34624817f095e1b4c63a85a30026283c5bb8be912b6285c0318a59088e080a0a8cb6704c602b40f38bfd180a282c14b80db0282355402f86c113d205fc62480590b721f1c0e085b50d2612047288e231a0a05346ca8c750b46004c5078b7717d20aac50b8063095e343417c852f0daa357c6bc8d8d0d9e16f450f8d6b07f20b92060c9ed0bae02b434980c10f5a28840e08597108627ac04d88e8818327b402f8313124628244a0893d10fe09644f489b10bae02b4349805902a212ac43f80430766030422b82c305760ad40938711108606d4474808f031d05464f58563107e1d741e0845f10ca0cb4457836905a20d520a0c1ab0159036e05681ab13d5030604a8561066a122a009c719036617842b4801302c60962056c05f13c2198c38c86930c4602b430988d90c4102b64f08719124e18ec33181af0686217434981b30c46178415386130e56171c2b4829d08fa245a02fc35713ca34140a680db13da02b44f484c118ea064c62485b704c6079c5fe8c0514160a5c3208a0f055605441ce8693093a0bcc25e866317d225944fb88311a1a0ab41e38b77008609ec485802b1ca215bc2b880590f8e36545b38a170b160ba4170805f03f60164179849d0086064c2ef83ed0ae603044cc860d0105017e4f58d550b6a070402f8d5f0daa287c1688d791ad6116c1fc8677034a363410d831f11d60d6c256814106f21baa0a8cd05029a036c4f680ad13d2130463a8c490b6e098c0f38bfd180a282c14b8641141e0aac0fd8693005639442dc87c71b2a168c5bb8b6709c620c468682ad078e0544179849d0086064c2ef8573091603020a8c9eb1aaa16d40048a5917d21b542978a171abe35e46c686cf0b7a287c6b583f90cee086c47584ad028211d437540c18766054406040ad81b627b44f089e5015a27a433189e1124e154c00489eb07da1a4c38c89c9046e1b7c2ca82410d26278438c85e104d607d2101cd77040502b64f2869313c21c6406d89ed0aca066c056823f04d627a400489eb07da01ac041892703eb278400489eb07660164179863b0e3213dc1a1832f152208541a3835f03e9095636186c51019080e4f58d551abe043a06dc9e905e6130c1b381930086127402c89e50bae036c13f88790ae627ac0e087ad0406297c388883f108221941da85a700da138422f87c081b727a41b389e501b6095402182f3076621ba12ac56713d5036e4f4836713ca175c3498059093a064c17984c301b6122c2bd86930916010c0c982f307660cbc2f0825504d608ba2bdc9eb03821eb41018a5f0eba117c31445738e3209fc1d98335012a16ba2b3c1c109c1158e5108a5e873b1844432890d107d0d9e4f489e1001227ac31d871905e6249c33184f706cd0c36186839c86cb0d944f2430793ca31242db8306830b1cb40c280ee8ab71e9c47d43618f8e2ddc10b83608aa71a4c39485d08a8721642c3452f98ea28142c58b67142d13c6341890509e114961af8a368a3b198c49583128a1714dc28580e48a370cec20c82448a2300cc325450f8a6e037a285c5371285142638a8a9e89f7008c010836e89eb006400d836e89e709ac38143158c22179c46f8315107d0d5e4f7869f06ad13c63a181ec89d727ac102833f0db9139e35680c911f5100e3c6866311f6184c241414b90ae052a0a8c2bb02a1064614b84030cc100ce0c8803289c727dc5fe8580862b27a41df83150fa1138646f85ce89bf010c1d982c109b629444d044c187ce13aa234c4c118a50f7e4f289b10bee1b8c1ef440988d2102226cce510af5123e0d9848e89ab07546af4371980a0dc2253c6e3094d130613787cf13ed12666ab8a58892f2814170448b8192188a241c9250ad224420d3c4e3008d068e0d381a3098112064c189be821b04341ef447d8442139a216c30b08b10be668682f8885310a4216828888f727dc50642f9855a0be20fac1f500e50e764f582c10a6a0e72237c9eb058214d41ca446d8e561c944c74463819223ea230c3b51091117624a84ab0d0e244222dcd6b0b6a35cc6c68d8914a511662dc8a5887ab30d41ba41dd87e20f540ee444d81321d9a21ec669122110ce3d183bf107d107626589e28837) (q (ReplayFast.packedGroup 6 0x1ae02689e50e3213cc4f2804d00c227a44f580130d3e06644f6816b03be016426186ef010601ac1df811100de047413d8555059618a41a3843108e61002035c9eb00c2013434f819913da27a40b580590dde020c38c806b0cc61e34230828c80d7004c4f689e500c227ac0ef825313d101a6006823880cf1a7c0d980ef0c260982030c04d0cc624b40c684dd113e1e9c077404d809a1cdc4f2404d93de004c03983dd13d614d438c89e900b201341d98495058203cc179886d0ede0d1c04a839300ea045c34989e4809b1c644f28693009a09ac33185e0809b27944f4804d077e018402c86930e32118c037406193ca1a4c38c806104d6198c2f0406193d627bc033837d002627944f4805900e6130c0268061077e1a4c1ee85350e3216242e9859d08c611c431482bf082d019e4f286930e32019c13586630bc1019e00989e513d2016403984c3009a01841df89ef07ba27ac29a86930e32118c104801d0c5101864f2869313d2016403984c3029227bc1ee89eb0a6a1c640cf824909161a4c38c823f04d6004c2448473080e236403480350586049a026c9e5009a27a4349866302b901364f286930e32013413586630bc101360268073029227a44f789eb06fa0dec29a806b13de279400983dd045e1734309861513621a4c38c8663125a1e3420388d9096a069c2f088490d8e049c3b6872b04aa213c42b89fb058603ac2648225045203640fb8179067101364f286930e32013413586630bc101360a489e513d2016403984c300ce027c026848700e50136117806113621a4c38c848508c62284026409f80e627bc03389e900b2130c00983dd13d614d404f8073090e019a04fc1d1048a0afc0b0812d021204a420f80e680cf27940a4869313d2016403984c313de27ac29a8719094612dc0f8801b023a027c4f5819b033e122c0cb8377077a019c053806b0ba602ac15c83d90aba13140a284b8813f27943498719022e019c0538289085202a404f817483e3004c4f781f100e508264f581d1048a0afc0b083af025a11c420f41f187ba27ac29a83b3092a0b0418641ef83ea0b520b5c2fd0f7905264f789eb0a6a1c644f286930292025408d89e900b20ecc160811700ea0e4a0aec059023627ac04a89ef0a6a1c6423181170f1a065c03a80cd05820e4a0a4c07313da004c4f589ef0a6a094c4f441258c5e17ea039c0730c22219438c883f0f421e7c4ac88fa80e727ac4f785350e320ecc1608073012a046c1c9807513d2016408b869313c901ce03989e4822f198c2318149022d01ce4f580730afa198c4f78693080e11941be89e9024a12ac189879f1442123a092c9eb00260ecc29a81250ede0ac40a983c8824b0b041f283e307921532074ca210b2e1eb2039c4650cc6388c6ca89eb13de14d438c89e50d26118c4f4807313d21c644f2869308c627ac4f786630a6a24b43c68331024a025408d81970d020efc066883f01d201142fa862f0f4e082426483ad06420e4a092c78d125a27a44f287190d26118c4f589ef13da0f5c3318535024901ce26f83b305822f9c4b28073012a046c0b5407393de27b41eb89eb06fa279434983b3058201cc26f8d051a36355c0bb85b90d9a12bc5bb818317ce097414b817f002627ac16089e50d2627bc6b589ed07ae11d46fd85351bca04d42aa83c509f2152c2a8831709421294255815d10d206bc2fd819704a20eec369877d00ba07c426c8c0f14b227dc139416b85060e4a039c05913da132c1af803f0ffa047403983270792065c0f784a502d60ef41dd8341070109ce183895a824b0164160827306be00fc08e8073032e04941df829c84e727b42658013026a0f1432d8319061228ec139429d8f6e2122147c25d0f9e043a146c9eb012a046c1cd828380ea05241bb427b93da15541a6843702ca091402b816084e70164009884904e61edc1688559088a0692139c01310921edc2ac8555009a052613585e0802b278416c863502920052137c23d13a909b6379823d08ea37e211bcded046d09660bc8246849719fc70c4243895a382211ec71b0dd508de38d8e08843f35e46c7421b9aee1b5a10cc6af0d69085672786f68423393c35042039c9e1dca100ce510ded07ee72886a083eb39443b941dd907e086442041cf877e09ac2d841b58022131a0d6c23d06c906a63458242834f1a4c284419987ba07720c8c44d13d505e61c289e08097012c4f64163829609ca0a8c42d13d1052e133826e811b27b41368a230cb604d203dc08d079901e649687190a85002e72889e50b6e312400586b7052e05fc35f86cd095e01e452c895b0321013608e804d00f505066b588e0826b27b426581a6821f0b5c50540ff83821eb207ec4af0da9038638c88fa81b7279434984a680bf06b40d480e0802727a402f801300b203f43c680ff13da036c0d5805e81b7132c4f5873f01b626345098615090503fe3c689e50d26052c304860b039e134449e8941127206841ef885b107d03f602f89e90986064c02c801301b606ac02f40db8f1a24944f28693029627ac39f89970eae124434489571426216c4318803100a201c30a8171073e15a40d081350dc6246c10f88b881831844394874e815b154414780fc80bf278438c863b0026198c3c681790296279434989e900b2036c261805f10fe175c0e789b108121b1c3d385f70b9a) (ReplayFast.packedGroup 6 0x6740cc81ee835b25cc0d4c19903e9037611380dd1a1e0a7a007c01f001e06d2054c0a913cd069e4f1818306e1069670e8210834738740fd40319c3a00c20cfce1d0b19067670d81fa8333386c01841859bde380a0bfcded0d0905ee68782ac82f3388c4f941779c4608020bace23042905ae711866482c729a410d4161859e086a0aec4af0435052e53486d282930b3c36a41458296266a09dc1d51ac104c65028d60825b09fc3114121825a0482060c0c113cd04b609282de8253104c2964127857a26f2092c28f13c5048e3d180d68143028430d412187aa079c06c411f93de221c2f241178296314a087c1e713c1043614981eb01fd0426445843c81ff19ec29940f39452087a028c9e303c601440eb40ab900202aa077cbfd01d730d45f38c4904e227944f086f905dd027e0ad853710f6027c4e740e78032006c16d40e193d2183c122407780ee27a2037c9e900b210ec037848c81b71fcc34c40d9986a2f9c1338c3d13c2058c175894d100230d41ba894d015713fc27840a98d56168a020c35f00821062036c79d022a01c4036822a813f027c35240a7846602bc0e9409f82b216ec18b409d863a0c8c20b409588360c9a046c5450e6101e619482a280e737bc121406788ea0f42003c00713cd018e1af833280c32ddc3e38162809b080c16a40358fc20b7446440319c46160a00ac00713cd004e3388c4904e1002e3d6876a800f1c8c0038031001227a2003c723000e1cdc4f2400793ca1a4c00380c901c21c8a003c03113d2001c005811b13ca1c8c34987190cc6018c0cb83bf00c1001e4f28693000e03240708722800f00c400589e9002a279431389ed03821a4c3918033002600c42658a2300b2046c38c8663022e065c04e807100da0ef41dd868105021e8c3d6824d04820b3415b81a506ba172413b81e1000d00564f2869313d2002c08d803113c21c643318463032e0efc00a806300c100564f4803113c21c64005811b0026279434984630cc6065c1df84910b7205dc6828b7703062f9c12e829702fe016408b8d6b013a07043138d950042007c3e38e230b6a37944f68d1b009a1b343d087ad0af209345b3814b060e256c53486d300ba0054367877914b235541d981b50c9900566f289ed1bf611d4137400b8062002c4f7843f13d20234292818513c1002e5b38b77030600540f387c7021e0a5c0bf8031001627a402c806702ee346c2dc86cd0026137c6aa84af0a4a27346828d95006a37e44c48e230b6a37945fe821713ee0c1c4ad8a590daa0174370820105aa07d42c18e1b12e61b3c6b5877880cf27944d881c10d261e340c08491142606841df885b10c6032446c87a70626243c363864312521344371810d01b500d601880150026288c4f484a90a4a142a005c72300261c644f48059002a00c44f68a23006a132c6b5866300d2122c5bb81831c4616d42dc84a90a4a04d42aa896f1aaa346c6ca800b09220efc033400b9a0a01ac27684e902f6002a035c4a9072101a613585e080cf12a41c681a3022205941a8834480c71e843cf81c10969018641f8613080e018200ac01513d201644f086630e3200c44f28693038226c4203848b01fe14742bb892100c20efc42d886302621b8c1e786510ca606b4236837306d2095c46088bd11cd018641f88490c2a23643d381a90eda1f64264401593d227b4018801314462784331871913ca1a4c2458015077e065c08e811f024204d42a585510efa142a00ac9e9002627b44f280150b72346c0bb86cd1a0a36546b5803103822ddc0c18be704ba0a5c0bf84751bf61f1c71185b51bca01343d0857916ce052c183895b14d21b4c02e86e104020b540fa85831c3625cc3678779058e1e6c63a8830809b16e468d81770d9a34146ca8d6b006227940e08b770306097414b817f002627b423a8dfb0f8e388c2da8de5107e2d9c30a814b0af20c1c4ad8a690da60174370820105aa07d42c18e1b12e61b3c3bc82c70f3631d4418401593c2198c38c89e50d26122c4f684cb0062288c02c8491077e065c098811d02460f3c07a813503fa196c4f2869313da27843318719125a01e4530804d10c6005440782d108750136107881100c600540e9823b0a4d00d634989e480631c8c01881ff009900c6026869f006215ac00680ee8063013438c89e509e6004c4f689eb0582013434f8031033212544f281df083e110c01a834707661c644f482530cc60254245839300ea0dda018cb7703061f1c026869f16ce0a3c14b80670e320ffc0778c75006207146828d5713ca05fc3958725085e283c5fe897f12f60aac10b84af05be20c417c89ed0026388c23a8dfb0062355c4f58de513d21e6c26f8d5f1ad6086c6b9821f05ce1b8403086630e3235fc6c0825b104a24842f9891104420494510406194aa25cc70d858308aa0b544f9813b1bda36541494031809a00c434f81b300c203ba031c79704b101863098068806300c402689e500c227a438c89eb00c601ac026806100e627aa031c4f3125a025402c84c308ee046c4f289a900b21a7c38c86630f1a118c08b81e9079e0efc340839f041e05e43724031809a279438c84f3009a279403089ed13d627a402c89a900d601cc34f81990dde11dc04f803100c60cfc03385e4813f27944d4869f026a141403385e480e727944d4869f033a066c19f80670bc9)))) (q (q (ReplayFast.packedGroup 6 0x27a44f18059115e0d3c118833b02b2029c29840898002277c448807f13ce198c29f800d0056239c3ae832d050a250446682d1115e0f3c4f289a901122134425821d101d00b603e8001112201fc4f489e70cc614fc00689df005600fc08e835f03ee00b44f188cd011e27a44ef87a300a61d0431283bf069e04440e181c9123a031c062859f07c60adc0a38082811f0774473894113ca02264f38663041617f40b6407f93be1c8c4f1407d93ce00343f1405f803200741fe40558236047407240518a6e0f5c06f833b070e01da015c02b13cd012e11e807302fe066470b816b02f20b52015c9e513be278c3918663015100064ef89e30056279c00089eb13d20bcc1ee80a48003278c03289e513ce1aac4f48059098614ec0008205006e2784025800d119a167411688fa809727944f1806513ce1aac4f48001006e27840cd804b13da16543a78051049a2882028c1bd00fd00064f4808913c2015419f89e3032600ac4f389e500960164261800100a20fcc17e82b308f20e9c1438529077e034c457405193d202244f08065004a05a2000c9e90112278402a833f00ca09e44f3853b00a2000407d810701a627fc047400180a209ac4f4808913c2015419f89e30326026401589e713ca012c261807d00020fcc17e82b308f20a6c1a38529077e017c1d380c90225017e4f286ab0892068409c805f078604ca069c9e313d22794025853b00b2130c1f982fd05660d241a58245016e034c162407d80aa020c0b489ff04c9014613589e30112278413c819313d202644f2802b13ce1aac26189a90006177c01e807d1186114c08c841100a104660aa808307e611e409c8382811327944f189e713d2002404c804b13920ecc275810f067e064404182410112046203fc9e901920bec03f402f816a00ba02bca3b00ae073a0cac00713bd035e3d182d101ad01f6432807c80ff0bcc25d85a500ee01fc1fe408f8766010c04783a0831304744564155823a22da096c9ef110e028a05bc981135202da087c9eb067e06e205ec891031227b205dc521041d01f64f285f9037500be1cc802f00fa205a05bc6ab0f8902ce61a810e815f11ec05540ad83fe056418b40a393de26a40f940858096278a034c0af014608aa025c6ab1352019402589df0132151403484d1099627b444880f103e501a635580650a8a277c02c80850cc601a413f812d09e602b4355816513da00342b540ad83a602ec05c800d017a02ca034c05900ca021433186ab0a8a277c04c80b5042201a40e9826b015a02da078c89113be0194006821b016a014c487891911ce12ac4f081950abd02f628b850701e102e6309861504c226a40f940b793be026407b8663135207cc18789ff07da27b2034c0a300d102b644e889f0f4e1122042c9df0132278413c88e880d3019405785450455019600389de8097277c26180590d56026405c853b0056012c26180590046007c00d80c9044e278413c815503260214115404b83a2089c00689ed02ca0f9c05681db04fe09f413a804b0a0e02cc034404b93da0f9c0b2853b0986012c3f480b7017a114422582c900ca14c41db87e1005227fa0edc103042a03c20e8c53b0132130c11089e08173026435589a9044a07442a485dc816702cc05c853080d304cc0ed856500d1074626180590d56008c00f82a9119a0742113c6ab119a074612f81d10aca04b2112c9a90d56184c30a82610bc90886011801f003609e40aa8193010a08aa10fcc7517fa050a10dc27905ee04b210ac4ed0a0e02d2108c0b30421079e68285b9029a1b32087c0ab021e01e20dec27f04f20ffc4f04087800e30d45fe8c751a3627a413181bd010e283c35e895b08b2079a043c28b05c619040438666842302e411540ab986a29ac055807884130ecc4f3811d029e234447d420184ce1d7c0038c34804b14dc01241ff816e13f200ac01513c507f64dc81f083f7054468d41f18b72125a0e2c5b9029506760ce81c503e105c60b887a683cf1dec0f341f183ea0b520ebc95b13da11d46fd879907b601320ddc1bb0849001e00389e281eb009c15b867c819b29640f8404d892e05840eb804c80ff033403f4095808612a40be82bd0129023e047826501ea03b20d4cd731bca057410f805d035106ce6ca86cd02a205743bc81b2824f12a408e8127068d07de08e81f682eb35cc6aa89eb1b2a057410f805d0d9e07044b982930de635fc6c0838f02ee20cc0ba82d4836701740d941f7807e0d7c52441f182c21f5c079804c83df16d45234005929a00140f5406780ce37920f5c47b06520a820ebc77901e616d40eb41e9826203cc6b9849283831b3c0e0410d892e341450f813b0219079e3bc804c83830cdc0e041df87c60f2419f867883671b8436781b2809b0174367804c836725cc0bb819903ea0b520d6c49702c606d402e8d570dc216d40d6410d81e61b3c0b18d7300ba04340d941c18382077a0f1ca1f026107861fd84d483bf379401841a98d9e00c20a4c5b5029101364b9823d009900c611b826d02ee00c416a417586c606a2026c17503320132018c1f5033200c423a8df90f2906ce11e8237036506d624b87d702c203cc0da41d79aae1f5a0eac12508d1071670b819e82c335ac0b041b580ba1b3c0da41c18d2a1bcc0bb82d503ea019c0cc41ad8ef205dc36781ad05a906d64b9823d0367) (q (ReplayFast.packedGroup 6 0x12a070c065186a03d45f3826705c5036e10289df0022020a066c6630b46219427786a70c3103066ab8799019a0f6a05fcd5713da37ec23a80cc817b03fc05240b39aae07841fd80f302c21b3c046404991c20222016c049005a1e9c00340a1835627aa046c2e7020d022e423866718ea1e7c3d0894d03d61d7c52d8c4b0a462dda037cc751299015e4f483470216022a003c00713c50116022896280a72ddc3e38100800f27a402c804d13c2198c4f489e502de05cc4f684cb011a001c3c685cd108204fc2d38305063628ea003c08d13d227940b989ed0996028c01683f107ea1f0c2a483a31bca034c624805713be01344f08d951a3634140f380df00a601bc4f489ed0996277c0038c3517ce211c1458d1b077e219403a8b77025e31d412e8b6712ca35ac171875f01b202cc0eb406f907e1bec44c87a301d217dc3f789eb058220443fe87fb075a0382029c17313da0e8c05183f1000e037c4f4866302de21144208269077e1e8c30f80e705b6014c03788af01060284118408d93d227940b989ed0996028c01683f50f86034c4ef83b50836211442084e501b603a42fb83b3101e1f944f5407593d20b2c1ac834c80af277c02b83f513c9015e02b804d13c227a400489eb0a8a15ac4f6813307d6279202bc9e513d2016402689e1001227ac1d982f3003e130c33183f501462424160883f0ff6112403a8056809b01341fa89e4809b277c0218d9513c627a44f28c4901a605cc051812d0bba27b46fd83f11bca152404684750952056c391852b13d6355405e87e3001234145b38347009a0e3c28d404d9ad6013205dc85504d100de021827913d6004404c83b3006e1a6a043c2950181019e0c280bf010e019c125819e812b1d7c002408f830e062c05d402f805e0e5200bc359012900460088017021d021e072808f034901364ef808713dd000602680010359033606680010369049e08d812680ab01544ef4035806a277a028c06500a104ce12989de80bf006c02f40ad815a277a094c18913bd036e06980da824707144f44121910a12fa010c12113c5003e010800e823307544f140b380ca02ca089c1fd13d100562da814d0d9a35ac63a8015186a2d9c131828b16ee1f1c09282e3141e256c0a584970ef2029400687d70262355433a854117ce087a086c10d006102be61a80ae822306dc35e410d8faa0032083c97301131b84044819901cb039416a40fb97fa019409b40f597fa019461a8298800f001c4ef40f1800e277a072c203000207d2013c02713dd02f605e89ee817302e44f740db81b627ba069c9a913dd02fe000819c816f00040d440a9800205d2053c0010365029600081c0811f00040d14089800205da018c00100610216000810c80ff103c4f7407d875627ba03dc22313dd01b614889ee80a723344f74049913a27ba023c9a313dd00e600083ca805b227c4f7402b841a084c1924027800226bc4f2400d9ad616d44ed400193ce00340ca800113be00ac4f5809908ca009c28c837d0a1a2784331818d009625ac44e889f04fe156a006c00d032a00044ef802b13d6026429b84650766009c28a851906fa14344f0840f015a00b40418241007227a41e4880902161f82016c001032a14dc01589eb13be119428c83b305821fec00685150a1a2784207809902a6012418b853108ba02044b58208801b00ac4f5800113be1e341d9819505821fec232837d0a0a145401389e900a61e7c3d0842b0f46026429b802d0096086c309800d04c227a44ef82c107661ff44f6804713be136c4f0866309a22474111807a808f011c04289e4809703dc49d8240805b008400780bf0ad900ae4f3804b0c26185413083ab005a27b41eb802b003a00844f1806d1302252409a89e880db27a44f1802b13ce012c309861504c200b44f6803d89960b2c22183d712a60d64091845c805702246ca85b518ea0654015800113ce012c309861504c2032401689ed08ea37ec29b89e317fa00f44f280b71bca2d9c4ef87c716ee085c0908c3503060a2c09282e3141e341415281b7055e27a468d85b90f3235ac24b814b0ef2017436786e112e606640b582d502f2385c3ca82931ae61f5c0988d55143e0234075403d93be12443c6833107520efc4f4805913be27840ad806d048a00f425481b08097012c4f44051804a0fbc120404b805a27b423a8c7513ce00ac0ca800113be0144044807f0f460bc4528807d1b2a1f8c42089e5135202dc6f289e317fa1c8c4668059115e0f3c6828c3516ee060c14589df0f8e2d9c09282e3141e085c09082a5029a0aac2dc8d1b08761e646b582d10596125c0a485b50ef2203c0f68245068e0174367851f007e10643eb8be71ae6050c1498a1f0cee23ac025407d93ce06544ef807c80ff00b44f680f5011201444f3819513be01fc01689ed0996278a03fc07f00fb2794355821b00f9022601689ed07ae279c28780b713c901fe02f807680a300b44f689e7032a277c1df84330eba114c37d86250e3a03d43cf821b00fa014426589e280a300b44f689df00a204a44f2407d837e1402016c9e500fe279c006800101121e7c3d0842b0e9e09ac47d8717032a277c10d889113d2014c3d1802d0cc614fc03e802b0a6e082c39589e312f201641b680a5115e023c1e7823109a2155c48e866f02fa0e9412284cf01e102961df8844811f) (ReplayFast.packedGroup 6 0x18f44b3401d93be00fc00e801b001e0b4c026803501360ed42a7854710922104401810902e1016e007801913bd013e00788511082279c4ef86130c2a0e2424140418e46278a014c9cf062228da00cc0190f46106c020800713d20efc02781f706be106c17a82f113fe04a4062808307c6016c5098d051a3627a420d87a3025231d40038195186a21945bb818305161f1c5b3812505c6283c4ad82f10106054c17983890a6e079c6ca835f0b6a00fc08e84f500ce284c6828d1b13d2106c3d1812918ea001c0ca8c3510ca2ddc0c1828b0f8e2d9c09282e3141e256c178808302a60bd406283e305e614dc0f38d95077e0d7c2da803f023a13d425980291bca0c5c4f184190e462f9c06c8799092e052402e8069084e15dc6fc84ab17fa10d41778d55143e07840364067941224dc6f282c113c6355420c8a5901b203f43cc805d00cd016e1a689e3038607240a340198712001c4f48d1b1426079c682804f03ee0d7c01f811d003a006c00c8741076a02ec422833d16ee0d4c1fe834f05a201cc02d849b13c5016e0fb813d09a237e44f683b50766016c43f847f116622c445584d3100a191202dc4f50766355468d8c75032a30d40c1828b0f8e2d9c09282e3141e256c52c80c7018a0f8c29b81f70032379402d815b01b21e646b5807080b7033c06a819504560c5c06881670162016a039c1cb13c501c63eb80a880db232c0f780a480d327b46fd847502820222033cd950a6e24dc1608d550fae07bc367800d0061015e06487e08083170c0944029809e0d7c268834f1b2a0bcc007811d007e013c02b80411bf60d7c25989e317fa03d40328419186a27845f3892700fe26dc42381091112199c3d382e3107e346c6b585b5060221945098c7508f601e40f58d0503ce050c4ad87990246287c0f8813b0ef200a2020c35f10fe0104268834f13c60bcc20c89b713c101061f089e10082278a02bc04f06be007400d80190f461e341a7832b07fa134423389ed10fe278c205841913c1013604c83b301d900de4f4803700b2278a01bc27905f6024c08d804d032a00dc02b80690f3e27943d0829513d2010c0368845067a024403d83b31aaa200413c82fb0126046c0268195006e015c6248c3516ee060c145864100d227a45098d1b03ce16e4682804300da0cf43d1838f0f8e36540388d6b0ef62d9c202812518ea031c3af8a0f129a278c5fe879905f20d843eb87790ce200343678a1f0b7a19dc4758073012a071c30f89ed1bf214f43708066812b14044ff8234812304540e783890d9501ee13c80930086169a036c3b50b4d01a642083b50e01015e05d870080930efc24840478f320002014c00d0149008e0a581630b6a1262007c00f13d100465f389e104ce0c0404a400f809227ac01182c113be0ecc02380910022081427583c91012003c19d4011814227844f380110c2203344f2401193ca008c4ef8d05029a31d40508be7108e27840788c3505162ddc12e82e3141e0aac3e389e70cc6012401480471b2a27ac16083b3012200446b585b9013237946ab8b67009603640b782f9029e0574235805d0ef21b3c01882931ae61f5c3cc8d1a809300a401180471b2a277c682814d13d602845f3884701e230d414585451bca006c00f87ff139a31d46248641141e0804155894d054a01240118d05008e277c4f58c750142278407887ff17ce211c61a828b005215146248641141e127c4f28201129a0a946ab82f9029a0aac4f386630036007c4e68d9508ca379435685130b46037c10f8df90165012605683d71bf2346c0604047808e279c05189e4808f00b44f340238142278401189e7005f1e34016833080472ff43c680a113c224b45f3884701e230d414580291bca355c01789e70aee27b46fd847504ce0c041718c75036e283c023802309f635ac4f28c4908d61d7c00280a71a35011e05089e1005e1e3449689e70aee27b419883f1008e0f4c1c780a117ce211c4f080f1186a0a2c4f38b6704ce0b8c63a8a0f036e00a43c6892d0aee27b423a8dfb1b2a37946ab8d6b02be2ddc06c82af0ef607ec02240478052143c122404580ba0122017cbfd01422f9c42384b30cce03c461a8301005e31d40f5402f98ea2d9c4ef801b003a04bc2598bfd0f1a02844f0892d01e230d45f3802f0142278433189e6805f0c4c4f3815f16ee14e40508be7108e27840788c3505162ff4259866705c6086418080af05da0abc00e8d95018605ec68d80291bca26e42dc80be8053028401489df13d602641d989e713c201ec03f8663124e277c00380c9017201f4510811f00da18c4023837f03ca17ec02280f8805331d462489e500ca30d407d8bfd014227844f3866317ce277c6ab80e116ce283c133830105da1d7c00282af00521e343d0879f13d2346c6828523052a0c2c0a885b90f322ddc0b087d70f8e03ac0798675005e05bc3d381211b2a37ec05e402f80ca27ac4ef83b301b6004429d809901ee27fc017837d009500a605089e113ca279c33180db124e0c4c504891102120fc444487a70142278433189e313be05bc26889ed13d614ec04c8841076a0b4c0718029107e0efc4f4805900ad00a64f580650a760264108810300d202d41f48439040e08141cb850303b206440148a8081b7279c06489df13d6019404c80a113c2198c06d83b300220b0404889e502de))) (q (q (ReplayFast.packedGroup 6 0x36540078d05054a346c3cc89df029a0aac4f485b9002a125c0008bfd1bf201946b5877918ea02945b3800d01d6078a00fc0070172279200ec9e500262784308857509de1a9c3d68865107d00661858046802700dc4ef4003801e06040018012802f1f4c393844e802b125c0a4401393c606843c68313125a1c8c4ef400b801e0dbc2da814b092e0112001c00f0c26284a000c9e90a6e277c1eb800300021ab44f389e50712168c00580130016277c00089e707121ab44f285a30f8e27a410282070792000c6f285b90a6e003c1eb8017007e07dc00c805711860ecc1d883b90426355418b809d00be110468283bd012e005200bc9df0002279c1c486ad13ca168c3e38205000637944f485b9001e005c280803705f60fb45098d551a0a005200bc00b13be00040ca89e707121ab44f285a30f8e081c1eb80030a1e37944f485b90a6e01ac285882f042600ac1698d05018e005401a8d548027277c13c89e113be0e24356827f04ea09f410684e7062e278c0cb83bb077a1d8a005c9df0002279c1c486ad13ca168c3e38205040e0f5c001850f1bca27a42dc85370236047402a8347024e20bc165820d04260c9468280151aaa03dc0ef4001800206541eb80030a1e27a429b89df0016355404c83b305820fb449d80f70b4e1404041833f007e142c12282d30072129425081050aa221a2005c0131a0a277c3e389e7000637944f485b90a6e003c1eb800b007e00640fb811d019218443f0801507620ee40ad89cf095207e41818593077a017a005c195186a098c14589df002634140a680010f8e279c63a80031bca27a42dc83d7013e2f9c13382e3141e0aac00a86111a36002a00acd951ad6003c2da89df029a31d40ca8c3516ce098c1458be704ce0b8c50782ab0ef601745bb80d905f21de43678031001a1f5c3cc8d1a802700044ef89e70006003c1eb8a131a36004c17d8099029e0c9428540139aaa0052000c9df0f8e06544f3838918ea000c6f289e90b72003c2da8d6b186a365423a8279143627845f388470516005c5098049132a24b42be8d1b16ce2ddc4b28a611bf6099c03080d9028a13440db811101560c2c0538d55029e00044dc89e300b201d44768012802f346c4ef8d05029a31d43e3819504f227844f28b6713ce0e240b7861116ee03645f38c35108e0a2c0a2896500c202ac15782a5189209c450d80031bca27a42dc8d6b1b2a11d400a87991aaa053c0008dfb11b2021433889e3007a23b200ac9df0f8e06544f3838918ea31244f280031bca27a42dc800f0b6a35ac61a8d9508ea005413c816f13c22f9c308884712ca2ddc5b3828b0042046412e8145015606dc15780a702a21dec6fd877900ba15f43678d05021900561eb80030a1e27a42dc89df002e277c3e3819513ce31d40018de513d216e400785b51ad630d41eb8475132a2d9c5bb8263024a0a2c20681b7141e00540538dfb0afa010200bcd0503ce005c00582fb0675005e4ef87c718ea279c6f285b9001e16d46b58195186a365468281e70ef60174005861116ee2d9c0c1812505161034507895b14b21de43678031001a1f5c3cc89e301b228dc04f40158f8e278c06c8029013d002e4ef87c718ea279c62489e5001e35ac0ca8c351b2a006404f89e117ce0334423896516ee2d9c1458021022e05143cc80ab0fae07ec00680b68007279c00e800f13d2005c510883d0016000c1af89e50c5a0dac26480d70996278a005c9e5003a005c510883d0016277c1c487a10f3e1e8c4f48295003e008c6248195186a277c00b86110f8e2ddc5b381250ebe0074510800b1a361e3468289e90b7236543ff803300de1e6424f800f13be22346fd80148067277c39189e28047107403b401f8c5a222c4ef801f049e00dc20289e104fe249c39e86310bc206bc4f186c904d6091c02c808e802f002c4ef838913ca05bc011801716ee00743cf87a113be0654007800b13ca0a541c4816f18921f1c68d878d1a0a27a42dc8537186a365424f87ff18ea11244f18bfd04d6132c391805902ca0e340e98b6717ce084406e809b002a03a44468dfa8047101400e89df001e00643d189e900ee132c4f14017803a277c1c489e50f421e7c291400b93be0e2400e87a10f3e002c29189e48017277c06380c50192065400780190f8e27a463a83890b7200743c68d05029a346c36687a10f3e16d46b58c351b2a2ddc0c189e518920a2c0b7816d052a278c5fe84490e46069c3958725124e1c7c5b3803505c61d7c6aa8a0f002e1dec17c87990ef21f5c00680a51bf621fc4d885c50242245c0058369119e187200ec9e90b72003c2da8d6b032a30d46ca89df009e34140a689e718ea0e245b382630516007401980c9107e346c43286cd16ee1f1c06280c7024a279462482e302de1d7c507895b004600d46aa8a590ef2005c3cc87d7001a02946fd887f136e0102019c19513ce007461a800f16ce098c14589df071231d40278d05029a27a42dc85b51ad6365401989e713be0e2430986150c7a1c8c4f14033907e346c43286cd16ee1f1c09289e505c605bc507840512b61554011804b136e21fc6fd804d13d2277c1eb8a07056e278c0198050809b03643cc84970ef20294006813101de287a025c9df0e46278a00bc94d01b2005c476403581320fb44ff804a803b277c1c4805b0192184c30a887d003a) (ReplayFast.packedGroup 5 0x27b4000800701722792002cc7501c2283c0058d1b17fa27840108d0501e230d45f38847002627342598667000a1e6426681ea800b278401089df0026383c70888f1000a24ac49084ab1a36341433180e1141e256c0a6801b01960dbc0078015092e00643d1800d0c2220fc435885f002e0732006c00f1a3627840108d0501c2283c4ad801300360dbc4ef814d0196005424b89cd1b2a12cc0788027000237e45fe8be70019002e0058bfd0021002e4f080211a0a346c3cc895b0026277c0a6801b0196007c01380011bf237946ca8d6b001500460788c3513ca0044624400d801e050c50f813103de0034052401993d2278401089df002627346ca803f0966006c19d8027000237e45fe836f01e22f9c0078741084621546aa87d703de029446582690286287a002cd1b13c20084682866301c2283c4ad8013003627a419d89df029a032c00f8027000237e45fe836f01e230d45f38de50aee1e8c0028363139a13fc259803f01161d043cc83b3092e35543eb8d6b015100163d0879f13c20384507801313be0084682814d0036032c68d801f004e00046fc836f01e230d45f38de5000a1e843cf8d1b13c2008468280e1141e256c00989df029a006c065801f004e00046fc8bfd06de03c45f3800f09fe13c44f2808716ce050c02983fb143e044c00a8022800b00a4625801d010e2d9c4b28d6b1b2a018400280188053346c4f080211a0a0384507895b0026277c0a6801b0196007c01380011bf203c461a8be71bca003c01484f11ad612c45bb825d0ebe01bc3cc8d95001500a668d89e10042341433180e1141e256c009801b13be0534065801f004e00046fc8bfd06de03c461a8be7001e022c3cc8015092e008c50f8671060227d2011c36f1bca003c09881ef05ce02244b98d6b03d1006e4f080f10046277c0108d05029a1ffc61a8be7108e0a2c24f8bfd0cce0b8c624875f14d60aac009801b139a346c4ad8c75060200844f485b91a36007c01380011bf234140788c351bca003c4fa806f0f32005424b8671143e04c401485b9001e04c40f78d950d9d00a60f7808c804727b4000800701722792010c003005e00044f6401f93c6008c4f489e5001e00a433189270056007c4f6887f004214fc20586130d52250402c89b10bee165c01887dd103220743f287d30bda16cc389403187161394407401f8002007a015c01f0052249c3d18577000227b2014c72313bd008e4f184d113d2277c26589ed10fe102c3914021924e22343d68576803f003c03e8708803b2f9c1334013802601944008c49186a2f9c00e8b7704ba1d7c00f800113da01bc423829705c629ac00183d3071e)) (q (ReplayFast.packedGroup 2 0x125416084eb05e60ecc237806300060cfa002c001001e278c4e489de8003277c4f1872313c6279c000800913d1000e1c981530a6202042104001800e001400f801313be0654000802513da09e40ad85370006278c02181c70952063c0ab8775048a0af45138415025600ec4f44007805a028c4f24005800a) (ReplayFast.packedGroup 1 0x9e713ca000c0038005000200b2003c00101a5001600085e480070fd4000c9df13d200044f581950132001400783dd0a6e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008844000000040001000000000000020044020000460000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008844000000040001000000000000020044020000460000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008844000000040001000000000000020044020000460000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 54, 58, 77, 86, 90, 101, 156, 174, 206, 210, 215, 219, 235, 250] 0x400080008844000000040001000000000000020044020000460000080000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j9.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j3.mp hpred)

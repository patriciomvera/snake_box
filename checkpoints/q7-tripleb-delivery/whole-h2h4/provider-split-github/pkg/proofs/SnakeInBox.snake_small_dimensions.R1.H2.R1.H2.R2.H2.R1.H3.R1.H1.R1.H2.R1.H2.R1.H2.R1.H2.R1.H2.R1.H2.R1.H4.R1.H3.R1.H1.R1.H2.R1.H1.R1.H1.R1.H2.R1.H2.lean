import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c4784f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14e29451883) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023846e8d1)) (.fork (leaf 0x15e27c4780f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb6565234)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd5da4346)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21bc35867) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22c454889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16e2644b893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc6d8623e)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b634c6585b)) (.fork (leaf 0x18624c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c4578a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x146685508))) (.fork (.fork (leaf 0x10c15f) (leaf 0xe2dbe24e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61b43582b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x20238460881)) (.fork (leaf 0x1ca2b452825) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16625449883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbf57723a)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e43b875) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce12423843) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2bc5382f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdcdb2362)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021c43786d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d62ec578ab) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b22644a889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xce595242)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15a2444688b) (leaf 0x13783e))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1ee3cc6b8d3)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227c4e899) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xe7dc8250)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 15 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d21e434867) (leaf 0x12c828))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16224447889) (leaf 0x125643274))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xba56d236)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc2a835) (leaf 0x133836))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xde19c27847)) (.fork (leaf 0x17e2c45782f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd9dac248)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x14620c11803)) (.fork (leaf 0x1762b4558a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xca58d240)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1c23746d89d)) (.fork (leaf 0x11e23445883) (leaf 0x13683c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1822c4568a9) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1288a0)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e234467851)) (.fork (leaf 0xe21b43582d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x5702e)) (.fork (leaf 0x15229c52889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc357f23c)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3783f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ba2744681d) (leaf 0x144681286))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdfdb836e)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61d439863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x10b13f) (leaf 0xea1541a815)) (.fork (leaf 0x1da2c45682d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b627c4e89b) (leaf 0x140850))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xd259d338)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19e2444788b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xb255d2b8)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822844f891) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xeb5cf252)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21a433829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1c629c51883) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d6394718a3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb8569236)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622bc5388f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xd7da8248)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b635c698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762bc568ab) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xea15429845) (leaf 0xc8589310)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19224444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1822c457831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e26c4781f) (leaf 0x148689288))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe3dc037e)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x102139) (leaf 0x87)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da394628a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c848))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23646b859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1348b8))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdedb624c)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b23544a855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xde13c1780f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1d632c5586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x122894)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f63cc758e3)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c4e821) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xe95cb252)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de33c4784f)) (.fork (leaf 0x10a169) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d2394718a5)) (.fork (leaf 0x16228448889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbd5732e4)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc39867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x2023c4778b1)) (.fork (leaf 0x17a2744d81d) (leaf 0x142854))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdbdb035e)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc3382f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x15222414809)) (.fork (leaf 0x1d62b45588b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1722644b889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x121812)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c23746a89d)) (.fork (leaf 0x19623c45883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1822c456831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1458da))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe6dc6250)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1da1b43584d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x6a054)) (.fork (leaf 0x1622a452889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc4d82302)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f63746d85b)) (.fork (leaf 0x12622c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c4578ad) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145683504))) (.fork (.fork (leaf 0x10615f) (leaf 0xe0dba372)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61cc31853) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x7a0d416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b62744d88b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd45a1246)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15e27c4788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb4561234)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1422744c821) (leaf 0x15069928c))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xed5d3254)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be33c6588f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1c629451883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x11b806)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x124818)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2402803004003004)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d239464869)) (.fork (leaf 0x16e27c4c897) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc758730c)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13224444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1622bc54831) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be2844f81f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xe35bf24e)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x85)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d2394628a5)) (.fork (leaf 0x1a626c49883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc05792f0)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235c64859)) (.fork (leaf 0x102a03) (leaf 0x10e615428))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023e440879)) (.fork (leaf 0x1de2fc5782f) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1f63d479873)) (.fork (leaf 0x1ba2f45089d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12681c)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021c437831) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1b22844c889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xcf597242)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15a2744888d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1da3ac728e3)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822844f89d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x129822)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 13 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d21a433829) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x14224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbc5712e0)) (leaf 0x1ee2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d42a835) (leaf 0x10c611266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba16c2684b)) (.fork (leaf 0x1622bc4782f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de33c5786f)) (.fork (leaf 0x13a26c4681d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdb5af24a)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635c69853)) (.fork (leaf 0xde19c2782f) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x12222408809)) (.fork (leaf 0x1762b45588b) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13225c4a889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcb58f240)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19623445883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1be35c678c7)) (.fork (leaf 0x1622b454831) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe65c5250)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x6604c)) (.fork (leaf 0x1722a453889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2744c895) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc3d802fe)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be3746d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e638c59873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xe05b9370)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61dc39853) (leaf 0x106605262))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1422741081d)) (.fork (leaf 0x17a2b44682d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62744d893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x123816)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e27c4888f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb355f2bc)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c48821) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12a8a4)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21a433849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023f47d8dd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e6394718a3)) (.fork (leaf 0x12223c46889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb956b236)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21d439835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x20230440841)) (.fork (leaf 0x1622bc5382f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23bc678af)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd8daa248)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b635c69893)) (.fork (leaf 0x1de1bc35867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11620c05803)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x120890)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19226444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1622bc48831) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1be27c4b81f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x10218428821) (leaf 0xe45c1380)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c234467851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x4f01e)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2744a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3b85f) (leaf 0x110619268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17a2744a81d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xdf5b736c)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1318b2))) (.fork (.fork (leaf 0x10413f) (leaf 0xba1540e815)) (.fork (leaf 0x15a2ac5282d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e2744d88b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xd159b244)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13e2444788b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb155b2b4)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1c22844f899) (leaf 0x14685c))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xea5cd252)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 13 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3182b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a22c448889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11d80a)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10d613424))) (.fork (.fork (leaf 0x107145) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2bc5388f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023c4688b1)) (.fork (leaf 0x1422744a88d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa34c62895)) (.fork (leaf 0x108a0f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1422644a889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcd593242)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1622b448831) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe75c7250)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1b42682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x73066)) (.fork (leaf 0x1d22a452889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23a472869)) (.fork (leaf 0x1aa2744a815) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11f88e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be36c6585b)) (.fork (leaf 0x18622c41803) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145e84506))) (.fork (.fork (leaf 0x10915f) (leaf 0x12789e)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17627c4d893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd55a3246)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb5563234)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x14227448821) (leaf 0x14785e))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xee5d5254)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e32c6388f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12b826))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f63cc758db)) (.fork (leaf 0x16629451883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x2023846e8a1)) (.fork (leaf 0x19e27c4780f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb6d66234)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7e0ec1782b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd65a5348)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b635469893)) (.fork (leaf 0xe21bc3384f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x610a212422843084)) (.fork (leaf 0x1d22e454889) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae2644b893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc758723e)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f636c6985b)) (.fork (leaf 0x18628c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227c4d897) (leaf 0x144858))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe2dbe37a)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61bc35863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x16626c49883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbfd782ee)) (leaf 0x1ee2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021e42c839) (leaf 0x10e615266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c440871)) (.fork (leaf 0x17e2bc4782f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1422744681d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xdd5b324a)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021c437851) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xda1341680d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1722844c889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xced96242)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15a2744688b) (leaf 0x1378be))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f63cc6d8d3)) (leaf 0x1171b1))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14227c4e891) (leaf 0x14c691520))) (.fork (.fork (leaf 0x10a163) (leaf 0xe7dc838e)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(bitC h 23 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d21a433849) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e63ac71863)) (.fork (leaf 0x1a224447889) (leaf 0x125643484))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbbd702de)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ea1d439835) (leaf 0x1338b6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xa213c2684b)) (.fork (leaf 0x1de2c45788f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12581a)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x18620c21803)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcad8e240)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13623445883) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe5dc4250)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b43584d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x5b036)) (.fork (leaf 0x1622a453889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa25449815) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc2f83f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e638c69873)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xe05b924c)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61d439853) (leaf 0x105e04406))) (.fork (.fork (leaf 0x10ca17) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2b45282d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1762744d893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15e27c4888f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb2d5e2ba)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1c22844f891) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x12a824)) (leaf 0x1a233c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d21c434867) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x110a1f)) (.fork (leaf 0x1c62cc51883) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e6394718c3)) (.fork (leaf 0x11018f) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb8d6a236)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21d439855) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xea1cc1a833)) (.fork (leaf 0x1de2c4578a7) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23bc758af)) (.fork (leaf 0x1422744d81d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd85a9248)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac3382f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2b45588b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1181e9)) (.fork (leaf 0x16e27c4b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x120810)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15226444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e22c457891) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x148689510))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe45c124e)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x105139) (leaf 0x4e01c)) (.fork (leaf 0x16e2bc53827) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2644a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11e80c)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13a2544681d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xdf5b724c)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1d439853) (leaf 0x131832))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x7a0d40e815)) (.fork (leaf 0x17a2c4568ab) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e2744d893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd0d9a244)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x10f18d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xb0d5a2b2)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822844f899) (leaf 0x14d693524))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xe9dcc252)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 13 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea394718a5)) (.fork (leaf 0x1a228448889) (leaf 0x13b846))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbdd742e6)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc39867) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xba16c2a853)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdc5b124a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ba354698c5)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x19222424809)) (.fork (leaf 0x1762bc558a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b22644b889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x121892)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19626c45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1e22c456891) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe6dc638a)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b42682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x72064)) (.fork (leaf 0x1722a452889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11f80e)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x14622c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc56891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145e84286))) (.fork (.fork (leaf 0x10815f) (leaf 0x12781e)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61cc31833) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd4da2246)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19e27c4788b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb4d62234)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1822844e891) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeddd4254)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(pinD h 14 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21a433849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15629c51883) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d6394718c3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb7d68236)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622bc558a7) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x141852))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x124898)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc35867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239454869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc7d8830e)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f636c6585b)) (.fork (leaf 0x15224444809) (leaf 0x114621440))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1822c457891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe35bf37c)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1a62cc49883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23646b899)) (.fork (leaf 0x104a07) (leaf 0x134838))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17a2844e81d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12689c)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235462895)) (.fork (leaf 0x1021c428831) (leaf 0x103e00260))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x122814)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c237c6789f)) (.fork (leaf 0x15a2744680d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3cc728e3)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1298a2)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be33c4784f)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d2394718c5)) (.fork (leaf 0x16224446889) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbcd722e2)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d42a835) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1de2c45782f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e636c698c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1422644b889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcbd9031e)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15623c45883) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1822c456891) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe65c5388)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x6704e)) (.fork (leaf 0x1d22a453889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc4581300)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6585b)) (.fork (leaf 0x20220430841) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc568a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e634c59873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145683286))) (.fork (.fork (leaf 0x10115f) (leaf 0xe0dba24c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61dc39833) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2f45682d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1762744d88b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x123896)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be35c6785f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11a804)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1c22844f821) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xecdd2254)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21a433829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023f4768bd)) (.fork (leaf 0x15a2a4528a3) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb9d6c236)) (leaf 0x17e2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1d439835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xba15426845)) (.fork (leaf 0x1de2fc588af) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17a2744d895) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd95ab248)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1b635c69853)) (.fork (leaf 0xde1ac2782f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12620c09803)) (.fork (leaf 0x15e2b45582b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb215422815) (leaf 0xc9d8c240)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1922a444809) (leaf 0x115623444))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e22c457831) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be27c4781f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x128820)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e234467891)) (.fork (leaf 0xe21b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x5602c)) (.fork (leaf 0x1101a7) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2744a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3785f) (leaf 0x110619430))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f63cc69873)) (.fork (leaf 0x17a2744681d) (leaf 0x143856))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xdfdb824c)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xea1cc31853) (leaf 0x105603262))) (.fork (.fork (leaf 0x10613f) (leaf 0x13a2540e815)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17627c4e89b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x102159) (leaf 0xd1d9c244)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be36c6789f)) (.fork (leaf 0x15e2444788b) (leaf 0x138840))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb1d5c2b6)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227c4c821) (leaf 0x1468dc))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xeadce252)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 13 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61b43584b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x128649276))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11d88a)) (leaf 0x1ee2fc5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23646b899)) (.fork (leaf 0x106a0b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x109145) (leaf 0x20238440861)) (.fork (leaf 0x15e29c4782f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422744a81d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdcdb224a)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x10c16f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xba1340e80d)) (.fork (leaf 0x1762bc5588b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1722644a889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcdd94242)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13a2444688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1e22c456831) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe75c738c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x79072)) (.fork (leaf 0x1722c454889) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc658523e)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14624c41803) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1da394568a5)) (.fork (leaf 0x1622bc56831) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x146685286))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe25bd24e)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ee3646b897)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x620bc1682b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd5da4246)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023846e8d9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb5d64234)) (leaf 0x16e2cc51833))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1c22844e821) (leaf 0x1478de))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xee5d53a8)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ba44b742c58d721af452542c19d5a063c75742b7856e28b215dc7050e0605ea15cc9fd14310ade2e98abb0ba90ad638086fd02f50ace32689768563043433d42af8f0e077411b4109821205fa156ca2f0cf62b0c33c42ab8f92206a154c14d02fd0a9e42c87010aea14a214ec6fb147d0a6e3108a3a8533154c5194297910a05044454295946627a43934293830a1bcc309860c852328ac124807901750a2e12481dd04750a260c286130ca61832143c1b114610a163be878314950a0e2dd8a2a84ff27b45194279912a09e213ec39306fa09ee1a1834502f105160a2887104f322640bf42778b7e28aa13aca31129a1ab2139c49d0e5909c607280e702f909be41b883b02f507ae29d81eb072628aa0a2c86d028a21c212bc33b066e05e212ac2c703a9094e7678ede83830704684424f8382341a126c1c11a09091e0e08d02848b07046804195832a3072119c195183508be0ca8c18845b065460b422b832a30520d2c1a5181d08a60d28c0c844f06946054225834a3022110c1a5180d069e0d38bf0843b069c5f7421b834e2fb210cc1a717d5085e0d38be88417002c5f041bb83762e3a103c1bb171908060dd8b8a83fb06ec5c441a183422dba0d4c1a916bd07e60d48b5c835706ac5a8419d83562d3a0cccb410332067459941f783322cba0f9ca290a1107c651284e883db288c14c411f9446047a0f5c53f0a7607420f4c7c31475075e4ea853b0e1907561c6837c83a728c43598ab10d610746515803f016d073e35b86190d0107362f885f31495012602481788387038451641c199fa000467f41bf921e24440bd41bd945e1a04555867e836f2d9c5b4853c834f2f940c28be6834b300c602812b825618ac519412b946204ac51e419f983e30840cdc161145e193c518419598220624609419397a22f3c5d28a75174d002e5c9800b037206ec5e5819316fe2e3c5cf800b037606845e58193179a2ecc5da8ba5174e2e6c5c681bd16f9064e5de8bbb16ea29cc5bb400b837e07040dd8b9103722e0c0db8b7303522d940d381950336067c0d2819300163b7476d8af48017002c581419383262c420d2c1a51635067e0cf8b288337066c59c4195832a2d220d3c1a716ad07065c98ba2837f06ec0dc81a1176e2ee45d28ba717262e7c5c78b81037b2dbc5b38a6f16d106660cc8b1d03022c7a0ccc199164106ee5c28187170d06e60d081b716e106860dc81bb034206740cc8b43168a2cf45988b33165a2c8404f8b1e837706ac5a941b983522d820dbc1b70356069c5aa41b783522d8a0d5cb4b00062d320d4cb5903062d6a0d3c19503422d1a0cac19b032a2cda0cdc19f03362c9a0cfc1a5033e2c620d2c1a5034e3b6c76c8af2834f002c58041a583262c3a0d0c195033a2cd20cac19b032a2c920cdc19f03362c5a0cfc19f03423b6476b8af08343002c57f419f83262c320cec19503322c8a0cac19b032a2c520cdc19b033a3b5c76a8aee833b002c57e419b83262c2a0ccc195162606640cd8ed31da22baa0cdc00b15f106660c98b06832b06540cc8ed51da62bb20ccc00b15f506565848193944e2c12005ca2315ed00260048aa9001506460048aa70015063e0048aa5001506360048aa30015062e0048a9f0015001e0048a8d001500160028a5b000d06260028a59000d061e0028a57000d000e0028a55000d00060008a53000506160008a510005060e0008a4f000506060008a4d000505fe5148a25148d05f65138a23148905ee5128a29148505e65118a27148105de50b800a82eb285400541739422002a0b8ca0d0015055e4f7800a82ab266c0054153932e002a0a8c9030015053e480800a829b1f7c003414b8fba001a0a4c7db000d051e3ec8006828b1f5c00341438faa001a0a0c7d3000d04fe3e88006827b1f3c003413b8f62000a09cc7ab001504de3d4800a826b190c00341338c82001a098c63f000d04be31e8006825b18ec00341238c72001a08ec637000d046e31a8006823318cc00341158c62001a088c6070005043e3028002821b1804001410b8ace001a084c565000d041e2b18006820b157400341038ab6001a07dc559000d03e62ab800681b7155400340d98a3a001a067c519000d033628b8006816b145400340b38a26001a058c511000d02b62878006814f143400340a589b2000a051c4d5000502862698002813f1344001409d800e133c002409b800e13340024099800e132c0024097800e13240024095800e131c0024091800e1314002408b8006130c0004089800613040004083800612fc0004081800612f4000407b800612ec0004075800612e4000407189660022037c2b9000901b615b800480d70acc0024069855e0012033c2ab00090196145800080c70a24000406184fa002202fc2770011017613a800880b704fc0024059826e0012029c1310009013e09780048093043c0004047821a0002022c1090001010e08380008083029c002403d8142001201dc09b000900de04c8004806b025c002403180d20012017c065000900ae03080048053017c002402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x34f20e0c1c1044a0f9c6764225878e33ea10cc24f04320f9c6754219878e33e20fec24d03fa0f9c67441fd878e33da0fcc24703f20f9c67341f9878e33d20fbc1f7045e06ac5fd822683ef067c61341b7836e08b4112821917f106de0cf8c24833b07f41dd81b703f206740fb83c8893b139c01f8a2a872b37bc1ca8dec87330f2c0a8817b09f60e6224bc1830a5614a224ac1830a6614a2039c18300f201ca1dbca2f0d760eda249ca2f12fe1884340430b83020e6215cc1850615044e0c281590252044a004c00905710b660c182d885b70b6c51642a783060a9a0e7c1cf145d09ae133826a84ef28ac2dc8ab304ed122e11b8a830475121e29c81870e9e22c42b44485890a28fa088c111145d0c261848a2c8153061c05444838d5a28c2240c6b3146111fe2428a3e88f711fc51f43fb87f628f223cc72f146511de3958a3288eb1cb451944718e5228ca237c6af146111b63588a3088d31a0c517446780021eea232c18d133d118e4978a3a88c300143f04191832212a205dc0bb1455117e0c38568811f0a64513808e851b000414643cf830a044a0c5c18b079d11760c4864488b7060c03940b7816e28aa05cc0b9145502f605e8a2a805b060401641b3836628c2202c4051479100e2018a3c8803100451e4457831a11a20d7c1af146111360958a290c5911160c2860c8503001c14042fd85fa28d217dc2fb1469110e4998a3a887f19fc517443d8d0228ba21dc67b145d10de49a8a3a886b06445094431937a28fa213c9c1147d10960048a18884726e451f4421925628ea20fc9c3147d10764df8a3e883726ec51f40df81be28b2206c481147d101e2ec8a2c87ff060c29443fd8bba28b21fcc5d314590fde2ed8a2c87eb175451643f38bae28b210dc00909690806203840d149100fe01f8a348357086c1008bd917b62f445e7819307e608045ec8193179e2f445ed85e9177a2f045d58b9303550fce51580ed17762f045d58b930355080610083f307ea08045c981ab175a2e540fe83bb036e07e40ce83c903ee2cac5308b2c87eb08045d38bab172606aa1f9cba517562e4c0d543159b860c546e243f198aa1afc62b40e381c628b21e4c3c9167d0d661ac8ea287db0d64750420184022f1a0dbc1b716d50eee1dd8b78835b076c0d6433b872628d2191cd71064635ca0d6c183067606b21f5cca70e7a32a21f4cdc31136371217bcca70e8632a217aca3505ea01a417b43e799c6099c67043e58e4e28ca1f1c0b71455015e02b850314590f864bf83b0836b06d451843df825228cc3c98a3087bb0e0454a837a87a7264c0a8896a879b225c4498a4a817f28ac05f8a5f01750f2e329865902f5099e1338a330f4228b2175c5510ba50a6e1758a3e8417199c334817a83730ffc51e41a7830213720d2c6630cba05ea0d0c29b145d0656421883f02f5002e1e583cd032a06940d48c01034e002c5c981a11736082c0c98bae8017082c0c981b917662f240058be2879b067c61543cb987a30b210ec19f185106a610e83cb04022f240d481b917690f2e5ef8201178a2eec5de8bdd17a229dc5e7420183522ec45c981ab83322e5a0d4c19903422e720ccc20107960f340d481ab079206621e6c1b716d90f2e1dd8b7a87930f245168b3b0a062cf21e4cb3b00ae2cf21e3ccef000e33c21e2cd29000a34aa1e1ca351a6e0b2c69c43af878628b46fe83af1bfd0f0e6fe88fb1bfd0f065178a3b1ce6261c73a435994763a7c1ac8e9c840f3afc0c88ec083773b1c0048ec8837306845d081bb077606e45bf41a1840e0f040db81a087830eec5be41b796ce06dc515808716d10ef668d87cd1a390eee5ba829916ed06c65e78bd10bfa17e40bf41ad80fa01ca027ca31035a013c0d843b982fe061c0be43b789ca1a0a09eca3b028604f449543b593ee26044b643b3931225ec4b843b192e62b5c4b643ab8a6a1c321cfc905073b25fc4b8439b86b60e0a1ccc56d09c613721cbc56b0ada05ea199c33314690e165198a2d0a8a1754083872c87071f9c3f6837c86df39442058e5281b328c4356836b01b205fa1b6ca3b12622b4c499436b94620ca408c86ac86d30cd4197817c86cf25b4563897486cb0d6451d4363890628fa1b0c7990ba50d7e483890902f50d7633e8a2e86b70e4c51a435993a6124c51f4357945a175c07c83558bc605fa1a9c3a906fd0d3e138803901710d36217843314910d262de8a2a868302ec3ba8a2e82e709c40be8039018105463f287eb02f5015e2828057146104de0a8813702e6292a19fc3df07ba05e2196c87115a621ca07cca2d0bae03e42e9432b925a28ea109c8af116605fa107c20f14d6084a194c6a914610c9e0bf800504e10c9636c86df14950c5e3a2873f14950c5645588a502fd0c4e62d8c7086232abc2ee430f911e2adc444430d911e2ae444642b18bca1b443d6411182220ac2185c6150c190c2606d81050bb10c1e743818d1d110c1630a817a8553040c15442af8eea0aba181c37f15360dea180cd951b550bfe705818b1c190bce75482f281c328b413080e085f31cc451942c185823aca179c2c11d610bae2438a8b08fd0b9617285d885d308e4544823485cb2ab42ed42e3945e19f4091867a85bf195c502897285b723f427f82b685b315ac29442d78f8e223216ac49109050a1e518844f050d0b46326899312e2)) (q (ReplayFast.packedGroup 6 0x5360a1814c8c7328fc4f485ba8c6f17942f38a4a8c6b2acc43a4633945a05fc27a83568c6328c44c984ff034a04fa317ca2d0bc21514203462d889610b216cc54b05b100264f380088c57264c518462182be183e13082e88c1b264c27f881a854b0a94146460b945a13d4304ca2d0aa20ada2f5c5ed0bd6292a303c2611459181651886b70c4e1202083ca310d6e189c0e940fb81f6041c1fa460393ca0022300c6b702fd040e44285a5111e040c0bf410593d2154444240db820a036c1fa41c998aa072462b41b7994e1d1c654419987e2310c1e041938332064c0db45ff9a9e35922fdcc550daa315a0ebc6190f02075a2f9ce51128e394a014c0bb005202da2dfc5bf146517c651e81b91522100a2eeca2f0c321b5421e45db946213fc47a813f0bb322642a3888a8baf38c472245d58e9605fa2e9c1f70375174647c88e51495173e63e8c848b9b28c4519862708da04c417c45cb946228cc3138479026211b22e4c3cb0b79171e653874b1951084e6e182131b89116623a811b07c900264c7800883b7116451841d983b2076c0bc45c5903e2b5441045bf8a92222c08584748b7b183c22245bb883a2ba421845af8e6a16ba154c2a910e914fe27f8a2c81fb14fc29d80b681ef2f445e780f701fa05f22dcc44502f516d62da8a2c8b6f05fc13c87c7112116d613080de8b5f1cec52545ad9b76374206cc097012202cc06c45a79a1607a468640a7816a029c1fa45a58f8e223c0a488248b2f163c2cac2791115163e55c85490ab1162e1c7837c819b10ec066843c8ad325ec4c08a4a8acf392472e45659cfa116473f456389ba0eec16084b503ee0bcc0dd45618e7205fa2afc381152e0df22aecc851935156e2ad8ad509ee264c410455b89ee264c40f414d829a2232084ca2d0aa2222c14b8109080d155e51688f50aad156613c817f0f8e223a2abca2d0aa213fc1fc4555826a047423c4553945a17842a384068a7b28fc0ee853589221032299c64d145d14a6418882d1495149e3b8851b0ed514964c784248a471dc4290c6490ed5055e0ab8a4a8203040407f8a488a3f15142f085de8a3b28c44c686bd090504fe40d881f027e036228dc6550ca205ea1edc913147e0f6c51e451982520f3a28bc0fb020e101a28aca2b0a6e178414141478886051c19545138ee2144632b876a8a1f14f4515450d8cae25fc4bb450b858e140a284c7951465141e1ec83d702f114164e88a3a87c3195c1f045038066058c01645018afa0ffa277c90b121a05ea274c90b09cf1f2423344b19c5a3902123ce1f1be6091a257cdc91bb912b66cf8db88957367c6d944a99aee3632253c1f91ac112966a58d60878f352c6b343c3878e0f0a251ccad198112866568cc6866b0cd464b449f9902325a1f3cc81193908ae1158c70878b30cc626419f833e311a1e0cc33188d0ef61de84b11b410ef612284af1b1d091611283e71af108960fc83c51ac507e61de81f9044a091468943bd877a35320fcc3bf03f212b466c43bf877212ac66143b9869e12a4657434f866a128c64c4335866a128464143358456127c639422b844208ac62e4221833e0884624419f842e067c61a42b1803a006c1a78a2a800f1dfc00382b0865f0cd44158833065e0ee21acc7a50dc50a7e505862e84db282c2854253877e0a7a049c3bf01250876253826c824312940904199833208720dbc199178206dc1e08bd6842f066410b825317850c1e1838358896712cc1ac44b7860e12da26ec4b3096d136e7268e6289b3393c73044d79c9a398226ace271c75134e7138e3889a337a412744cf9b7e375a266cdc11ba9132e6df8dd4899336546d644c79ada360a262cd6f1b05130e6b68d84898335bc6c244bf845e355a0e0cccd038112f666781c08977328c65c4233994a32ea114cc791919002e0058c68843b2f0410b4199843a06645cc421d972a2eb20ddceb5037507de75a8eba835306a4628400b8352002c62941ab83ee30da0d4c4bb043a08cc11481ab03522ffa25dc1f7187512e60fb8c3883773ae40dd42c19d560b021acce9b06b112de74c835887db3a5c1f644b59d2a0fb2183ce71060d12ce7378306879339b41e443bb9cd60f221d7ce670775093e6fd824e849b37e412642ff9bee0bfc1d78e0485ff0bfc70944b19b1612be6ba83e79abe0f161de8d48845f3464117422d9a2e08b2113cd15044d0f0e6888224877b09141e183c51a1e0ef468f43c5878a34b21e1c3c31a75070666f81c08433337410c41fd99b607f21e3ccd703f109162568245078e33541f38ce4878f0f1c67944ad997e12ae65584a9992a128e63f84a198de127e62c822b988a08860cf8c30842f2f540db419f8782067c115822117ee2f4c10b419f833e308a1e0cbbf04a72e545d4419d965a0672103cb2b033906ee12981bb040e3b120ddc1bb1d99094e12983c1040e3b0a1e0c1bb1d950c1e1838e85078239ea183c3071d1d0f261e48e83078239e21e4c3071d190eee1dd8e81078239da1ddc3071d15093e12783af1c11093e17f8e16849b09341d78e06849b0bfc70a4247848e0ebc701424785fe3842117c22f048e0ef46934247878a34d2117c3c31a8508b6116822f077a3492117c3c51a6508b61e18d40844f089c11683bd1a4508b61e28d30844f0f0c69f4225844a089c1de8d20844f0f1469742258786) (q (ReplayFast.packedGroup 6 0x6941944511940a1e542b785108fb715bc3b547d993260aca3ebca2f0d6e186c21e47d591ee0dfa3e9c08504191f463e084b88f9f1a142cb430b81020c2a3e5c1510c950e461c88a488f87092411b4349945614dc2f083488c1328b447a86088f77210420f430b87960c2a34fcca7043e32a226ac7ef0fe20ad220fc9cf083d08ce1198c91193d134e3f8896c82ef09240ee824082af05dc0ab441f947e106c567841e849f093c26a4227849e134a0fec1fd044d169e0d48c6489ab1a7c26a42ff8d3e38da117c2ff1b92378a116c22d0b4e08bc6ac47a5845a3552350c22d1aa50bfe17f86a0849b379c126478793da28ca0edc99503b5096e517825b0f0e28aa398c35f0f491a2604487308cb7196c51d44df9072137a281c0950d1113a642884e88a031bbc2988500859b0b3428144d190560da441984d08d9f3944729836f0d9d14661ea85188c0723cc301475f83be066c3af823483db07a40f6466b8cd6315a1e2c3c307890a9e297854f054d1bce37a86f30f731fc43f7817a8f6f23dc47483808f6b28ec4e78146883b275420e47b393d210723d8c9cf147d1ebe27784308f5b379412647ab89fe0ca23d4c15d00a200b23d3c24b048629223d2c17b034a18a437386308f171e2c51f47a3920a273c20f47a184ce09845188993034a13f409f47918cf628d23c5c83913aa1df637586388ef320e44f4888a8edf20e451f4761945e138c2b246318c2e1112306ca310c6218322ddc5bb147d18c63e486308eb71aec237462393b610d22dec6230b79137e4ea86eb0d590e5626f81a686cf0ea41c3433386be0d9a198c39509a508466a38d4e80770cc41998a48806b00d401d82108e9f28ac03f80be8e9b37343a2c6a11bc20bfa3a1c1cb14911cfe62a81cb18ad0106516805501c100f601e80410421180635d86008e7b195c3ba876b0e771be437b817a8e6b04cc0bf40ef8042007c5e88bcf01ee03bc515867514591cce4ec8434866735c41998d728e630d7c3df8466866335cc6b88331146912be6b88a991ae5091e25782468e5f28b447783f88e5b235446645f981da17e4515447588ea2b0423b472b8aea14b437486fe85970b2c51a4729946632441f58c9b1961158e5158ba70ac5122619c849109111c9e51d861b06551c8651886b70c4e11b2382ca330c7611640844703909221340bd46ff909a153c1ff46df994e32a417b874d14950bd60b3800d059a00cc36f40af81d203ac1008270815702ac05782f504e11b8e65b8c9119350b961728a2c8dbf00b40bc464b89fa192c36cc4e3034d06de0db85c702fd1b3e2088a488d9b1a7c71a46cb8a6e05fa1fdca3d08960fea364ca3d0896100a363c41314791b162c4858702f51ace14c88848a33056c28c46b183421082357c6fb0d5b27a44e2450f8a5e1efc0bd43e58f2a0f9221bc4371475021e043850e8d571914001817c886f118c55f84368d5304a41fd411b823611ba0daca31036629940da46a78f960fea140c0e90501037e324843c806f070c01b80de8d4b356c6be8d4709490cf61c7833d0abd0d562f0835487e728b41f98ab507ed01661068059042118d609581b88c5713fc1f9412581d203ac5244117822e04941e74565945e187c4bf843a8ac7064c10b8641177513460c4817e897318d44374207840e158a259c20709650e561ca84d0848f18ac1ca8246875f081c1d742ff872a0bfa1e1c565097107e62d383c2833b15942d3819d03f2359a113c5a7044d0ee62b2819d0772331a116c5a7045912fe2d384be835715940d541a98aca06a21dec19d0b4e15941de8db2844b15942d3819d0449129e0ce85650b4e129a19ac565033a0cd21a7c565033a0d3a122c19d0aca169c1228d8c833f06742b2819e877f15940ce83be8d4706742b283b9198108ae2b2819d045508862b2819d0441085e2b2819d042d064e2b2819d032508a6005822889bb081c26e4307840e0c1a25bc207096d0f2610383c88777081c1dd44d58c561352269c62b09a509361ca824c849f0e546f5824e8d4318ac711469f8c56389234ec5730aee05ea34dc5730aee06fa34cc15902ba05e2349c16502ce05e2347c97912fa292a344ca2d012e13cc1ab4685945e0edc27286bb0d091a1e422884702f511a651784690d0b2afc1ae432f9ae20cbc6b9468394560e4c01980b68d03329c1118ca88cff28ac12480be864328d4190803905f519f6502848a8cf70b0c1648178884728fc37d89e9084519e62a488888cef0924245467597a217a45e740f58342187c10a40f381ea03cc1a6465b89de196c0bd46738f8205fa338ca2f09c61e0421d466f9ca21914729431f833a1594110831304560fc4621431d863a0c7c524466d91d2233205eca2b017229ac05e44ed89da13840d3466b98aa1b6451746698dee1bfc331c2490915197e20a8a3c8cb728ec4e786538f7e0caa2bfc8f711d20c0a005c565185a15fc005462b9c320f6c70d456597e606845fa4207947a39fc2b2862a833b28bc0ce849d040d0e561ca8a348aff06ac0d4454b8afe152c1ff4651806e00d405d4449889210b2327c44907f519164a3894502fd190e0af816112d9160e0bd81a50b0613e40d3464197a203b45e7463f8afe160c0bd463d940624144e24613945e05ec1e58613019902c605880cf07e90286050809f07f118ee20380ad07f1) (ReplayFast.packedGroup 6 0x902506c80502f5282e1f58c9293eb00142fa49f3941227c63f3854a91c30bfc72441f380ae07ca416cd71105a35ca352cd711ae620cc47043f389ea0fca257c92b095e1a92441c629110527be66482188cbf394432f8e5293db317c493454b92de2b944b5441f947e241420f45318a62152a4f3cd7b125515062a0849693cb32c44f246e983c2078c0bc454b8dd2152a4f2cd65198a07f46a749db8df20b624bac971159225d2499c313190d174e189849e87db151449942f38ba60ebc1f682f293a735446b249cd9af624ac6d149c9926200140db490b990e32443948c9b1215270e4e789c4938333140fe49bf8626321c64d407780ee116a2b3cba5145628b45dd867506690efe1df81f8840f135c3668567040d24864908874937b28c43c98106937739444878e5293731adc30d843e936f2814482850c90e721cc51849ab80960b321d0c80b02f613ec0d3426d84da13aa12cc0330059064612c83a10321269e25484aa90bf05ec280c54d0a0118365168a310c1a13fc47a885e934b123423f44a9894a12a24d1c6e70dd205ea02ec23500ba08da4d0cac10905267e51688f50aa2101a4cec9c90b7514a66b885291ae5266e27285e304ed0e661cc817a8a231bec288439983020e623ebca2f0c9a25fc3eb487991ea21e23e5c0750f9508f612e8243047926661aa82768cf3226433c49638df2258a2b4c78d0f3a15a24cbca2f0d7613941ae499586ca11fa4c6c3a507120dfa4bdc279111925e60c2815112ef15dc34e826f1299197646e88d506f918c632e86290c6125a60a884e692c7153c402495d84f214dc19649138ade15ec489495989fa069a4aac8350b2d254637b86f902a21cec1af894c929f237446a837e89cf1efc48384e6929b1efc27345a7860e0fb42d3494791f21092488c835122118ce317863285b314bc16c49398fa21b2a49ac7bf10d9046e098811a89d31efc2744933813602641aa83fd155e18ba498cca7043e32a2281c3550a0613cc55b83fc925f1ee4496c8ed11990e56278820b072a05ea306c1510c1902b605680cf090514d651f83390a6923c60c3817e8c1b28c427f88f501f21832253c4a709511f8647487e091cf1ba416c48e1905605fa414c7390e6e16bc414817e8b4f0b0417985d2896b12d4179431f91c22e4c18f420791e2081a254c8e7095106764708b930b4e06721dccb9311c20ee2264c8e709910c064738300877b239c5c988e10b4e0ef2253cb9311c2129a19acb9311c20cd21a7cb9311c20d3a0cfcb93033d0efe5c988e1077d1a8e5c988e10d4508ae5c988e1045508865c9822083272e4c0c9431391c20c4a114c8e10451002e470800b18f2323a160c8f105810bce47882f29257239c6c8492991c231da493c8e118e924964738d9292231f9c48843118622101a491c279061917062b783550b81244e51683a906f5158639b856092232354504857b0cd9154e504857b0ed50916516856f11ea154c319422591c2239c5c98225095223ec122490f8cbe061c32244638342118c57286b0921732cc63e849e920725fc32b896c920328c427f89930905128625081fc91ff068428c48fd8f2a1b9428948fb9ab612ba478cea50f0e3a9a473cd87107a3622371cca10dc5087e111821f02f9238663581df18d9237e1c9837c917701ec27e88ba913b39146e6889c8fd31b3472447e38fc61fa40bd48c78c9a22c2251c4a303f1231624e8a2e918315e43f4864a917b0ea41bf446782f61c0c23348bb82a217122b1c34706f5085e5c982170ac522d63508d688ddf1bb4377817a842f085c0c98675177922ce043808510dd21ee13c887b10fe18ea458c97315b225c2287c4b90a1e0cb2457c25b0ea608da089c507022511163338444915b056c0b1827a91570e8c1c5837e87230e241c843699ae20da46b948a583fa32c466244d19ae213446b948a383ba08da44ec7451c6107f62d381fc83f3169c0fc42198b4e086225ec5a7097907062d381c0844b169c11244a78b4e129a122c5a704890e0e51a8339071a0e0a44dc04b005922460a3813502fd1ab642586ac911f28b402a85b4910f15bc3b9876a9107022c0418a3109fe1f72318c9090c61173e65a86e307d6173a3adc90907c1197e363865f02f9173651884f70eb510e621c836c8b9728cc2e68ab90b951b7662a86dd18ad22063e38895061921f651884ff0f320daa419cd71106635ca355c65f0d551cd606687350879155e2ab879b145906462478190887310e451a48798bb2156243bc76d0eee292a439c4f70d76120a438c00502fd21a6300861f03791aae36386aa90cb01fc060485f8a9a0fe2365c6cb02891f4644a87d08c9f193c51e48598d6e10fa42bc07b0106191c30a862909dd213648682b88a87150c24b484984ce08ea422c2670f260a2a420c0d90ab520fe51582490e9f28ac072874e90630f2c517482f947625fc517434994560d2455585148f7728fc4828a030f75169e669825b19a106a62d381a90b72312a0d4c1a918c516e662a8c5718862a1c62041db83b628f2277c4ef0b71162e19c858a8beb17bc2fa817e8a13099c28482e890431f2427d817a8543154431d428d85420a3240fca2f0ee21592405c57d0b0205ea15dc90505762712402c52f07fd1fee4428adb110d1fb646382cb06f91f8647b837a8fbf057c12047dd9462)))) (q (q (ReplayFast.packedGroup 6 0xdf2141c27f0d61050e0a18a3284ef19c40bd4175863a0d3417e414392be28d41a3829b04fe20ec41b8a3b12fe195c49e8a2b0eea15bc0ee81f702861f0442e885b050614541aa861b1285050e515856f0eea154451d843706561c9c30a817b09c609dc23488770bca179c0aa8143127e1fec0ba89fb1495250e39a8442927b0b4c1c9837c90ef28ac3ba89988fb71dd43ed47b3947e1bec3d9485f82be10b20e2c1c502f910464a184108f4728ec4bf89050655104649e8876881710442058a48883b28fc378841c88931e8c51f40679466019c51f883913d2019c51f86fb1476273c2dd43738f9a1002176c8f707521c120e1c393070d058e137885e80d7058c531406785a6019c488806b146a28f40e188ad07a21124176837e867f0cfc216406b80d60ea45164067946a070c51d806b14ea113c516805500ce28f45158a2d143e195c4bf83d1145626ac456837304f6078408b8519034229aa53ac06b075228b2539c3d1134929c60cc8c2c831703ac0c54a6f819a165a535ca2b04e202f424e8039087605f403f834094d3139413b80cf08d1070e16981c300d628b448883a906f5070e0e18a2a88ef11c423b8acd146523fe104840c8a17078c0394499893612641a641c380d62984516406b946628f40e1834700d628ac4ed8795147625fc2b787751176142c0f483d10cae077420c835f11ea154420b825288330604271827b11fe10ea20bc8990a3e0c3440842539476090421b836d06ca186c242817f0f0e0a5a120c14d02fe186c39a41ed94121ee446641c380d609042858a33106a28ac46a856f0eea22ec3ca8551147a28ec0f483d112fe0a6c0ee827f038607dc0f68938848309041e88a3c848328d4169844f02be10b4176837c83db29a451d406b84820b4c03588f7146a0e4c1bf406b889e28f41e8824105a629ac456842d068e0d0c19c8a3b12fe195c51985510f2a142c0f48a3500a2287c217827b03c204a428c81171372068453686b104fe1fec44587cd04f21004533806b082e07b412984188d6328ec23f83fb0d920d943e686b1061a22643224a6d814e02c421f4a6b84820b4c46f8a3494d3186c5338420848309041e88a3c85df13b40bd4241946a0b4c51e8393032216144768a330aa21e5428581dd1372057c5308249048218b4203826305de10bc08080bd1221299e08e813508e10d4613f830e8697015c02a83f883870d441a5840c832310cc0c84199878a27b40cc88e680d31e54175404f945a013c0e1406780ce01a418c4a6589721c9c13c4a6382b605e2285ca05107228ec4e789050d5e28ca028c0510a1529860af826102ed20ae48286ae8987356c26384c31ae235cc4198d6910561a840db86119962086210fc74710e2087a136c739075507ce13681f289df189430884ee8c3b025430e872894a720ec41b8a5304dd297e105890906be294e516879514a526ce0ec87de92d726cc4d7896a94bb35fc2644567974a28ac5168bbb0ace19d4520c4a307d6288a414ca23066a0fac251475f84c21d7a413c827105123ae1c9837c87170e2c1d283808e5f1544445442584ae2902167c8eb13d61e7421242a5859e0a9229fc53f0e5d000e0db8003126115162a282f894b70f34444c88b15aa2222505c9ab04f912862508a0b03f9140e04a8502849b37341264a598f4a35a252bcdcf0499295655c82f88e531b942b0870c8b8b03642e241f786ca273c20641bb83ee06ea361c72913811b0636086c31495294e516855111ea02841d0467995aa19e2528c5390a92117a16ac53515420b52527caa10819293615e83669087241c4214841908228c2523c193078129166bf892694870ce4520c38d06f90b5619c82d48fbb28c43f2815110121f7251cc63f0aad269624c89a4946f242437b86110c4a1112443c6e5110d28a651684ff0f361822513ce29096128966de8dd0928f27ac4a34a2398fa32440fc452593d614924fac899111926e624c848d090925a633389690415266e13c832c92c7026404886ca929b15cc4b142bb939e27a415d489d913a39623eec6290fb91aae72886ab1ca51ab64f4863c89ab280c26a86ac8a1f0f3428742a586860a92492c17f04f2117a1cac57700ea0e523d0c08100ea1e821f6c3ed1459044e0f28013022514463ba851090af07743e144bd81161bf442b42f58022003c17a422d897a08b20e0c1c1045912fe25e84be8583070425f41f7858207da264c925099124a64928da8924f24946d341a9835224a210ccccb0431239e63089268577281415d45838f72160a1a0c25b068122ee4cd8a2a915f26e45174843906e25323e5c07b0f951b9e03a88ba861701d4185468981021a22298c8430a6118c637386308a5b14b4473464783be22ba231c463147516f632385bc823f068408f40f797a22f3c4fa80f694430ce41c7855e87cb28cc2a883e4838709c40e1408d8f2a18ea03bc08d00ed1a8e46d873283f31a8c0fc4a1f857a0e4c45e4a1d8dca1daa50dccb1094128666d78db68a0728b404b850287730ce40ea41fd877207f250bc5750af205ea50ac54708bd284e18983e68b4f0af41a943af87760ebc2d3492f91aa15c449749218202101a48fc91f124124ae6be892a860f161c3dc42f39c620eec72283071cb20b04179488394621e6c44140f197a203c45e74a118fe21fbc3984a0f84c2) (ReplayFast.packedGroup 6 0xe72032c03f016d01260328027009109fe0ef827f135a11ea1d0c61b03790dee12d877504750d56516835502fe151c1fb4361945a13e42c0836086e717d41fa4353945e1e042b2434b8c4a17220e3c1c703790cae12489b2864b15243fd432192fe28ba18ec3f901da177a0bcc68302f10c6e5388a2e863328bc3ba86490d090c4e51f8a0710961ecc57384228293187c4e88442828305040a4881c861f261c51d42fd849212440ee87d285e307742488058825f04cc09781bc85cf22844548a4a851f09fc4f4847a851b0a3c14640e7945600e407380b8857707e44e042ab91d20c32151c8e905550a1e6e78744831b06345254269990a28cc65085ce84bb23dc476838084a305441d041fd80f613ba0fcc2170786312c4f6890a836739741dd81b283db25fc4b641c9945a0ea444741c5869e12820e1cc9303f106ce25b84b5037505d61e883fa82b723b4397415798aa315c51783f1146207240e2415391a61cca084c2170786312c4f683c10626242c63e8c9103f903fe516827f146615441bd40e1944e396a067c4590b2900be169802e8113161404440a5906a24b2051c1790dd201da044c795143900d62c288fc805f28ec0178a3f139e00d441c87b3146501ae48e843a807b0c042654037930a1a8a017ca33007a28ac51a8a3b122200bc1e88a3c805f113c0ee802f12fe195c3ba80350f2a1f6c51e803707520f742b1841912a100de37c86f702a21e543048a5309f62542017ca2d00aa0ea403582670f26057c143842d06a60b9c17883dd01c200dc18c889b068a0d0c0178179063a28f2035c3a912fe195c0358775006a1dac1ee856312a2106451e406b889e15bc2bd8a2d12260ea4456834506860dfc03583d1147901ae2b78a2d0aee15cc216835f05e2226c4bc817880cf0e4c13d8366807b00f45308a2c80a309a410d403d807a0f4451e403d80ce28d401e8a3b03ba153441d8183072606442278a3d054a01ac216842f00a220ec0448075057628ca028ca7300a223b4519857d0f2a1be44ed8249092a29840bb80bb04c62482028c183147a0a940358a73014900f651a8a3b07ca00f402889cf14661bec3564051807a23b42c28067146a28f41f28051054a1ba42278657147625fc01a80cf014606140ad81290a32045c4b0835f12ae24bc0f681a109da233c4698a3307261e542a88947069603fc2a8879500d2028427c843f03660c9436a89e30211028e5198a3d146a014403382a50dd200d401e80cf0a320684227815b085a0f944768585030a07b449781170cae28ec4bf839306421e542a8834b01460d9443082fd0909028e05180ff875229ac079c2a306360c62067c051054a1ba453988ed0b0a0f940c8839304f605e40e18a4d053601e428583a3074e09fc519829902ea1e54203870504a203fc334892f017500f60338a35147a0f9402882a50dd2113c32b8a3b12fe0e4c1908035143e00f40c2815b0a3210b40d080cf139e241432d85810145033e0338a35147a014415286e9007a056c53980a583220e4c0bb88ab04ba098c0ba40a3947a14640d08129030a28ec079832b0eee1db43df817b087228cc3ca855102a6028c052843f00d20ff4099815511ca055c0678279121e0dcc1874153887213b4487840108061f3413f830f112e054a1f2c393068e20d41be4153946615443ca850d0872054c53385d106f718ec0844351826a29542aa42fd84fe222a176c5fb0dba05fa141c7710c3e10f2120c5390e51088e3c483cc8287180435a40a98be625743374035806a281451f4035941200d41e88a3c806b050c054803514c228b2054ca3d015228ac169895f12ca113c456842d006a28b41d4837f147628d4178889b04f606144bb40a994560b4c01a8a2d07520dfc4a78a3b14561dd4169834312be259422788ad085a0ce41a389530cae02a451a82f1113609ec27381850dd2146420c8223092605ec099852f133507de3eb893882870b4c01a8a2d07520dea054ca2b14d100d6502803507a228f201ec2d300a209f201ac0350286257c1698a3b12fe28ac3ba856f1176195c51981dd0a6a00f4054827b044623d42a88795147615bc3ba8241082d00f6515856f0eea28cc3ca81dd0a6a154451d88bb053607dc13f8a650fa21efc01e84e30e760bb41bd425394661cec1f240a985a622b44a685510f2a28ec4bf856f0eea195c47a8181147602a430d861504f205ec44587bf04fe265453240a9947610ec1b6849d0482226c317403d945615bc3ba82e310ed00d617e88ad146a014413d83430dd2113c169895f12a628ec4b2842d0726287c0a1865700ce00f451985510f2a113c02882d3115a28ec1a18a0112be10b4374827b0726019c3aa875106421454472877104b6113c51e8519025226940d08439082200d201ec03d064202a447b837e815328cc2a887951476195c28a80a9147a1efc28c873b0342028421d422386da068428c8a3c81e728f428c81290342124c21c80cd0266243c13c840108061f341a840a98aa21e5432b863b147a094c28c81290506176201ec18510160dfc34488f70f9a28f428c812903421a9c2008439019a09fc2ec8644806b28f42008403063a11ac24d8273006a03cc03f803d044602a228aca330aa21e5451d863b0e0a28f413f851902520684364890f08710c7608b82a302f90bf61698a350726)) (q (ReplayFast.packedGroup 6 0xf121e1c2170785064e0c983c488cf119c0bd41f98ae21f720e5c075039507160fc81c483fb1bf40fe425184a228aa099c1dd026515ce2e68a308a87217451f4367857a0d9a1efc12907bd149e48287048a43027432240838116020a1cac07b0729144641d854286230c4451643518a92224216cc84705b10d3e1a88a32865722543e2830c863717a406042c1858e282a0e0c23303810a4e38487070559070637781c08287050c51741998cc21d520a1c4ef001606645198c7d069e0b0425f8cbd1922173c18d8143147e0f4c51d4199991208cc16084bf197a09a40cc8cbd05260cac0d58c2c86570cac4154293940a28fa0ccca33052628fc2908511177a064c0cc8c2c86171fac18542938a4228cc6488c9f196a32a42938657177a15bc3ca87db0dee1be438a87130e220544185873d05f60a4c381876a8a4f064c0cc8c2c85f70bec5184521974e085c0cc8c2c8a3f064c1e141438636050c32b832b0a3e0664616451f8326085c5de8479174d14161af83e0865728241498193033230b2149c393177a2eec130817702ba056413d827d070219ec06a850a8287195c518882b0786064c10b8bbd174e0a4c23c8143147d0c6e290831b0dca298451f850514c228fc13089ab0dca281c28f8193042e1e145de8ba706561e54000872b0a4d14162e489e910aa14142dd431b9776064c18d4521946220ac32483c30326085c5de8ba708f214845028a3e8a43050c518451f833230b21e9ca05120a0f82185c4fb0615050e50483930ed2264c3c98bbd177613fc2d388f510ca147c0a085e302fe189c0a14293940a1dc437285210cae1a6c2b9829307a51d465198c9107d61d4201aca0900691b6e39c84d88b9f322c64f85ce869f3244519800b097608cc1f58c7d1911070e1a781c28daf1b5c36d83cc82070e4c163837e816702cc08141c39482070a046ca2d1016023240dc03f087502ce059881a912314e439c889908bd223e7288e53128a1b1c3518a2e895f12bc4f3413383be18e45194123824604cc1b6488790aa28fa427c7e7109e235446645c18af608d20eac013001a095c0ea44a58ee614ec2e0445193ce24ac47d84a486cf0e4c1b3421b88a2086a359c4a307f61b744e445f980021a4a0e4c6b303910b6638082d888b71acc22d442d858e10b22e6c87315821732268cbd1179e03bc2fc84d0852718a414947478e8e28ca20eca3f1072107243bca2f12fe06f243ac29903911b361a38839081906ce36681b290cb13fc3cd87bc80e7076403947ab89fe1eaa430c2610655217e1c982bd117921764f0899c90b724141d8484381ca2192415ca3118820fc43c446ef84d227ba2f6c5ed08bd111e448836c844728cc20c87970445110622084471491148e377852287bf04ac1ef8328900f28bc271846885cf0b9c6e144c594761552260c4c1098a23ec6b4462b8c5628b2129c62904a50f0610b83c08fa728c427f879b0fa51f7651884ff0f3623bc3f387d38a3e04fa3dec5510f5723d42ef44ed8ee614ec4ee84ec82831f1c0a0881b061a0d1c1cd479f91d628d2396c8350e591e2662589ec8f0b064c10b8bbd0ae22e9a290c7930a411c96241872508dd1dee41a887486672844199476b91d21f2444244678f8a1ef42334755932627c23a8cc9f19691d2e49d894114951d0e07889c88e670d7c0f6472f91d2165a175ca2d0f360baa393c9890f12292a0a1c64902850bee4c982fa8d471b7435144278df6109a382c97f05bd154e3ba85528dab281451f40b381662092364ca05105516862a888ed052d154e32b85528b3b068421d45378b421674196451586ca103a26cc53709b1072e517897f09c614520e3c1c71492072c0de4435940e25f43bd88d7139610d22f3ca2d0bce2394203441b883628fa030c0610e850b9e1738dc48d6b195c3ed42fb8f5628c2015c02b05f513662f088991429103e3c389e908fd02be0578409081e04920d9ce4909b206ca238ca2d11ea01a213fc2f904fe11c2358c1d90f851ab64cb835b14551a9e2b0827914a205fa351c5fb11e2055a344ca2d09fe23d43cd855107e9198e0ee86628d0b05444b8450d86be143233cc5610831106e482841a8ce31f1c3fd46699462264c439465b945e28ec30f897f0b2a0f2c4a1423984ce1e4c11c464584f21f1c41a82aa8c4b12f40bd42f1810a0bc220dc9d1083518764c4898f0b5d1746163885e8b930b1c46f45959476187c4bf814689e3154451944e189c213c40d3402f805e28ba1fbc3f7065d16162a4889913d220e433c87788a3327a428c45558fca210a1b1ca3f149e0d8a28cc839120a270a28aca2f0a3610ea18fc31f145d14062e38a3289df06a40d58c2c82d3066c0b441f1945600fc0f8434b920e297a0e2c1c50211019e15e806684a329a4517422b84160942041c083069507e611581f8857708ac15d44ed813a1872273c8070fb9128642586ac872b02041ca4149829228ea0bac175147912764c988c686a304741a8449594e628fa034c06914590b5616a8a3e890b269451f44798f2a221a23ac9b9147d113e04d8962883728fc2138ae10835108e23a8a32883328cc52a8478806f1e1401b421f8e96087a20bc79f128d0a961eb82a4882320ec4a6440390761402089c00f022506660cc8a2e87fb0b1c52143fb803a00640ab43f78046007c0ab43e58c9a) (q (ReplayFast.packedGroup 6 0xd9c079834506861a6402740ab945e1dc44bf861f0cae03344ee8a330482027c4958a2f0cae207c4838909146a0e4c50f82bd145a0dfc2a8879502c623dc050409f945e027c1ed897f0ee2187c32b80cd13ba24ac1208a32813f0224519809f0156104449440ab946602ac5178657103e00fc1c7808504920f8a055ca35145e1dc44bf861f0cae033440f81f50726277401f882703a21b3405587290f8222543c240ab807e092407e409f94661b94517897f0ee2187c32b80cd13ba1554074840311ea154404f853b0ec209dc386872906be052c222409f8f2a154447a8a2f0ee225fc30f8657019a27741208555103e00fc04f80ab101628d418e8393017903a64ee8a33145e25fc3b8861f0cae033440f80eb01d214ec2d884ed0d221ca2074ca2f0ee225fc30f8657019a28cc4ee8241140227ec372818b013e03a462189930f261a3435e86010832148c3e3873d11c62072074ca35145e28cc6168bbd19220fac516864112fe1dc430f8657019a27741208129145a022451783d3146636bc61681ab177a064c2e6875119220f9c1f584bb174e1f6c11680eb1b3225fc3b8861f0cae03344ee82410cde062c4fd8a0101d228246ec8e3d1d26399471481b282971c6c33840ab91ea242451b817f0f821f1c49b814b01562b5c40e412983262e9c1e28c9b14360cd441f81ee81d702245048a2f07a607d42c5853503c607843c840e9862a1b4417340ab91ea208a044ca330b5e03a40558a2d080602242528581145e187c3b889dd0cae25fc066824106be24aa074ca3f13d21072055ca2f0c3e1dc451e844b00a227742d78a33146a0e4c163865712fe062c40d80cd087609040948a330ee2187c4ee8241146a0b1c1c98a3d07a21b9441a88e902a614840bf85610e52062427681190da6088c0c880bd03d60c3407580e9015e02ac3e68499080904a6455885d058220f44568129110205fc30085dd036902265168a330b5e28bc04482c7146902263b886570112162a252c9dd145a1e542a888f508e20a84188809f0b3e168c2d484ed094a1a4613c86ec8b5f16bc51a4241813609022d7ca09146622ac08188f703ea0d1c4a98a2f12ce257c4ee88810ee2187c06682411255148e51986e50b5d0c1e3308a09145e25fc0c586970d2222c42a5890712121fc418385228a53153c442418f8076063c29446038f2e180a36cc4f50bc61ef232ac6550db113464f384d1095d17ce369845c882b394472985f3082a03da204c40914911bb63e0886a82af17ec36e81568d2b1bdc44887048bfb2f442fe8bce8367130410383010365151633089930a9513465168bbd09a1005e00b88d689a313441df44eb9aa2359425744df99521d1c6534023804600841b4444d81220254352429f8136027435242898032006c1b442079a8e1c1a04fc09f03eb28fc378869483df17ec0abc87102ad027e0ee809e83a307d40f781d083e7281442d41f18e72151206fc7ad1d26081a04fc1f3146a28f451787710c3e25fc32b8565019a037c21e809f03e213ac14f84df080624841af86ed0512046422644df955e28bc32b87710c3e28ac4bf881b019a0e4c26f8921146e209c05e8363068e22042fa86a683e728bc3b8861f12fe195c06681f28feb1fd43ff854a83e7037c0f9843a85430a8451641f3813e07cc0f844df940a241426f49218aaa2482419c27911111ff66b988330ff21ff44bd492b947628bc32b897f0c3e16544a1489b945e30b42fd889a88a311446d14695940a106a2d7c5af08310eae2b083aa806313444f3402b806200aa06fca2f0d2a037a00bc017002a19ec21243ab875605fa173c2e7062912864e884a080a3126c1d68050925328bc4bf861f07c21d6c4838276924f17ec0d844658da61192383cd4f0e0d248627d81628a3724cc5094277945e146c13b42e78da60b9a489c7f508c9243e4d382468e0f1bbc383484f91d2213a1fbc49f0946351c51a84a907ee0892485c839138923f619c838d14991d163a28e30836736ec2668dd106621eb40d948fb8a221802478c0bf1469239e07781568ccf199c4b648e58ea231f413448d7947e1ba416a48cf8c9226f2463c8f5020918b60af862c878f35441e348bd84ce1e5411a42a18f2a0a82079c45500aa0ea40794357945a15bc1ab48ab858e23aa3edc6410fb6184464d8c2d07890da61b48a348993297444884c89153085c4158c2e91430fc444dca470ba51c2662087088e0f2914383889191f63592432c1ed147516e612d8771046d06560ca832c80df0af451a406d80de01b210bc21713da239c2dc83c090bb23dc1bf485584c208d2413c203041202da2f4ca2d016e03042b785e906210e7623d8a3b07b60e723eeca130e2619123a2c74507d237323edcc2d03251f16616849e8f4b151c4fa478593ba21ba141c42f0f4d062e1418a2e80db0804036818a8ed723d43fd473d904e1582389cc910ba51c462a78a32862f224c1e683170da211720c9c19313da239c2dc8a468e13147c62588e7105630bc5234229878a30b20e0c22903811c1e6c089268e0b360449444c99b02132237bcd7f125113063d284c08ddf1e946b546a18d42130210cccb30431191665989c089df13bc64445cf89de322a005c4ef001506a60d48c888b9b06a464543e78352002a18fc31f07cd127e18f849e878b0c7c6434217842e) (ReplayFast.packedGroup 6 0x191426f81b082132ef45168ba51456286c08581088167077416a405d87520c0a00cc54705c9005e1d1837e801328c45158009145228ca004c017001228ec5198a2b0032235441a809f145e129451f8a31147a0f4451a81dd05aa0b1c0ca834506861a4c15782e6803328cc00c8009147e005c51784a503ba28ec5188a3d092a0f446ad8ba5078631f40d484bb04d232f44f78c85188230b41e083f10fba29640e0823305fe28ac51a83e91bb20ff41638d991b5e263410384cb0b5a1eb41278e3d00ba28fc61683c118fa077464885d3058e26346d783fd1b32376424a83d107d232f41a385630d9a0a3c3f08e29075a123c3f485290166397413b8e591c8a38c43a68db71b4613ac25184c9036e2ef42a8867080bb06541a283430d26228c11a805d049609941a6842c85cf1f5c0f8c95d02fd06565188a2f094a193414787e10cba165c35b845c81670dbc19b86ce802f28ec5d283c318fa06a425d8269003232f44f781c1001228fc0ee8c85188228c45158a33147a28bc61683f1094a25fc32683c10fba005c46a8755118212744fc89ff06be242429782d5032a224c44b82790d82128200bc3e91b5e356c52c823305fe132c51a8a3d1cca376400b8d99040e38f40f084eb192207c471480de803328d45d283c318fa06a425d826903c628c451783f1188230b41e08c85142615ec11682331466030c51d8a2b063228f4514841107d2002448880b3002e2ef46cc8daf0602132c64885d31a8e15d471e8c911b5e005c6cc8bbd1bb20fa46ad8c7d174a081c2d687ad049e353c6b2858109a2368c6db874d11c2136c714874d05ce38c413b8e45082e396400c85768b0338f46d783e909d6368c6db874d11c2136c71481f489a3279c26885c70d4907d63a682e71c6209dc722841703ea0a24487442d888210b2059ca310cc2264c2b788f5110602ca2bfc5730b2d15ee38982188a4b1f440bf44e989d6368a004c009146628ec50286fb0a3100265198009145e129651889930c9a15ca004ca33094a28ec4828a31132628ac4e78009145e12f432683e502a2211c4f487d10a9e22242c282790c021282252ca31094a28bc51984e90a4a099c3268669145d14965178a3105d219944ad857289d300245188a2f145628ec4e78a35058e20e43e88a3313d213a44a7858511ee1564300861b0a4a099c32681068a4b0ba4332887689d3273c51788390fa227a4518844f12721804326845d945e186c5188627020e06f43ce878d130a260c1e68889123e1c6422e44a5947624145188a3b145e28cc25e89cf107227a44e28701120a05444bf87d8852f241414b43378f4e097c11d410b8bfa1d0a004ca311456002451d810b14061f9c47485550eaa12940d2410b945e28c40048a3b120a264c1f282cb10720c0c47b810a84ab0ad431c41d581e2070a004ca33146228ac51d84e9145628d451d8839058e15fc12a81d5066e1a4c1748267145e042c00444e9854e28bc25e85250fc613a22bcc20701bd005e51f8017148514d62b787990a6915de63e888f0cbe1aac0788501077d15d60e28743143514d62a385e10f5507c663e888f0cde174c28084a283971d347148e3103e214a417381ca8943186c43b42b3932624143f38a0312fe0aca14bc97f0c9a25ca085c7e50fd628c43268993146612f42b982b513d205442a784a1052e222421188030216046c0bf42259a8e0892059c1510fa5002651989e9145e28c44c9890512fe19343ec86690012169408389f702fe02cc2a485bf0f92222415a8647114e227c16288068a5338f426d452591821892291c54f111106c60d8849e8a430e941bf44dd89fa03a20fcc1f91779133e16383b88447376411144c998fa128c3a181c289770f0c4544035806a28cc3c544b794b20bfa25ac3cb076112c648281ec894b15d439641c98af21cb2082c9e9102a203c08281c88837241420d86f303d912864f4852889331df451f439593f20e520e6c1cd02fd11566168216877739941dd42ef8f720f2c17743c9832239741e444459476241c3294277879209da20ec5d311ce1f1220bc9bb07d22272202ce290bad09de0d9827687cf264c1f243e3810605fa0f0cdaf040e16b43d6824f1b4607821e2c98f082d0eae1ed886485df18fc177439591a61e0c3114335819a0eaa18fc50b018a0a42183c89505ad0846108869485ff084426441e19c5236bc71e8db703de1eb43f484db05ce07820fece3d14ae1fa426d81b5037606441dd8e5f1c8a38c41f481fc806b00d433142e79c7a397c7228744806b00d451d42c18f2e14920f0c1b503c109de0c881ba8483064c61640df899616b419880de83c309040dd41cb83c2072a120c3bb032108ce6a386a0845f1f24082422386621eb426b87e903c239740e5c1bb0776072a0fecdcd045d07d62588e5a83e30bfc72541ef9b7a374a0f5cdbb099d078e1f382328017002c11941e19d2213720e5ce91096906d674984dc83673a4c25b41919d2612d20a9c08707fd02460488240829715ec42741298102072a07ec6eb094103ce0f88a3281d7022c0fe40e98aee1952061c8cf146102ae037831e813f025c29040898fd60e52037c217078901563ca856f0db1005e1648016809f082447840418602133201ac09f147a11540448a2f03ea28cc0558035060e28b403783a900aa01042da80c3146a))))) (q (q (q (ReplayFast.packedGroup 6 0xc2c16c83f281d727a40bd80eb0c2a29ba0fbcd5b0486092c0ee83631c52080c24681fb1922239463e803b194e27bc64281c1098e326c18088a50af10726094802104c228ac517805d05d205840ee837b13fe27e45018835145623544bf805d03ba28f418188cb06c609441b289390c3604bc17188770886138c36886d31212143a094c02104c228ac517805d05d205840ee848b0486092c5d283c3185a085c2e686211cca15541f48daf12fe32f46cc8e3d147a28d41d8830307b624144848363053638a410181fb1922239424d8c7d194e27bc64281c1193622942608301009637641ee83a5040e1b3c06f404b8fce15d40e48702804328ec1368a2b1466104451786570aaa1da43b282b9146209b43b2876900ba07742aa8a2f12fe28145158a330822195c3ba8a3d04a2012c1b1802106ca14ec30f876101221c341af844680432e941e1805d1456244461682170b9a31f41348c85146628bc32b84110aaa09b43b487650572310c1e081e30eea09440ee8a051bb228f451a836307ba38a41b2848d091e0ea41d683a519220a0c64d8e6502522e94616821718fa321464d8c43078225fc515802106160e641af8615038e31540a385d3036e286a094c129055e0e8c30841299b3208b411983011ab60fa46cc8d4703ed012e4bf865714561dd402e8a3d146a0d0c1a28699025205ec0c2861504f619ec21d804b118a00b2094c181025211e413d42b98f960d7c144c2b902f509b6519826d04ae28ea136ca3b145624445198411145e017451e8a3503ba09b41638495131a0a0c51884e713261374286426d80ba28ac5198a2f03ba104432b8775147a0f843ad826d0a0a0f6c0a88181011204a4074854b0342186c48e89190fea2034409811304f2118413d817f051e0c92141c2c707a20774130844b0c5a1f7c028828284db28c4273854484af20e448289cf140a1aba111c27913ba1f4429b86a683ef36bc38384cd1c7a132414480de83ab09e443c88751111073e162848283972804160410584de1a7450640ef945e25fc4ee810480bb28fc02e8a051476017451f89cf10721ecc51940778dba17ec1aa405d946607dc02e826d0012098451f857714560fdc5178a3b139e20e4099837b0aaa0fa463e8ba5078606a465e8c2d042e070413489ef046625fc51a8daf0c1e05740ac8161140637647328d5b1c7a073c2c2863904aa2ef438084e30a5e0b8c62186a50782351c07788b51a9e12dc6b284cb00461a542d687ad049e072c6db8da31b4a3664254842504ae075433d80771c52197c11143f78c4200220ebc6eb0e6e075a136ca2f1476187c51f89d114561e042bb8a330dd609b451f8a3b13a22ba424c885110a6196a0fbc1f7145d0e265158a2d0cea2eec6ad8ba5044a17ec1fb41f7946628ec5158a2d039f28fc4e788390616155412a41058a76073c4cb814480bb01745194017857a0e2400b405d947628bc51f85810b4a28b441c89cf13d216ec0ef810503ee129451f8839139e160408285a5145a28ac51a82bd00ba1f442d388dd089e1804326817f0c3621da2d2ca2b147e273c4f488390b761bf4380839883ef19344bf8a35057a28ac2d383a900ba09844a7837b0d5a07da082ca2f146228fc4e789e9107216ec38086fd0aee2ba44bf8105145628fc4e789e9107216ec37e87010731041651686210ebe04143424221974a2eec11043998aaa0e622c0ca3f140615de51f8a3b1072107c519457591aa23a43f38a171199072647481c88a0328bc3c08500872f1efc1cb44b592fe12d2237c9a108dd139e3f287eb0f261cc427380088a5f264c32684bd02a20e7a19bce511ca61b1c7288e53111e251419b4003997a394472989450006128c648822e896f356c25b445588aa08a465e86c28a0319643b042c191e60b02268c3e90e9913266a78d6513ce0782233c63106be119a117ca2b145a19d411742b98c520ae2232c74b08c9008663e8bbd18860082144c289089a26ea0eacbbd145a0fec0ea44af80de326a250c5710c0e170217fc2ff145908d613086990469127e51985490e72108a23cc1a1022511764848666885b082c23c441d943207ba0f5cdaf03d5105e3a385d487e703ac0bd42e78d020b9a1d1c3fb13910dbe63e8c2d1922127c5198a2f0d66288a0cacdb703de295c0ca430386860d1434c8854829728240a5422f974a2eec3e24031945615bc3ba88ba804730b45178bbd145a00c401141b191ea214411741578efe296a077cba5044203bc63e8ba5185a085c6428a2f0fba0c0c04d81568043008404d85010362286a19bc003077d06c66168ba51456226c0d8430398fa2e946168217190a28bc5158221124e1f72179c56f05e50bfe2f183f285e71e541f64109878631f40d48c2d042e09a46428a2f055e18440ab80ef015500866168ba5078231f410b8c85193628bc5de810907f61b740ab89c90042107450d4109974a0f0463e8217190a326c08442239406088a110cc7d185a085c6428a2f01560884452868118fa1f7445282e78a02055a011c9e7095e008c14f86a3144506563f48e5d050e0bca084c5d30211042e63e8bbd032632146488c9b14662e941e181a904d228b451586110432042c24f40f198fa2ef40c98c85193628b45d28195114a1914002893101e2127a157cc7d142615ea0cac193190a2e945158c9b114a) (ReplayFast.packedGroup 6 0xa3c1b186710406158411f82670c1501f60048a2d03ce28c402e81dd02be22f403e40e186be196a03eca3d03ce28d4518805d145e28ac51d83e91b3236bc004810b007a38a41e882c70c5a04bc6ec8331145a19d45dd8ba518fa01f447a855103ba0f0c12085cd185a01bc6218d5b1c7a18243058c91045e08640d9828f068e0c1c0db8a1b040e16b43d687e909b603842aa8a2d0616104439d824506be020c1cc40e1997a0dbc1c489d30956091c07082871b6e351c22841b3974a0f0c5158009145a19d45dd82410b9a01bc10c88f507d215446d78d991ab638f43b586710ff206dc6b98a1b1a8e081c2ff85ad139a1eb46db87e90e9a136c2eb81f503660cdc0dd8e59079104be51688f5145e0c3c5158571013e1f9c46a883505fe1cb40f8896712be186c097843883cf28ac0048a290005078626b85ad033e1eb40dd81d78fd206d40c841c59b6e07bc3d687e90a52067c0dd8191039613442eb419d838a070c6a8819c8367397c0d941cb9cbe0eea0dace5d077506b66a886ee833f39940da41959cca12ca037c06f0dc5058e49986e280cb019451541619422119a088c255147d04261e883aa81bf27fc0fd40d593020e52028c45300a1000e0018a3b00ab28ac0048a2d0aa223d44f4890510720b642aa8a2f06160e644bf80ab07960ad4041861513ee27f40de87790b0a1b5c2ac4021945e18543e88a2d0222033439a893909b2164c38b85168007008402e8a2b001228b40018ba5177619d451e805508a9008651d8a3d00ba00840018a2b001228b402a8ba507862eec33a82410b9a08a43718cbd13de078c07884b703ba0b541f48d99040e133429d8dd91cca356c2aa89dd1a8e1324226829f145e158418587810c3e268c386405583ba0b5451d8031945a15bc23884fb0aa21e542f381cb08061b9402a87730a7623d42aa89dd09da058c216824504f2185c4fd87c70f821f44386886b068e1cf430e88dd0fda2092001c05d000628f40ee82d4800700240858a3b004237645d283c3177628ac516867504821734621819f04521b8c6ad8e3d1b3215541808003044228bc65e830b00620bcc20880d502f628dc3528d47116a29140844003945600245168021147636646ec8ba507862eec33a82410b9a310c0cf82290dc638f40018cbd00aa0bcc06a82070211000e5158009145a008451d83e91b3237645d283c3177619d412085cd04521b8c7328d5b1c7a27bc10384cd1b5e07842758109000638a406f410b98fa2e941e18bbb145628b433a82410b9a310c0cf82290dc6078c07580f1197a015417980d4800728ec63e8009147a39447298413000504266d783e9145a399402a82f30cde38a406f40f1845a08ca075c9ef038208ca06ac2af07f627240844021947601740ee802105aa28f2055c30b06be12d203ecc2d015500860108a2b039100860048a2d145615c44778d9905fe2e941e18bbb0cea09042e68c4304521b8c7328d5b18fa00845048cbd044227bc0e08233040e12dc1f484cd145e30b46d781290b5a137c2fd8c9106de08942758da5095a12ac126824f02c100860048a2d145615c447787e70e590026519802100ba28d447e81d70042017451a81fd07fa290c19c838d05960b0c00481e7145e28ec48283d301aa25fc4828a2b0f021edc42a82350336190c0c18501135e01f206ac3e7146101f64bf855501d500260eb81fd13d228d402e802114860b2416182cb07fa39941c683391bb2356c71e8a3d174a0f0c63e8a3b00121ba40d4890500fa0ff41e98a2e80fb32f430787b7145e30b40cd86991b5e0f74245821703da0e7c1d983b5035a01f41d683a501aa090c12581c113fa26bc4c98c9102160a640628bbd01e21b3c22d8889188608cc5e7836f14b212dc3fb83cd09d635cc17b866b0422129c0f58da5083a1eb412784d7032a2e946b98d4707790656714819483fb07f40eb80fd147507f63f381d7140601745158a3b001224140ee884b11d228bc4bf86430942215446684350df626dc2a9860311a21c9c4e389df138907ee4c882ce83ef12441b141e783ca079c33d8a4283af008402e8a3d03ba0b520e4c72b106a235451787810a762774280897f03921f441af844f134605ec30983e28393277449a40e19c7a38cc7228e5f01c209da0b0ce2903f9008e15a8518804328ec5158a33145e00842528a311326008c3268161145628cc5178021094a017451880230252155451a834710760f741d480090e6214020b0c16100121e04111856482c328ac5188a3507520af44a7893903e2275c4ec888111e6238c40b82c508dd04a646a809f106a07c2011ca310c9a186c35b8876804328bc4bf805d0042077465e8a331b3238f451e8ba5078628d451582611b5e0fa43108c2d1cca085c2e6848b06f60ba4125824302c204a40e48dd906060f741d483ad074a1b3c0fb8839139e26c43e880230c3e075c19a4023804201740ee8a2b145e30b45d28a3304c20dec1748161039228d418183dd11ee28f471e8d99197a36bc1f486211cca085c1e185cd091637641d483ad0486092c1d286cf03ee20e44f480230fae1f3a011cc430782273c3e8858505da356c63e8c8504d207044f782330602132c3ee82070b5a1eb412784d70aaa0fa451a8ba5145638a43f48d471cba353c1d78d651cb23914718874d1b6e368c4f380230d4a)) (q (ReplayFast.packedGroup 6 0x28bc01a8a310c9a264c2b9879b09fe23d40a0813f0d4e1b6c2fa824911e2077447f40ab8ea228b45de80ab0c2208b4119803d03ba10341478e29041207e41248a2f12fe00d45188351093e03b4149802f11e107e6352866f1a8e01ba010cd9913de08b4119803d040e16b43d6824f0ba6128c714802083df20d44ee81ef0a9507d65178a3303d600d4518864d132615cc4f4883904f222242a7852f147507be13c88b9028a1dec29c8672814b28bc01a8a3103d628cc51d8a3f13d224144e880a50a5d07ae51a816703d60594215827d006a28c4517864d132628cc2b9827b085205840ee828e827328bc4bf8a09027107ae519878a8123187c3b88090838f28b42ab81c709fe232415141e79462040c4c988f70afd06ce41a89dd145e187c3c081b2839b17ac0e641e18a6228420ebca030835039e12480e683ab021c2d58064839328bc4c186bd087d071e51c8a2c838b28c4300817f023a074a0dec55113d216da0d9c8d5076e24e20cec7930dca28244bf819d0a25013602682f4835b28bc61688a0833b28242c485870665062e518864d0e420924424416191d22552010cd9913de081c01081c482af0f6c1f28a3a819b28c44c980cc82ab28bc30c885880ef291c03b413994661e4c3728a2f0a26161c2c48661031614340b0868b0cf100c60e18030825f28c43cd810681df1a4c2dc40cd89761c240fc8ba681571c246208a31145e30b41f88a47137d029651f86f510a610c2005c4ef0015020e2e7800a80ef146c3898644803328b42f0801880bb0b241be4055878e1142010cd5b09d100264ee87d1145e193451687810c3e00241a980ef10ee151c2f084d911b623642c981390d7a121c01082e480631d341e384511b6d008647c8a4a801328bc4bf864d10d1001e517897f006d000e519805d000628d401084cf1456001c02e8003147a0f440048a2d145e0c2c0108a3b03ba12240d8878710960ad431e89ce8007001c5158009145a008402e8a351476273c4828003057a00c41dc4021947600845158009145100de5178601074205fa010ca311456015402e8a3d08960f4451a8a2f000e00dc4bf89050ba227a40048a2d0aa2273c16c883911ea15541cc830b056a0f2c0418615004621dc426843913fa00840aa8156806f27dc01b4055800e0152018ca030ae2235426a80a4800728ac0048a290005001e5158009000e28a2017ca2f09ca138c3c086310fae09bc111401786be01da003ca3d019a017400383d1006228d40ee8475057e28c4017815f0c5a02ac11e8433085e005c52440cd945600245148a3d00ba02cc0048007146a00c451e805d07a228c415f862d147604ba003ca3d00ba02cc00340ab84c6126c1d3821a8153146c2bd40778e760a22003ca2b001228a40038a3a80df22d452285ad044e135c0cf81bb032206d43f487ad049a37646db8a09139a32f44f240079462017405581dd000e01bc245825b0496090c0188a351456005c0048a2d0ada15ac1af8abb145e01740ee82bd0aa225fc5188a3d0aaa0e6441881850c2a06f421d80cd06da048c2c688c50b26055413c87a9065a09ec2b18363074e0d9424681c70816051c0bf89250e921d044a486e106b2252a037c05d006228bc6168009145a0fa46d780ab197a07740038a3d00ee38a41eb8a310916090c0378347068a23d4440819c80df0024516825b117637645d283c3145619d45dd82410b9a01bc0f189ef045a28d415e8c4314623664191805d1c7a28f41b1865d07ba157c246820306920e9c1c882210cde1cfc2608a23007a06b41988a4503c101de0038dd9001228b461680ab197a28bc02e81dd188623d47148077068a0d0c1a38881033901de5158009145a23d417f8ba5078619d45dd82410b9a01bc0f189ef045a36bc1f485511b3228d401883231c7a0a3c64886710ed612bc0db8811114a01dc2608d470ace00f438380a8833b02ac5188699001228b45158a2f1c5223d40038dd9174a0f0c33a8bbb04821734616806f197a27bc02e81dd1b5e310c6cc8a3500620c8c71e88bd0c5e324417682bb0ace351c1e3870701c206ca054c3c70365001e1f48daf1b322e941e18a2b001228b433a8bbb04821734616806f03c602ac65e89ef045a072411084c1007a31f42b88a2f11aa0d2400388c3117e00c46218a35064638f404f82ff036e0bb471480a9144606b452285ad044e135c0cf81bb032206d43f4824d1b6e2734648819c8157001c51580090062280405541b3939a0cc40e2407d835a29142d687ad049e274c4e68db70e9a01f2055ca2d0ade15443ca85e708220c440d984710bca278c40488190d1e0d2c4ba407d91c2136c0cf807d0375001e51d8a2b001228b451780070ad602aa003ca2b001228bc0188a31000d02ae2aa80aa800f00dc4bf8a2d0aa20f142aa88f505fe02ac41d88051102075438f89e30e2a179c304899f0c6618dc0038819100211920eaca2d11ea15440d9888b03aa1e3c387871d11260f3430d874b0be506ce51685510c1220443b5410b8b5a1eb40eb40e1878609042e681e300de12fc4f786a1007a0fa203ec191080a072a018c05d00620ce40f38a3d07a214f2018c009145628a451e81e7146201741e88009145a28ac517815f061628ec0ee855500fa14ec30f87810062268c4ee86db0e1a042c1a3852d01c1042e51688f50aa2) (q (ReplayFast.packedGroup 6 0x1c63e8343068a003c34c8c4109de30b40d58a31145e0fc43c48269046232f44f78c911466099c005819b0d260ce41f48daf1b320d1c47b8377075203746ec8d5b01e22ef409b8993020e15cc2cb803d01aa01cc0db89e9094638f403e407794620dfc4c981070ae601b40b08515028901b645c88b712dd003e07e8345001e28f42838077145e07741e7817704c228c442b8a350cc20e4c09e81171466099412f8267068e09244c98137020e15cc0bf8279030e15244448787081e123c102817300da06e43e6830d05561f520a4c39304920522036c201074a01b20a4c3411036030203bca2f025605dc1308a3110ae28d43308393027a099c03b88f706fe23a203bc1d3068a03f40078a3d0a0e05dc1308a3110ae28d43308393027a0614519826504be0d1c0ee86bb0d6e09e41868993026e165c3e483df0c0227a420784fd1022200c242848f02f61cec51d854100861b142908441069a01da09ec13d057a28d209eca3b068e215c07e8a3d068a003c28382cb06e2010c1638a348087001c0ee8117030a05dc1308a311466099c12485450a66264c42085550eca1da43ac85cb04f2042c444840f027204ac02183df083213f40bd810502a600a410f8214827315540c283cf145e0684102897f055a019426e8104821706142a4854f02fe05ec002895904e200fc05e84dd145d03f61a280fd0cf628d207ec27b02ee28d442b83930066096406380d7017a052c1bf40f38d32283a077ca3f13d2109a076ca3f139e1a1c3d7407782ca003c009833e80e7064c5188c4107e201da00aca2d002a1e5403940e7947a112c1ea86a881cb31f430882e70af502a663e851f03521c241348c41146228bc61683f1148e02a2070c07f01ca02ea06fc2670f2608ea039c249001a01cc03c82990bd1035662081ad1461030e2a788328157042c0dd40a5946228bc3248c2d1882291c1e08bbd174e21f418c85350a4902461268daf1b6d019e0208a2506621eb426b87e9033e06d40c881ba809b097c140403593d225ac2cb402f914a0082004c27910fe02c2003ca35147600245198035145e030c51889930726027404c80950c9a25fc003818b03a20552004c04d00ce28cc3c5802f146a0e4c15e885f11be0dfc1a388f7145a154401a8a310f360e4c517864d147625fc30f800913ba29b413c830d111604f44f589e302fe158435385390bda17bc12480b9007e206c0e48284809b00d46208a2f185a06ac41585cf14620fc40488bbd148e058c5168641146a0e4c6a3806707d228cc6cc804d1c7a36bc3268a3b1c5203f40d9819d01ce2e9c65e8c9101c20aec4f788290e0e01542d68db7044e09343f484db033e06ec0c881b513761292048c0671466013401a8a2f146214c447685510f36035441a80df0c9a28ec318897f0c3e27740f0844505de18fc398827903de13e40ad830d1316177c4f1813d0399019e519802f012228cc0338a3d147603f4059409194420cf451f849913a228ea033c04d006a28bc518864d147e075c51d404d805e0b4c51e8a33006a28c4517864d146a02ac1e88091147a28d40178a33014a03b405583d105a60134519853111da154401a8a310f360e4c517864d147618c44bf861f03662774222863f0b061cc401f84f9063a02f2026ca2d009a019c0f28165147604e2048c8df10be040c1a38345068628b447b86930f36154451d897f0c3e27745368279061a222c3e6813d0f0e193c0bf812b0122092407981df046d03b651980b3015502965178a3d146a02ac16980351462193437589e9093e275451d80a512fe187c07e890503d21f040a488df054a1cd41a2847d01dd02ae51f86eb107218e44e88a3a814b28ec30f87a2805f02940ee8a35005e28ea027cba7077d00be1c9804f145e16e401a8a3103ce264c05280ed0596055c3268a330ae602ac13c897f0c3e27742b2881b005e092442b882703aa1b343c287c10e5103b605281dd01d904de04f839311be0dfc1a3813681db03b451d413791ee2202076c04f145e16e401a8a310c9a264c5198573015609e40528565007e00bc51a839301da277451783db0b2a05fc048885681db03b446f837f068e23dc2c781371115079e0f382c71469079e05281dd147a013c0528a3301560f4451d8139945e16e401a8a310c9a159401f802f01da28d401a8a310c9a0e4c46f834703ce04de413840e81db00d45188a2f0c9a264c2b987e70272215a055ca3b006a28bc5188a3d014a19344c980ab01da0e0c1cf80b281db0b1c51a40ab814a077401a8a31147a02942c58339145e07dc1598a3a814b28cc3c5408391ee23a4081404f83ea00d45188a2f0c9a264c5198573014a28f413c80b3009e0b2c3f387eb0fca0d6c1cd837f13460d1c47b859711020c344f589e30ac205fc35388030a721c9435e8a3b0c3e277419681370e19013e51d8a3d03d6029451981f5145e02cc01a8a311326055c326857304f2187c4ee8083068e0cec0278a310c9a264c2b982790f3613fc2a888f510f20bec28e813f05ae27ac4f1871b0e460d4429c81cd0f061c32027ca2d04920774055854906a214e444480ed065a103c2d4804e815705fc3e087d111661e14032870b0ac9020e01a8a31145e19344c981eb0a9628f40528a3303ea02cc0ab8d990ae60c546d783eb1c7a356c61681ab1056020c2e78c910156) (ReplayFast.packedGroup 6 0x28c43498339068e0924015800b00360a2c1338a33147625fc00f8365132612743f38755013e15cc083806d119604a40a2817f00ca14ac4ac835e803f006c519828b04ce002c0078343068a28bc0cd8699068e0774207813c8037002c1a18345001e1a4c5048699146228ec0cc400b8056001c63e8343068a003c34c8c4109de30b40d58a31145e0fc43c4826900161a4c19c83e91b5e36641a381dd049237644c9804f090a011c00d801f0d3e016451d865f06ca123c7148077014a146c07280f1007a0cc46488e3d0ba6135c50d819f040e02aa03bc343068a003c517869303361a64518885f1326013c6ad800718fa31042778c2d03560fc43c4826906720fa46d78d99197a0a2c4f780eb04be0994648803d0076157401782cb0a9638f46a3806e808f00ac0278343068a003c34c8a310d26217c4c98dd9072628bc0cd83f1188230b419c83e91b5e0d1c00381dd049231f40238077008e00ac1a18345001e1a64349819b14760e4c5188a2f049215540358017146501de65e828b04ce28cc64888730e420cbc01782cb0cf60614022820d14760d94262817b1c7a00a432587d10b361b2a017c393005d01ae4c987eb00d61da42a5406b8fd613f426e8065034d011e1a18345001e1a645188693132628bc0cd80c30056013c1a18345001e1a64518869310be264c6ec8393145e066c1f88c41185a0ce41f48daf068e001c0ee824918fa01ac0158343068a003c34c8a310d26264c1c98a2f03360d1c124807d000e09240ee8343068a003c015807708d6123c34c8a3113260e4c517819b068e23dc1d68a3b12fe011c2088a32808f05e433f8065008e02bc45781b914661f342b9892280fb0dfc51d82cb0a961d743b287690eb21c444398511100a1f5c0bf874f00f901ae65e828b04ce28cc64888730e42153c13c8889081e38f41b28a3b12fe00a43e886cb097216cc2d8806a8187030c51d83e107ca1d743b287690eb20b2c43985110fae05fc09b8a3281870d0c1a2800f0d3228c43498993072628bc0cd828b04ce28cc390832f14760f94165802f81fa0dfa014c1ab0f121574277826900162e9c01483c1139200ba03ec00502e501de1068045146610440bc404f86860d14007869914621a4c4c98393145e066c00381dd049211cc10680590342011413d867b02f20604012837f108603040b980cb000a0a2c1bd882f05be10f44da869b11f606fa015c00f06860d14517819b0d3228c43498347005606245198a3b009e27a44c98573018614ba027c343068a003c34c8a31146621140158189001e0d0c1a28a2f03361a6451886931326001c0ee8a330ae609e42428a3b18fa013c0158189001e0d0c1a28a2f03361a645188993146615cc13c8393068e0b2c3f3898d06fe23dc1d68873031228c40ee82490b2e0c343c3840f0f9a200c24781ff09060ca435f8635009a1022027ca31132628bc4bf8339068e021c196806d10be356c6ec85550d3e062462084ef185a06ac1f8878904d2002c1f48daf1b3219042a583e51c7a05c4484804f010e0cb451889930a9605c45178e3d003601fc32f88730d3e062462084ef185a06ac1f8878904d20fa46d78d9906ca22cc7148a331a8e1f040a1817f0a9222244f589e300ee28c441687fd039d01de263803d0662135c0cf81bb032206d43f487ad0b5a291445a89ef0c2232f4052851a809f11fc5198c910f0e15742ed8889029618445de85490a9e32f407880d50d4a05ec01e8a1b09ba013c03e402b800e01fc0438c7d06860d140078699188213bc61681ab146228bc1f8878904d2066c349833907d236bc6cc834703ba0da401582cb0cf60de415e81851bb2356c4c9815506860d14007869300560af433d818506ea0b2c517807707a628ea03bc00f04620d0c1a2869914621a4c4c98d5b000e01fc1b4808718fa31042778c2d035628bc1f8878904d2002c0cd833907d236bc6cc834703ba28cc0a78793020e15cc47a8279177a291c054851b01e200f403b8889081e38f41b281ff147638a44598ca70a96038c1f2414f9462264c5178a3b0aaa152c3b2875d13f61da4500875910e61f5c13c832d1102163c2cb817f092e278c0bd84fd0dce120c0a782c482ab32f414589ef01d6099c5198c91007a21cc083855d04f205544c9839f1475055651d854b07ca0cb471e81710296103c1b281ff1c5222cc65380e282971554518899310e6041c13c8c4109de06ac1f8878904d2002c1f48daf0bb6165c4448bbd11c623cc2a78a4700e605ec01084fd0a3a1b7a071c9171a8e394c03740778532152419380e28057001c03f8369072631f41a18345001e1a6462084ef185a06ac5188a2f07e21e24134800b03361a4c19c83e91b5e36641a381dd02960a2c03b837707520eb41d28dd91ab6264c0aa836508e6123c0ff8a3b1c52029428d80e501e200f41988a331462264c03f83e91b5e36641248793020e15cc13c88b31c7a07a46a388b5148a16b43d687e90a52067c0dd8191036a1b3c32f802b009905561a18345001e1a64518869303ba28bc1c9814b051601dc4c988f703360d1c51d852708fe28cc3c38793020e15fa03bca33010e28c43c9819b06720d1c03b897f1475052e03f8369001e0d0c1a28a2f03361a4c34c8339068e07741338a3301fa021c1c9807712fe28ea09eca311326041c2b9872e81fb)))) (q (q (ReplayFast.packedGroup 6 0x28b451889930a6621f201dca33000a28b40018035146213fc015801d03ba155c51e876307a2215c0b28167033628bc13d8605051e05842e48a34806b000c01a8347106a172451a40359476000c0038a33000a28b451e83d111ea154412481dd0fbe00ac00e8035000a28b40018a331476198c3b1847109f6155439d4035819e1e1c14780350f9a039c0ba827b03460b3451a4035946628b451e83d111ea1544067840f06ca220433187a5111a05fc51b834f0aaa28b451985510cc6202c23884fb02f60ffc0a9886708c6085441784170842045417c402b800600ac5198663003a0014516855109ea23d423880b10ece007c51d402b946214cc0028a2d146213cc00e802b006a28c451786bb003a001451684f304ea00ec24080030036025404b802b0b8602d42fa8a6d06ba04343ab885702ca059c13d8a350726172414885f90c7d00ee0028a2d146200ac279800514620bac519403587ea00be2a88a328057000c47b8005145a23b40818a34803f18ec053875708d1007600181dd04920014516826700161f7c518401b8036001451684f5012e025447a801d02be28c45148a32803b000c0028a2d10ae14241ab401b9476000c0028a2d003628c4331815f0ade28cc284801d068e28bc3ba88f507da22044cf865702fe168c4bf82e2803b000c3318a351222172200dca33000a28a2007ca2d068e21e443d832c8017099c3cc828a800b000c00d8a3d000a007c51d800b03ba0e6c007866304c2282451781770cae0f4c481875b12fe0424483801d08f61b1456e87871466138439d87330a9e1bfc4318888803b2824321845d120e1b1441a866c8037002c00d82cb0f3d006e0058a3b003e001400d801d04c205dc0ac8663145e195c51d897f000a002c1248a350aaa237c1ee867b030601e428580c5017e05240448304803b28c4299855b1326036401d854a80370d9c51a400f803e002c51d8005146a0d9c1cd8a310a661d544c984f700761712002ca35005628c4130817702ba05643318a2f0cae28ec4bf800b03ba09241c98a3d001e04ac0938a33000a00ec50487650702237c20c82c30cf6028c03c850b02e6031400e8149043e03d2002c01f001600bc51e802b1462003c519812704c205dc0cb812b147628bc4bf86630cae07cc0ee8363091a123c02881db072605643db839b02ba0924084847b051e0fbc00d82c30cf6028c0c180790a161ccc0b98299000a11dc3fd8417101a03d40748149016e049417082dd08ad006e00f800b0736198c5178657021228ec3ad826102ee05642aa839303ba09241c388eb0096038418f801a801f002c51d801f005628c4517897f0cc6195c0f981dd005e28f41b1848d091e01440ed839304c205dc0ac87b70aaa0e6c124800f072628c4130817702b2198c5178657147625fc00581dd049228243ac838b0702237c33d80790a16034406281af0182052401f80f500c211a2007c75b021211ec3c38a33006a195c51e810903b6060c03c850b0e660a643fd87cd101a1004074800e806b19ec475804b02c203840c4801a805f002c1c9802b146209840bb81590f6e28ec00f8a2f12fe198c32b81f307360774124854b13e60e7401d87650702237c51e87870cf628cc03c850b0532031413986710292105c07a402b805628d41c9801f1476002c1b385330736264c2a5802f006a0c8201dc2670eba0a2a01ac39b13260264299897107b6241c4848a330f6e2114313813f08da13f4098817b0a9e09fa017ca3b0cc61d643eb402b803e14cc51d800b13260e6c2a5802f140a28f401580b31b3100ae51a800b00560f74017803b11be0b0c51e803502ee1a640038c7d09de28f401a8177001628d401588df003e07742998367073628ec4c9854b005e28146488a3306c6123c71e875d13f628041ee83ad07261edc6ad8d47028636bc1098e290492012433d828f030a28bc6168597035609bc41584fd00d61374134855d0282120c0ff82b1098606dc35f86b9137600f4308804d031e01ba01dc01f0a66002c1cd8a3b1326152c3b487590eca15541c9824900f2142c14c80c50522030401f8321103625644b8810f020900d60058a350056237c00f81dd0a660d9c1cd8a3b1326152c0178a0514660d8c3b487590eca0e4c02e83dd0aaa092411880d30a16141c33d81850086045c137810b09fa0f7c09c402f946a002c01583dd075a237c1c58dd907260d9c3db801f0736264c6ad8d470426001c0ee85331c5231f465e88570cc60a2c12f80dd01a628cc2778bbd0a1628f401a870900920d8c059826901d612145178c2d0152123c6cc803b00e622d43678a451c7a17fc4e680668057007c00381dd0a66002c51a8367073628ec4c9854b1ab60e4c6a38daf042638a41248c7d1412280c46188b9197a198c145825f04ca28cc64884ef147a027c0668363016606dc0f882690aba03ac247848d1b3238f415889ef007a00ec4dd806e803f28d45178a3303ba002c5308a31147a0f4414788ab106a2114326813c80370e4c12480f30cf60a3446f817d12220ac2007c0af0175002e51a8a330726003c1a2800b00920f6c1a18a2f0d2628ec4bf8699146212741bf88f71326055c0cd83b1068e21143908573026e09e42cb817f061a200c3f983291ae618a4391802f02a20a2c3b48510801728f41c9800f06860d14517819b0d32) (q (ReplayFast.packedGroup 6 0x28bc4bf865714da05640bb826303ba095c1ec8485049206141c986b5019e27ac4f1840f06ca123c1028445016e0524405881b080e1ddc3b685f7031a0402004c0091465002e124831b016d0026001800909220d940038005145a23d400d8533001628ec00c8a2d0aa20d840c18a2f001e20dc00b4019800600242488365000e00145168a3511ea15441b0801b0a66002c51d801d001e15f42ab400f945e28b42a8836106be005c00787bf065610dc00f830d10de04ec00c87691205007e517889904f2180400f401d80060d1c41a826f11be061433d400f92fe186c22184450e760d3a004ca3d0006001400d80071476095c51688f503ba14cc0058363068e003c2ab87690eae15f4516855106c228bc3eb8733002e04ec1868009003e09e2007ca2d0aa20d8400787fb004200743b286f902761ccc5174021945a154406780b1003d00765168551011a1cec06740198c760534184817e801f28cc0458252800f28ec5178c2d1c5238f401180050006006c00c801d0cc628c4299828b04ce001c5188a2d061624044c984ff11ea18ac35b83f90b3e16a42a6800f06be0e6c1f24007800a000c003801b0032007401083e9197a31f45dd851f0352198c384826913de070403984c11b3228c451685910b3615c46ec820700820cc426b85711bb236bc2d687ad0fd228cc0da81950376064441c89cf097a0e5c4364023803a000c3318a310a660a2c133800509ca140c35d859908d100863318a310a660a2c1338e511ca625145188a2d09fe19a447a81c50a8e0ada00ec0191b3232f4001800718fa00145dd851f0352198c384826913de070400d8a310a660a2c1338c41145a2e9c00e83471b5e0fa45178c2d00e6130451d80230c3619a413c8d470e0e264c43c8e3d0042264c4bf849d00da246c48e877a8043376401580208047000c5178a3b12fe00143318a310a660a2c1338a2d11ea008c0178a6c804700646cc801d1b5e0fa465e8003000e31f40028bbb0a3e06a4331870904d227bc0e08a2f185a01cc260803d1c52351c38385ad044e28b400d828b04ce28c4299834714762e9c71e88f5004a310401483db120a241c48480211bb218fc3068023003628ec0028a2d1776000c0038cbd0cc60a2c00c8d99003a31f41338ba70052241c4848c411b5e0fa46168a2f00e6147c0d4870904d227bc0e084c1146214cc1a38e3d1a8e1c1c48280211bb218fc4bf8917122a0bec4c9853f023a01b415440239ca6135c0cf81bb032206d43f480910046062402d805301fe17c2014c267146214cc1a38a2f1c7a23d44bf83e9174e31f41b680290f6a00c44f48a32806317640e240299b5e147c0d4870904d227bc0e08a2f185a01cc2608d470e0e25fc5188c410042376424e4021807a38a42d682270f5a008451e4025946a38a451d80050006001c331801d03ba30b45188a2f068e006400d85330516099c65e824918fa00c40018393003a0d1c3318a310a660a2c133885704920014022827b004a02e40144031841e08541b28473010e01fc1c9897f1776147c0d4870904d227bc0e08073098228c41f883e9174e36646208a2d1202264c33480291c7a1adc0a28bcf017a01b40e180391a8e376402a865f0e0e019a015c9a9052d00a65188a2d05f6240427f88f5023213c41838372804f15440ad87d51115008e620807314620fc402a8a33038604bc07b401d803a28d2010c7e90a52067c0dd8191036a072c44784150062175a00eca3b0006198c5188a2f072600741be801b12fe1274001839306fa198c5188005145a241c484863f1466155a00ec01d00060e4c00d80070cc6310442b8cbd049231f40028bbb05960af40138a2f185a01cc52380230036000c0038663146214cc0028a2d0516099c48082fb023219a410983f11326329c00c8c7d1776147c0d4870904d232f40f1818514760e7c71e8daf146632440e38dd90041008e33d81690a1605bc3288093011d007600183930032006c00381dd0cc628c4299828b197a092463e80051476007416582bd145a099c48082fb023228c44c98c41145e30b41f88669073e0f941098a3d1c7a24241b18daf146632440ff81c71bb200a200eca3b00060e4c331801b146214cc1be8a2f12fe007450189050962134c3f78023146500760018663146228ec1c9801b145e28f44bf828b070e01c402f81dd0a66215c124800506c607fc05d80650d0622bc0158013003a05a2015c00307260e1c0ee828b11ee0df4133866314620014516850708f61e1c51988350b4215442fa84ff07e90076135821d02d9006600180070cc6215c00d824905fa0e3c04282f1008a00ac00180070516077417e81a1071e0ce43318a310a66099c0028a2d003a15c451e82d504ba00642818a2f1476273c482897f028e00da015c0b7004a05a40b58121023d0076001838f0672198c51885330516099c0028a2d0b1628841c082cb11ee0b6c4c984ff0a8e04fa00dc03b003600140ee801d005600d45188a2d11ea13fc5198551147a0f441478459070a19c40bf401b8076001451688f5006a28c427f802b003a006c0018343068e0d143498857146615442ab88810ece010c13c833b007d010e5198a310c4e0be40988480807f28b447a8a3b146213fc01f817f0f4a03ec07c80db0a8e28bc3e4845f0eae1d9c4bf880b0bea185440d80bc807f) (ReplayFast.packedGroup 5 0xd417a803301060e4c44280bd0f9204140bd82e9004a035c08140159466153c0088181001a00e451d8037146600d40148045002a005a023c003135628d201cc00303be00bc01c400f800626ac430400594760014007400b800a002a01bc005006d011600280ec806b001401a4031800a00c2004c005001100b6002802c805700140154043800a150a013c005004d0106002841e807f00143dd4025800a0092011c005004500f600285ba80430014010401f800a007a00ec0050039006e002801a805f001414e4019800a006200ac005002900a600287b0802f00142184013800a004a007c6d5002e1ec4077400b94660c4c51d40098ede23d401740078136025c04e88f70ab1000651d800306861ec4004803500c6000401e80290892001c2dd811103be092411d8a350726217c01d80270fd61e82004c03d00060d0c0318a2d1476002444b88930f6200fc00582490aa200d40008013001e16ec0888133003219dc11d88311462099c27c88f507ea010431386c1090101065188895112e09e40e6898b015900fe1a1803d083e28ea005c343053a00d40058a3a807b0d1c443403b91ee22fc1bf40398d261f0a005c00b147d00260048a3e806f20e451f403593d228fa018c2d1147d00be0de8a3e805b06c451f402b918e28fa014c6c9147d009e2c28a3e804b0a9c51f40238cfa28fa010c295147d007e15a8a3e803b2ba451f401b8dfa28fa00cc701147d005e4828a3e802b243451f401393ee28fa007c9fd147d002e4e78a05120a242a004c9e90676009a003ca03147d001651a8a3b000e006c0018005072628cc0078009068e20d441d883704de00741be835f041600541658a2f0642004c0f64009800a28b451d800700361554004876910161d6c5174009801e001c5198a3b0aaa1cec0058005145a15443ca800311ea002451881dd054201a402b801704f6006400d8a3b0aaa003c0058a3d000a28cc0018393000e09ec283839b030600544b4817b145e0c84009845c80330a3c0674017859200cc0ae802c802718543ac881a801f001c5198005145a15443ca88f500f601d404080a10455002e0028a2d14661544003879511ea0614005807501020284115400b947600245188a3d000628bc4bf80070cae044c0d08013000a28b451985510f2a23d41c9801d00161d4c3b1873b0b3a124c40d8407120e0cac2d180bd024617d2005c00f000a00245188a3d0006001c5168a330f2a044c0d0855111ea28ec517897f0cae29b41ec8013072607743ac87650ed2167440d84070142002c00e8205081e033a007c005001228c451e8003000e28b45198795022606842a888f51476))) (q (ReplayFast.packedGroup 3 0x1e01b8a330032010c518864d094a264c01a8027000e153c449889504f2108c30087210c4e046c09a812d0f3a15a418b89130061002e5198037008228ea003c037146600d42914005946600140018261006e092451980350476077c01e80291475000601b8a33006a28ec014803d000628d4007800b146228cc124800d058e23ac00081d901be00d401b8103000e009c01786b1145e066c08384a502fd003e51d8a33007d002e0018a33001e1884000800b0b9100360068a350006059c17a80c9018e0ba40058102801b00440068a3300720054023800302ce28c45198249047200843148a350006059c0c080371466) (q (ReplayFast.packedGroup 2 0xdc000803d005228ea000c003000228b401b82491466077c00d8019005a00ac0138821000a008c0208a3a800b00045168a3314621e6c3448993034a02b41b58008800328bc00180010016004c00e8005146200dc5198035094a28d41c9800712fe28ea003c03105961fac3f280070076007c0a885bd0b2d) (ReplayFast.packedGroup 0 0xa33006a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x84000a09000000000000000000004000010084000000860100004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x84000a09000000000000000000004000010084000000860100004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x84000a09000000000000000000004000010084000000860100004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 44, 53, 54, 59, 86, 91, 100, 122, 204, 207, 213, 215, 230, 235] 0x84000a09000000000000000000004000010084000000860100004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
    exact (j9.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

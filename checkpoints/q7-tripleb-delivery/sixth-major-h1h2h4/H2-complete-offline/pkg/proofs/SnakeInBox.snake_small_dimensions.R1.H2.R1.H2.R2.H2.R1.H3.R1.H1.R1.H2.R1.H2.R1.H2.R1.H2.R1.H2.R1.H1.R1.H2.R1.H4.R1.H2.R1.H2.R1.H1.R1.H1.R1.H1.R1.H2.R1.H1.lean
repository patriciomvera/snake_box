import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b21642a849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c6589b)) (.fork (leaf 0xd219c32849) (leaf 0x110619268))) (.fork (.fork (leaf 0x107145) (leaf 0x2023f44087d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3346284d)) (.fork (leaf 0xd619431843) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x5d03a)) (.fork (leaf 0x10d18f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1da3a472865)) (.fork (leaf 0xf61dc39853) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc3d802fe)) (leaf 0x3a05c0b015229852028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1742d81d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23dc798d7)) (.fork (leaf 0x18628c41803) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x10e1dd)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb355f2bc)) (leaf 0x14227c4e899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ca1d432845) (leaf 0x1318b2))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xba16c0e81b)) (.fork (leaf 0x115195) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23a473869)) (.fork (leaf 0xf21d432855) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd2d9e33a)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 5 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xf617c2d81b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x107131) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021fc3d877) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1d21e434865) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e635c698c3)) (.fork (leaf 0xea19431845) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x12222408809)) (.fork (leaf 0x13a2644a893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcb58f240)) (leaf 0x3b05e0ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b232462889)) (.fork (leaf 0xfe17c2781f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023f4768dd)) (.fork (leaf 0x15a2744688b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ce39471863)) (.fork (leaf 0x108a0f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xbc5712e0)) (leaf 0x1c62cc51883)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ce1a433827) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x20230440841)) (.fork (leaf 0x13e2744d88b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3945686d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x141852))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12581a)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 3 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e634c59873)) (.fork (leaf 0x104a07) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d21e434867) (leaf 0x13583a))) (.fork (.fork (leaf 0x101147) (leaf 0x14227c4e89b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b6354698c3)) (.fork (leaf 0x1c61ac33863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2402803004003004)) (.fork (leaf 0x16224446889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61ec39853) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc758730c)) (leaf 0x15a2ac5288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ae324638c3)) (.fork (leaf 0xfa1742681d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x112a23)) (.fork (leaf 0x13623445883) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xda1ac3282d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x11b806)) (leaf 0x1822844f891)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1328b4))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7e0dc17827)) (.fork (leaf 0x13225c4a889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d239464869)) (.fork (leaf 0x108175) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x103153) (leaf 0xd65a5348)) (leaf 0x16a2cc52835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xc21742d84d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x20220438861) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3746d89d)) (.fork (leaf 0xda1ac3182b) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1d239c728e3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ca1d434865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x10813d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1d439865) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcf597242)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x10d1cb)) (.fork (leaf 0x1021842e859) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x85)) (.fork (leaf 0x10e18d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d2394718a5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x125e44486))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xc05792f0)) (leaf 0x1ca2d4548a5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1c23646b899)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca15424845) (leaf 0x20238440861)) (.fork (leaf 0x1762744d81b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1181ef)) (.fork (leaf 0x1021e43a869) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdcdb2362)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec5689d)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3cc71873)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be36c4d85b)) (.fork (leaf 0xe21a433829) (leaf 0x11161b268))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3345688d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe619431823) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7506a)) (.fork (leaf 0x12223c46889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea39462865)) (.fork (leaf 0x1e61dc39853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x11f88e)) (leaf 0x1622b4558a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ca354668c5)) (.fork (leaf 0xc21742681d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15226444809) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21b435865) (leaf 0x138840))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb5563234)) (leaf 0x14227c4e821)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x106605262))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x14227c1081f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1e23a4728c9)) (.fork (leaf 0xea1942a835) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xd4da2246)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x118a2f)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2022043f861) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e636c69893)) (.fork (leaf 0xea1b434865) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1aa2744a893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c63867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc214427811) (leaf 0xcd593242)) (leaf 0x2f0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10aa13) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19a2b44888d) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021c434831) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11d80a)) (leaf 0x1ca2b4528a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ce19c31847) (leaf 0x10c611266))) (.fork (.fork (leaf 0xca13422843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1b62744d893) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x10d1ef)) (.fork (leaf 0x1021e43b875) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdbdb035e)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1b61742d81b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021f43d83d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe21a432829) (leaf 0x11462126a))) (.fork (.fork (leaf 0x10c147) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635c698c3)) (.fork (leaf 0xe61ac31823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11620c05803)) (.fork (leaf 0x16625449883) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61cc31833) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x120890)) (leaf 0x1da2b45582d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce35c63847)) (.fork (leaf 0xc217c2781f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1962ac45883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xda1ac2682d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb956b236)) (leaf 0x1422744c821)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xee1a433847) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1622b41882d)) (.fork (leaf 0x1b22644a889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1dc39837) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd85a9248)) (leaf 0x1ea2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c632c61883)) (.fork (leaf 0xba16c2a81d) (leaf 0x129822))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14622c41803) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61ac2582b) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb155b2b4)) (leaf 0x3785f0a013e2684b01e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1b432845) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xea1541a815)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23a4738e5)) (.fork (leaf 0xea1cc32835) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd159b244)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3346584d)) (.fork (leaf 0xd619c32863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x4f01e)) (.fork (leaf 0x13e23c4580f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ca38c628a5)) (.fork (leaf 0xea1cc31853) (leaf 0x13b846))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11e88c)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c4c859)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10e615428))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xee1cc33863)) (.fork (leaf 0x1b627c4d88b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1021e42c839) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b21e42c855) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be36c6589b)) (.fork (leaf 0x1d21a433865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1422744d895) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3746684d)) (.fork (leaf 0x1c61ac32863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x72064)) (.fork (leaf 0x11318f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3b472865)) (.fork (leaf 0xee1cc31853) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc4d82302)) (leaf 0x1762b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ca334648c5)) (.fork (leaf 0xc21742a84d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15224444809) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb4561234)) (leaf 0x1822844f89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ae2644b893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1d432835) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x123896)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1161bf)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d21a432829) (leaf 0x13683c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1be2844f81f) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1e635c69853)) (.fork (leaf 0x1ca19431845) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x15222414809)) (.fork (leaf 0x1aa2644a893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3a473867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x121812)) (leaf 0x3b0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b234464889)) (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0x12c828))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19a2b44688b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021c436851) (leaf 0x13a844))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xbd5732e4)) (leaf 0x15a2a4528a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee19c31827) (leaf 0x133836))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xda19426845)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3345686d)) (.fork (leaf 0x2ec1f83c0770e41982b036) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdb5af24a)) (leaf 0x17e2f45d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 27] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1b61742d853) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021f43d875) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d21a433829) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x107147) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b635469893)) (.fork (leaf 0xe619c31823) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1a22c448889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xe618c29833) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc8589310)) (leaf 0x1da2b45588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x10815d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15623c45883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x116a2b)) (.fork (leaf 0xfa1b43584d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb8569236)) (leaf 0x14227c48821)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xd219c31847) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc611421803) (leaf 0x620bc1682b)) (.fork (leaf 0x1b22644b889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e23b4728cd)) (.fork (leaf 0xf21dc39837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb215429845) (leaf 0x124898)) (leaf 0x16a2cc4a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19631c61883)) (.fork (leaf 0xba16c2a84d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1f23d4728b5)) (.fork (leaf 0x20220430841) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf61b43582b) (leaf 0x118629450))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b235462895)) (.fork (leaf 0x1ca1a432845) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xba1540e815)) (.fork (leaf 0x1aa2744a815) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1d439835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe214426849) (leaf 0x122894)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1a23346584d)) (.fork (leaf 0x10218428821) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x87)) (.fork (leaf 0x11218d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da39471865)) (.fork (leaf 0xf61d439833) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc157b2f4)) (leaf 0x1ca2b452825)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c64859)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10de14426))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xda1ac32863)) (.fork (leaf 0x1b627c4d893) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021e434859) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdd5b3364)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x104159) (leaf 0x12781e))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e638c69873)) (.fork (leaf 0x102a03) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf21a433849) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ba3544e895)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xd619c31843) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2102202402803004)) (.fork (leaf 0x16224447889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ca31452865)) (.fork (leaf 0x1e61ec39863) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc6d8623e)) (leaf 0x1da2c4568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1ba1742a84d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1922a444809) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be36c6b85f)) (.fork (leaf 0xfa1b435865) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb6565234)) (leaf 0x1c22844f899)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x15a29416825)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e23a472869)) (.fork (leaf 0x1ea1d432835) (leaf 0x1408d0))) (.fork (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0xd5da4246)) (leaf 0x10d1b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 6 4 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(inc h 10 6 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2023045f8b1)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2022043e861) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x107169) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xda1a432825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2744c895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce38c63867)) (.fork (leaf 0xf21d439855) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe214427811) (leaf 0xce595242)) (leaf 0x1e22c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b63346588b)) (.fork (leaf 0x1021842f851) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023e478881)) (.fork (leaf 0x15a2744680d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da3a4728e3)) (.fork (leaf 0xf61dc3a873) (leaf 0x125643484))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xbf57723a)) (leaf 0x16a2b4548a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ce1dc33847) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xea1cc2a853)) (.fork (leaf 0x1b62744d88b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x114a27)) (.fork (leaf 0x1021e43b859) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdc5b1360)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xbe16c2981b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021f42e83d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21a432849) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2844f897) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c69893)) (.fork (leaf 0xd219431825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x14620c11803)) (.fork (leaf 0x1a625c49883) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239c718c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xca58d240)) (leaf 0x1da2f4588ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a232463889)) (.fork (leaf 0xbe16c2781f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x110a1f)) (.fork (leaf 0x15a2444688b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ce394718c3)) (.fork (leaf 0xda1942682d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xba56d236)) (leaf 0x16629451883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xd219c23827) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xea1cc1a833)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1da394668ad)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd95ab248)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 4 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 2 7 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca324628c3)) (.fork (leaf 0xba16c2681d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746689d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1378be))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb255d2b8)) (leaf 0x2f85009f1342584701e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba35462895)) (.fork (leaf 0x1ca1b432845) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x13e25c0f817)) (.fork (leaf 0x10f195) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1d239c728a9)) (.fork (leaf 0xea1cc2a835) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd1d9c336)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x19a32c4684d)) (.fork (leaf 0xce19431843) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x5702e)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ca38c52865)) (.fork (leaf 0x1e61d439853) (leaf 0x128649276))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc357f23c)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be3746d89b)) (.fork (leaf 0xe21a433865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x102145) (leaf 0x2023c440871)) (.fork (leaf 0x1b627c4d81b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xf21642a819) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba36c6585b)) (.fork (leaf 0xd219c32829) (leaf 0x110619430))) (.fork (.fork (leaf 0x10c145) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19a3144684d)) (.fork (leaf 0xd619431823) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x6a054)) (.fork (leaf 0x11018f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ea3a472865)) (.fork (leaf 0x1e61ec3b873) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc4581300)) (leaf 0x1762b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ba1742d81d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13224444809) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11a804)) (leaf 0x14227c4e891)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ca19422825) (leaf 0x105603262))) (.fork (.fork (leaf 0x10ca17) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13e2644b893) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23a473869)) (.fork (leaf 0xf21d42a835) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x123816)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1141bf)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x128820))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d21a432849) (leaf 0x115623444))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2844f81f) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e635c69893)) (.fork (leaf 0xca18c22825) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1322240c809)) (.fork (leaf 0x16a2644a893) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de3a473867)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcbd9031e)) (leaf 0x3b05e0b015a2a84602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d232462889)) (.fork (leaf 0x1be17c2781f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2744688b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021c436869) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xbcd722e2)) (leaf 0x388590aa14c29051822)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xee19c31847) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xba15426845)) (.fork (leaf 0x17627c4e89b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12589a)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 3 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xf61742d853) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x10817b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d21a433849) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x104147) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe619c31843) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x640a813024043084)) (.fork (leaf 0x16228448889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1e61ec39833) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc7d8830e)) (leaf 0x15a2ac5282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19623445883) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1da1b435865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xb7d68236)) (leaf 0x1c22844f891)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1b235c69897)) (.fork (leaf 0xee1a433863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa611421803) (leaf 0xee19c1b827)) (.fork (leaf 0x1422644b889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d239454869)) (.fork (leaf 0xf21dc39867) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x108153) (leaf 0x124818)) (leaf 0x1ea2d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x19631461883)) (.fork (leaf 0xc21742d81d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23d4728d5)) (.fork (leaf 0x20220438841) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf61b43584b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xd219422825) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x10a13d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1aa2d44e895) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1d439855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x122814)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x10f1cb)) (.fork (leaf 0x1021842c851) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7)) (.fork (leaf 0x10f18d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da394718c5)) (.fork (leaf 0xf61d439853) (leaf 0x126645274))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xc0d7a2f2)) (leaf 0x1ca2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1c23646b859)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd219c32863)) (.fork (leaf 0x17627c4d893) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021e43a859) (leaf 0x142854))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdd5b324a)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x10117b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b634c6585b)) (.fork (leaf 0x1d21c434867) (leaf 0x11161b434))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ba2744681d) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae354698c3)) (.fork (leaf 0xe61ac33863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x79072)) (.fork (leaf 0x14224447889) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea39452865)) (.fork (leaf 0xf61cc31853) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xc658523e)) (leaf 0x1622b45588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ca35462845)) (.fork (leaf 0xba1542681d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x19226444809) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21b43584d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xb5d64234)) (leaf 0x1822844f899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x390360680ca18822024) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x7a0d416825)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ea1d432855) (leaf 0x140850))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xd55a3246)) (leaf 0x3643c85b0b416628849032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 6 3 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 10 5 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2023045f8b9)) (.fork (leaf 0x1b616c2981b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea3cc72875)) (.fork (leaf 0x2022043e879) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x104169) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xda1a432845) (leaf 0x1308b0))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xba1340e80d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee39c71867)) (.fork (leaf 0xf21d439865) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xcdd94242)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021842f859) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x125643274))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x11d88a)) (leaf 0x1ca2d4528a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ce19c31827) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762744d88b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1101ef)) (.fork (leaf 0x1021e43b869) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdc5b124a)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf617c2d853) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021f43a83d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d21c434865) (leaf 0x114621440))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2ec568ab)) (.fork (leaf 0x14227c4d897) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xd219431845) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x12620c09803)) (.fork (leaf 0x16625c49883) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61cc29833) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc9d8c240)) (leaf 0x17a2c4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x19231c62889)) (.fork (leaf 0xfe17c2d84f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x10ea1b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1da1b43584d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb9d6c236)) (leaf 0x14227448821)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ce1dc34867) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x720dc1a833)) (.fork (leaf 0x1b22844c889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xee1cc33837) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd8daa248)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 11 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfa1742d84d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x18622c41803) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13783e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb1d5c2b6)) (leaf 0x3785009f1342584701e)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b23544a855)) (.fork (leaf 0xda19422825) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x10e195) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ea1d439865) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd1d9c244)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da3346584d)) (.fork (leaf 0xe619c32863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x5602c)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ca38c62865)) (.fork (leaf 0x1e61d439863) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc2d7e23c)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b23544c859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x134838))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xf61cc35863)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdedb624c)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b21642a819) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xf61cc3585b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be36c6585b)) (.fork (leaf 0xe21a433849) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2844e88d) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3344684d)) (.fork (leaf 0xe619431843) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x73066)) (.fork (leaf 0x11518f) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da39462865)) (.fork (leaf 0x1e61dc39863) (leaf 0x13c848))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11f80e)) (leaf 0x1762b45582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ca354648c5)) (.fork (leaf 0xc21742a81d) (leaf 0x12a824))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19224444809) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb4d62234)) (leaf 0x1c22844f89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1422741081d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1d42a835) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd45a1246)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(filled h 50 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1171bf)) (.fork (leaf 0xf616c2981b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ca19431825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x19222424809)) (.fork (leaf 0x16a2744a893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239c638a7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x121892)) (leaf 0x3b05e0b015a2a85202c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d236464889)) (.fork (leaf 0x10915f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023fc778bf)) (.fork (leaf 0x15a2744888d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e639471863)) (.fork (leaf 0x1021c434851) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xda17426845) (leaf 0xbdd742e6)) (leaf 0x16a2b4528a3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1338b6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xea1942a845)) (.fork (leaf 0x1762744d893) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x108177) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdbdb024a)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021f43d86d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21a432849) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x109147) (leaf 0x1da394568a5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b635469853)) (.fork (leaf 0xe61ac31843) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x12e25449883) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1e61cc31853) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x120810)) (leaf 0x15a2ac4682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae31c61847)) (.fork (leaf 0xc217c2d84f) (leaf 0x12b826))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19623c45883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023846e8d9)) (.fork (leaf 0xfa1b43582d) (leaf 0x139842))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb8d6a236)) (leaf 0x1c22844f821)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ce1a433863) (leaf 0x10960b414))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xda1ac1682b)) (.fork (leaf 0x1422644a889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e23b4728ad)) (.fork (leaf 0xf21dc33837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb215429815) (leaf 0xd7da8248)) (leaf 0x1ea2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1742d855) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x12622c41803) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61ac3182b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235462855)) (.fork (leaf 0x1ca1a432825) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x13a2540e815)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23a4738e5)) (.fork (leaf 0xea1cc32855) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd0d9a244)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19a32c6288d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x4e01c)) (.fork (leaf 0x13e2444788b) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea39471865)) (.fork (leaf 0x1e61ec3a873) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11e80c)) (leaf 0x1ce2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646b859)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10e615266))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xea1cc32863)) (.fork (leaf 0x17627c4d88b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x2023c4768b1)) (.fork (leaf 0x1021e434839) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12681c)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 0 2 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x108159) (leaf 0x12789e))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e638c59873)) (.fork (leaf 0x10317b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf21a433829) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1be35c4f897)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ae35469893)) (.fork (leaf 0xd619c31823) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x610a212422843084)) (.fork (leaf 0x14224446889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf61cc29833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc758723e)) (leaf 0x17a2b4558a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x10f1c5)) (.fork (leaf 0xfa1742a81d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee39c6b877)) (.fork (leaf 0x11e23445883) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xda1ac3284d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb6d66234)) (leaf 0x14227c4c821)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xea1941a825)) (.fork (leaf 0x110197) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f23a472869)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x101153) (leaf 0xd5da4346)) (leaf 0x1161b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2023045f8a1)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x2022043c861) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf61b435863) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x17e27c4781f) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba3646a895)) (.fork (leaf 0xea1a432845) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1aa2744c895) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21d439835) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xced96242)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0x1021842f821) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x5)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d2394718c5)) (.fork (leaf 0xee1d439863) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xbfd782ee)) (leaf 0x1ca2b4548a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ce19c23827) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1161ef)) (.fork (leaf 0x1021e43b839) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdcdb224a)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1b617c2d853) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21a432829) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17e2844f88f) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635c69853)) (.fork (leaf 0x1ca1a432863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x18620c21803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcad8e240)) (leaf 0x3b05e0b015a2904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b232463889)) (.fork (leaf 0xfe17c2d81f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023f47a8dd)) (.fork (leaf 0x19a2444688b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ce394718a3)) (.fork (leaf 0x1da1b42682d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xbbd702de)) (leaf 0x16629c51883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1ce1a433847) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xee1cc1b833)) (.fork (leaf 0x13e2744d893) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1da3946686d)) (.fork (leaf 0xfe1dc33837) (leaf 0x13be704de))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd9dac248)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ba1742d84d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f23dc798e7)) (.fork (leaf 0x18624c41803) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb2d5e2ba)) (leaf 0x3785f0a013e2684b08e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba35462855)) (.fork (leaf 0x1ca1b432825) (leaf 0x131832))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x4207c0e81b)) (.fork (leaf 0x111195) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239c72869)) (.fork (leaf 0x1ea1d439835) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd259d338)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3346288d)) (.fork (leaf 0xe61ac32863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x5b036)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1e61d439833) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc357f2fc)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21a433865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x103145) (leaf 0x2023e440879)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc718d3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdf5b736c)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 0 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c140d78f06860f1f243e381948603228c180430394ee2024371870e860322840ca4235846a0bfe42c8a868317062c0cf42f794ee202417b42fd9092289c4c842fb914e065217cc775150902860508a7e85ef29dc49786ef0e1d0bce19b833103250b2e19f82ca830723640c188de85e329fc0c4827485df1eac3d882d085d7215446c42e991c22c8c46f42df9492223446c42dd83fa29f216dc96912d6065216cc71314ed0b5e2ee8a7e85a3239c16842d5924e247c54b42d3878a0f1c0c942d191d6067a166c71714ed0b2e19c8192859304ac096819c858f211c4dd8992858b222c447819485870efc1dd8192857f0f0c1e08192856f117423182ad9112245a14ec39b0742067214dcf271e6d08461088d62852f08446b042938422357a146c2111ab90a2e1088d5a838f071c6384289838e31ba143c1c718d90a160e38c6a8507071c63441cb8396318a140c1cb18c109a60e58c5e84cf072c62e42658396316a0e7c1cf1889098e0e78c4284bb073c620425b839e30fa126c1cf1879092e0058c34849307a45ee424783d22f6a122c1e917b1090e0f48bd6847f04fc5dd41d783ae2eaa11dc1d7175107660ec8b9c83e307645cd41cd971a07c40e68b7e847307c45bd423794e21ada11aca73061d05ee537817a8467212c542422f908a26ec4344221824229e210fcd7910b235ea108cd5700023562105c1f914f9066653981970331081e377891083df021c03f41e186ee00bc1bf41d597662ed40e9c6b5012e2a0a0e7cc39034a30ea0e5cc5718b2065e53e819714fd07266238acd1891071e63281a918cd07163788a80821730946118bf7158e2fe2082cc0d020a303a005c00b183e30346078141001607440f48c1f02162f345ee8bef001607a409f8c1f021630846028c0717ee2fe45f58bdb040e2f2a0a0cbe1158a2f8a085cc0f181a2f0c55e8bc48017082c08581e917be07445e881e11782075c5d88141038e07240e581cf038a002c79a8f331681002e0058b4e838b07145ae41cf83a62d9a0e5c1cf16e907260e58b84838f071c5ca414183aa2e8a085c1e903a204fc0eb81d917e62fd45f08be317ba2f345e78bc3178a2ef45d58b9d021607340e48b7d16fe2de45b6814116d5042e5c68b871712042c0f7420b83d2074409f8c0918162fdc5fc81f317de2f745e7820797762ecc55b8bb483e72fe45fb8be115862f8a0f8c1f116d206845b541f183922db20f7c72714f107a65e981a717a9074609f81e1177d04fe0f481ef03a207340e48b8f17222e245be8b7f16f22db409f8b6a83df07645cf41e983ae2eb20f0c1e103b207545d041e183ae2eba0eccb9700062e620ebcba503462e9a0eac1c703a22e4a0e3c1cb038e2e0a0e5c1cf03962dca0e7c1d3039e2d920e9c1d303aa3ccc7988b3e83ab002c5a641d3838a2d6a0e8c1c7039a2e020e3c1cb038e2dc20e5c1cf03962d8a0e7c1cf03a23cc47978b3c83a3002c5a541cf838a2d620e6c1c703922dba0e3c1cb038e2d820e5c1cb039a3cbc7968b3a839b002c5a441cb838a2d5a0e4c1c716be07240e58f2b1e522cda0e5c00b168907260e28b52838f071c0e48f2d1e562ce20e4c00b168d071e5aa81c594e62d42005ca6f168500260048b03001506de0048b01001506be0048aff001506b60048afd001506ae0048af10015001e0048ae1001500160028aa7000d06a60028aa5000d069e0028aa3000d000e0028aa1000d00060008a9f000506960008a9d0005068e0008a9b000506860008a990005067e53a8a71152506765398a6f152106565388a75151d064e5378a7315190646533800a831b27dc005418b90ce001a0c3c865000d060e42f800682ff21740034179906a000a0bac833000505ce417800a82e320b4005416d8efe001a0b4c77d000d05963bc800682bb1b5c003415b8daa001a0acc6d3000d055e368800682ab1a4c00341538d22001a0a8c68b000d052632b80028287194c00141418ca2000a09fc64f000504f6003864b000904de0038649000904a600386470009046e00386430009046600186410001045e001863f00010456001863d0001043e001863b000104360018639000104260018637000103ce0048633001503c6312800881df17e400440ed8bde0022075c5ed001103a62f5800881cf159400440e588e60022071c46d00110386235800881bb0ca400240db864a001206cc3230009035e18f800481a70c7400240d186360012067c2df0001033616e800081730b6400040b785aa000205ac2d1000102ce166800881630b2400440af858e0022056c2c5001102ae0d680048153069c00240a7834a0012052c1a30009028e0d080048133067c002408d833a0012041c157000101f60a9800080f7054400040798172001203bc0b7000901d605a800480e702cc002406f81620012036c0af000901ae056800480d302ac002406781520012032c0a70009018e03d800080c301e4000405f80ee000202ec06f0009012e0368004807701ac002402f80d20012016c067000900ae03280048053018c002402780c20012012c0290001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x29dc3888b0d059906de21d81b70aaa180430f412594f6079456581e68243048409244dd8fea2a0205dc1a70175136e3d48a7a87db0fb454144d9800220ea26bc993150913564d88a8689a726cc54341af835e2962268c00510d1133e4d78a86899b06dc30f40fb81f629da265c70f14ed13263fb8a80898f1fcc54044c591922a0a170c00105c1130e4658a82835706ac4ac44c1834a057a1f5c3eb15050fbe1f78a8287e30fc454143f587ea2a0a23bc1ab08ed0fce1f98a82897f068c03f40f581ea29da07fc0ff14ed03de07b8a7681f303e453b40fd81fa29da25ec1a1006107fe0ff8a7c865f001419741b1835206c225dc1ad0ad507ee0fd8a7c8973079453d4071800601c225bc541151112d629f8a88859f06943b1426f84de29fa138c27114fd09b61368a7e800f001c167427384e629fa259c545151112c64ca8a84895f265c54244ad8f4a29ea255c79f14f512a63d38a7a894f1e8453d44a593322a12251c1b714c512860048a6a893f1fe4540449d931e2a1208fc11f14f1047608e8a7889371ce453c449583461a7a249c73d14f112463998a7888fb1cec53c425d8e6e29e2122c7f5150107663f88a80828309740a08c2d185e3094611810b048a0504616810b184630946178749181e304c5fe81d917c207145f1424594ee04cc53c8c0d18262ff40ec8be10dfa2f8a0a0c47d048a303c6068141048a3034249847d092207645ff8be5048611040ea823b03e211b411c8b77155a2de2249c245181a11f453b8bf917fa12440ec414197ee2ff40a081d889232f840618be2891f38741b88e1e891b2a0440483a483c7078c53d434386860d240c9448b819603240c944898f6e0b42243ca7d037e063c105448594ee19ac18c448392222c9448b42fd85fa2a12091c12314f11206025819c88db11b45c54245848a305a223c4471df511fe2238ef888fb091460c41d583aa2eda220c441178d11ee6e583a31b9907e60d183bf03f111e670e88ed1c3d11d604f8473929629e2238c92f0712244c436819488df0ddc06c837887630d2c1a2891285f334f40e48d3a858329dc07b8abf01e9092e1bf8aab06f5091e03e807b041508061008a7c847f0b5448b41f391d2239454b41e994ee03fc55580fa83a3292c0e7ca7f04ee09ca0e5c1b50a8d072654081c9058229f20e4c81f14f1071e08283c482ef10044768a82827f068432d410582ee0be453d41039b960ec46e640d5922a2ca4488400b839211bc0e381cb03ae31540e78247047e002c09f81d103d230d46118c3717c207cc0818be317c230946118bb3176a03543828a7682072eec5e7810517c62f846128c2317862f14081871b14f104165ee8bcb17b62fc46028105183508fe11f8beb0496042c60042478496042c1238c05183a002c61b446f837a31fa0e4cc93192211bc64081c9190511be0eb8c5105020a24131c1bd18f9075e131846f048a30740eb8247180d11be6198245182e30346078c31184a2b24611424583ae300c60081f303b307345f341d7839a08fc5f641cd848a11bc23881d703b211b40e6447183aa2ee2237c441179111b653e8b8900b62e1a235cd49000e352a22fcd87000a362222acd950696365a229ce59129a395a227c44f150a3b344f08ece889f29ec766855f1d9d111e5428ef714563bd2222cf17036e3c62124cf1f00123c82123c23f17e2092422081d1179908fe123844503aa08fa222c441179507565d981d514ee024c5da41bd98e606f46398a810f0e31d20deca7b18ea06f4544421f843e2a1a221c27b04aa023c0458a83125229da135c26b14fd11065e180a1178907f66118c250eb61d640cf41f9811201fa04cca7d03f202640fe443f832e02841354433950a2654590899684eb09d453f442d80ca01a4129442b80f201cc129442194562a1220ec7a314f5106e3c38a80882f1d0c0cf43fb84ee09e413e819d07660fec54a4415844608940c94413944e256c50d44118a96155454a440f8e2a29da206cab904ad102e13c816f04b110262e1827d04a90fee2a583b506fd0fa6112807e87cf09e4111816304b10f9624c849703250f8e1c983971562254c53c43d3950621244928893144e0f4a1a5c34b15110f6e54188cb164223321ecca790e6e056439943d7853a0de21e9c8c715050f464c88a848317238c0c588d8879f09e413940a384d609c405183cd84f606721e5c2ab0fe50f2675689bf1d5d0f1e14e8394878b094c5598256875f0d2c2a043ad9be622c46fa43ab8f661ee454b43a994fa0e4416e838d03f2034c04c819c85f722a417d43a595021e0c3e387f287332924543438b90d606521c4c8a710d6244a1b9c8090fe50dc647c88f5033d0dbe56881fe86cf0c045094363995e33121b0ccfb04fe33f21afca49114221541aac8e3161e2372092c12514f10d4e4678a8286a321644d943398ed21d8a19bc53b15110cc65438a4905b626ca196cedf035a3b820c5c15b0315049e53c82bb024d0cae0938a788653252c174412194f22aec09040a181421b2c53c43279bde3812192ce650356399a190cf0106410c562b0831486472a0437787f686130c24785432186123c2218fc9b9136e2a5a18ec6e50e210c6e5228a3f152d0c6653b88090dc61c42189ca45103a29aa0b2ca7b0f4605943d0430f8ede067a0cdc56103350c3637789168613)) (q (ReplayFast.packedGroup 6 0x754274829a8b7329ec14d804503a916de0eb8140893730940998c22830f10e4217403580aa00d20bfc18702fe238a01ac0350979054624d8151092116ce3a28747152d16c65868352809300cc02484bc8b5b113449d8a82874f0e9c0ce40818136020210dcca9043632aa0f8ccb5039b325c22f410b839a042c0f845ab9b5636fa07dcca90f5e32aa015c0fb005603da106cca9041a32aa2d3c2d106aa0ba442986c7033d169647586c711bd130e7468ea0868f098c144415b825a29e20abc15b02ae130a1a0c3470682064a2d1c09d017516865248a868b3f0b2407e414b91c6056c46c4145984a308c0a2814b0339167620d8a7a897f38547154081810212fa2cacd6505ea359a185c30b05c1054e2538153095105de0bb819c8b1f3364677413f8cbe04fa2c5ca770d662054265457f82aa09722bec0c5018e064a17ac23305ea2a0a2bcc92312620c7a2bac55900820dda0a7c26f15a209c20a6c14f029a2a522b9c1d9163613222b6c663027d15ae0dc81928ad31e143c181948acf199409f456593c229ea19cc7830671158e37d8a7712521abc3a0880905b115864ae895f0329157e42084d88abb064c20a815e8aa726ec4de819e8aa306d453d841b06e5025604a81d383a629da2a7c1c90991049653d8209007e04921b7ca7d06de0b722a6c33b018e0d3a2a4c2b5057a2a522a2c81b0ffe1372288ca830b7a02241f6450583920762281c20504120672280c08509bd0d3e01b81c109790d361a6834f032513fe4b18965032913f6495844d15051106758844089f73a2474e428d9cf2393414644f99c4638da27bcdf91c2513d66fc8e0c89e737446f344f19b4e36ea22acda71b810be617c845489df340468a44ed9a02346a275ccd519d511ae66a8cf084cb09946624469990e3282018c0311935117e6438c9a88a7114c2828e9e88a7114c22f85031cf5114e2298e8a88bf117c14685011c9d117e14584ff1c710a2e13384fd1c49099e13384fb1c1d099e13384f91bf5099e11d84f71bd108ee10f846b1ba5087e10f845f1b79087e10f823b04ce0a2c6b6421f843e36a211dc467047613d4696446785e613cc68b42f3850613c46814283850613bc6764283850613b466b428384ca13ac663426583de0a0c65841ef8062099464e41bd8346004c15f81ee806309340de8c88801f003c00681a100aa0bcc018446588c61192227c829104d111e52d86ba888b11a4233431788d20c5a0bec60d02f907360e6851083e3073460981f1089e30aa126c1cd049a111460a432d865a111a284c509088d1436284850c8a873aac75e453f9d523af229eceab1d7514ee7548eba8a733a0474b45379d023a52298ce43052d14be70d8e308a5b3864718452b9c3638ba294ce191c5d149e6f78e068a4b371c6ee45239b923772290cdc91bbd147e1438db284233484108451d9a46084228dccf71a19146667c8d0e8a2f33346704515999e338a005c00b1979144e0058cba8a23304c12641cd8a2207345f4451197ca2ffa124cf0f04910a26786824885033c3c78942639e1a3c4a0a0c141194908e60a08ca2801705040058ca683af08e464541418a22098c14482810282075c62945118472323a287c23919190926788824886133c0c18444479de6111a286cef1088d11fe777847e8a173bb423f432d9d960cb2284cec9065911b6762846c88833b0c22045079d821102282ce8708a7140c73b42979caa0a5a149ce5305250c96728832508a6397a192c3251cd9140e28085031c96114c72d4503864a39a2280ce3509ff388427ece0b09f737dc27ccde509ef373c235cdb908bf087c6d242879aea0a1a142cd73050909a66b7826888ab35ac133421f8516115422f8d69043e35f222fc45f1b15115622a8d98842334dc108425b9a66096a121cd2f04850be6695823a851713d4145846b1a520be469f446b88d6353227acd1309e733fc278cce909df334c276ccc309d732b4141cc9904cb06f4642424d985207c20dec44f037a0a0c1328c4b184e09320dec1bd18ed113e608844597ca2fea0eacb7903a90a6e5bb81d484930a6c12484451e3909261248f2485370a6c22784451e35113e1248f22865b0cb476e844f1da90cb61968ee688db11b476d844f1da511b61968ee48883110476c844f1da111061968ee2852f0a5c2298e62852f0c9473842938526114c7304293864a39ba146c28d08a63972146c3251cd50a1e143828d043e3612146c45f1b250a1e22a8da0850b0a14143821f1b050a1e22f8d90850b11546cf426984d20a1410f8d80850b117c6c7426988aa3672133c26704d2087c6bf426988be3632133c4551b350846108826705f2351a133c46b1aa9096e14b825b05f2351212dc46b1aa5090e149824305f2350a121c46b1aa108ee146823b05f2350211dc46b1a9d08e611c82870282313c1344239837a31ea0f8c1f1050a099c12d8c4c83e306f463c41d5848611040ea823b03e208e423644e98cda010c53b44e7950e258454244e59c92391c2728e47089a3922272c92b1505118e4a9846314f10fee13d83fa8147028c53f43e98346027c1f4415f834a06fc0c7815e80ff068c042807e89c7068c05e809f00fd13865148a84881b09e40b7840d08150ce60d2833889bf068c1f443cf94fe06241e7431380120c4a117c1c91041079e002822e83cb) (ReplayFast.packedGroup 6 0x65c5438351072d14ce54183350b3e0a744498533033a00f41bd83d7046613f447683528c33041454284d7095e08cc2b2824a8c2f06fc53e461594f2182e53e81d183a213fe53e80510722017416e4493950a289c4ad84c487b7167c53f41e1804e2a145418a2711262a1c4ad8a49143905860b08041053a0dea0e9c80902ce29ea0a4c149150e2cc454241498b1a164c0e98335029201ec2c6859314fa057c53f41d383a6059c53d41d394f606e426081e114f9024e04981d283c729ec2ac81e287b3000c0ce415783c229f20a4c58d0b26052426081bf14f9052654380830abe181c01385830b26292454188931502059c0b18a85144e28743e483070ad22a0c44985cd150a26e44db88ed020a2a041ec8a811506224c5428a27137226dc08280030aa613fc489891706a6055c1ed81430292118c4bf815d053a129c1c887e3009e124a1ecc19d01b6035c06e860b09fa24a41bf837d14ee159402184a7095a1f8c1f1839707262444558814907b209740aa85528c170f8c48b44ff89fa24a453b803d07b203fc120823d05810f664498a8114f2151416a894f103a24440a483d8840f1efc5168a1c8107009c541858d0b262a1427f8207010601f430544c589ae2c5c2524207898a21ac1a58a83144e210c08781171126069408285130aca058c10344c5898229fc0c78a7c840f2a0c47684c506a629dc27e8533040d13fe421810f022e13fc44984d9075d078e02081e28c2700f41eb460b8b1a164c26081bf14f9081e10383d7866a0f5a2afc02715022a1c38086ff05b606940ca8a8311da21545428a831126210c2af459f82c609e41e2455f8abe240426c455f9506210c51383528a67036c06e824a8957215426c43ff94522872058c3170469009e013858d016102ce377870302b602ca058c33501610ebe42a8a8681ff29fc1398abb04dd00b601680fe848f016453c41ff94fa07fc5578200842f059c151825083d31bbc497891283a301641d440e7889615d2072c86b0abd02ce53b803d089603f2058ca7d037e12da056c41b096d02561558250804f02542fe86030aee16342c185930b2214d429983af0982156453d8a8102c6009c37787030df61c0437f8a79015a2a0437d8a790dde29dc381812f054207a2056c1a514ee041454289e10a26112c10b83ed07fe0dac2cf40278982226c0b18a7b004e02b45424027913613040588a7d07ba08041238027033a0ffc1fc8410816329e4058840501de2a1c073826e8163039420880e107f2067453e8051072102b654080ad0ae607240e880b112b62a1a058ca81143a15cc51481c9040202cc0588254815b1efc53f81cf04ee02b412a40e781420ca2072c0e501ce2a521eec2bb14fd0ebe03d8a7f02be29f210bca770a96104422585f907f203f4103c03d033906160c28a7c81ff1bbc381815b01fd078603d815f14fd02560f0855903c214d41ee83e1150217f4301858d0b2629ec2db8207150229ec04a809105ed081e2a58a8513c2024453b860b042e29ec53f8207031e29f2103ca8114fe28445028a0f0f92181c2db809114ee1bbc2c685830b261304082824107a209bc13981c91576091453c856902ea252c10342178646072453e8217031e29fa10bca7d14f61304100820b020a009c0ce80dd07fe0fe41ba8a9509d2085c25541e1812a181c540858d03c2184c54081b9012229dc377892f11360ebc489461394f6024417bca770cd60bda308ca49150d183e4ad860d949228720adc6ef0df6056c53b41e18b1a164c19a83dd07c20dfc0f080dd033a182e53f816302be29f2304c3f107ea0224173819280cf0884033811c8c0b1c0417d40c381861bf453c430194920c0450e44178e82105a25cc1e3014e12e22b2c5590ac917fe12880a904a917ee176837e8bf304bc0988a948bef278419a84b48937042c126849b18190dd61ba8ae906f916e62de83ec8b6302c405682dc8a1313fc2af44c5950616c426244e59dae1422229c4e50b7207542ca829b08a514c62728530851b16e4272828c88833b5c22045079dae141a192c4e50649143e14d850e85f3165417c42698b2a09a2179c29b03aa0bcc68d42858b2a0a1228fc5950a3d08e614d823883af0a6c0eb41418536050210fc29b0b2a075410f428385360754141426783aa165414d82668477075414d85950476379a018c1d5053600c2233c29b03aa119a0f7c29b03aa07ba126c29b03aa0932085c29b03aa042a28bc00b0a2d145600585148a1b3b5c286432d9dae0cb2236ced708d914e62dc85388a6f16e429b429389ca0a4a14bc4e51c8a0a5a2fac5b91cf917ce2dc8e7e8be31b9c37581948bdf0d8468445ed81b6067220eca7b09b62c5c20e45eb9512070419b45e9874200f41be45e5984a1d2461145e3820a1dcc12c45e192b6154c25745df89fe0654421899a8bbb067c428818a8a2713fc28981948bb7211c0cf426583aa0a6c64b82648baf24a437689128ba713f421e89188ba3173c1bc40f7854603da2e7c39d073e2a522e6c86d0b97249448940f994ee03e455980fc8b932a242ac81b5096d1716045827b04b1170e2d085e28b8311ec6ec45bf995208343d98a7a8b6f20240488a768a272a14513884307a1002e14d85130b7e32542dd85b7001516fe11c800a8b77083464045b99ce6139c73a429b988e041462441d58b72))) (q (q (ReplayFast.packedGroup 6 0xd3a163c2c7150906f600681bc8ae715cc5404237812608da0f8c46903e116fe2df8caa88d3143c234462392521b9448b46219492286a308c33508221334308461f94922a1a30eca49150d186e71f8292858b0b140ca817911c5186644786c905d1185e53b803701f9185633584e906ed18462e7837e855b117421741c592520ab2061c0c3038a29da298c5310a6d101e20384791505016e02d8a7c8247227c15f8a83129624a448b406994f2048c558832a80cb019403482548c1b389c302c5f51c760c922efc021003209140e480a3013a29fa0a7c021003229fc1e6809d029d0eae65483ab195504e609c874914f1175e0a78a7e8b9b01cc03c825480eb02e40c9406d80da01d412a440f94ee0b64582840e891332a465580fb0911172e45f88c107a1168e0b6819e898b008400f8019079a1312203ce1d080e387a2b2c021003e30946118145027229dc2f28a78804b00940c944f980da1592146c4f90519163612281c904e107a60f4838b90da0e2a2b2c07504a5157e06e819c8a6733bc68244d994ee2fe424d44d792362c4c48844c58592168a1e6c27907990bee2e782fa88ef0ef42de85a8889b3bfc16b8efc8827226444e819487ef1bec1edc89b1296120a1bdca4908250d46231889b09050b7644985ca85b70b9c1c041e186f62b8c1bc41d38a6a0b720b5c2db0c1900be017804b01e9020e0b5891680fb02f405f8192804f2a142c885930b0616342bb8607004e020c0e9835107ee2a1c03e833500f603fc054829d14fa29fc15d805904d60e441c9889b14920284231885911b101f603e88931506112c04883f080fb26fc5988a7915021bec19a810500fa0784524894b143a245c1b984fd053a059c53d84b713c20f4417a83db0bd222ac0ce832f10b20d52224c5f31d210fde2c9858d14fa057c53f41b994f606e40f1435183a6009c2bb859108920d440f08167020a2a1453d89dd07a20bf41fb43518b1a164c1a84449950a256c54343898712244c436830687ef0bd41ed43d381220f4a17dc54b082217e4224845908ed078651381e083a7009c30385770b1a160c2c9859107ee11345028a8509b201f4082816714f6074c4f084d683a7059c53d8a8114ee074c03e86ef07a2131417d44d98b1a164c53f815f14f9135e2c68335096d13163c28661094d130657183f0889b2a142268a7d02be29fa226ca8114ee1bbc30b807b03a613240e4844d1406289c0b184c1098a13f41f8824104e513060e48a7d14ee1bbc0ce84c1061a244c231834b075201644a58a78889b0fdc22644c58dde0c340b5c91308c605aa260ca8309fa0bb41fa444d950e226c5248a1c87ef2a144ad8a86875f1c0437f819486a329f40af8a7e830b047455f811e82c3028446c41578142237204bc1050939020e0418a8712b62a12041c591004e2a040d280830c0a1c0437f858d0aee025c3778a7702c2055c0f041618b26163453f815f14f9055e0d2819500fa0ebc26c834b096e2a140828a270aca177a04bc701034a1bfc0ca86ef14ee0bd41ed88431509020e01386070aee16342c985910106055c04b861705f6061204bc157004e15dc2c685830b2616440b08351150229dc0e9807b029228142b984c703922a14513810509621e5404b83f1048209ca1a8c16714f50bee5408a7703a6069417d82f5150a0d4417a809307ee0fba1a8c335089a29dc54089291086245c1a882d8889b0fd427e8913122e0b640ba8351860e0d421fbc6a9108606521a8c463064607243908614860313f41fa418594fa057c53f4161889a29fa0abc35102ae061417a816114f605220c2c351010616342c98185037e29f20c2c1a5150213040cb8301150d05ae1a584fe82c305ac26b41578b1a164c0ab85910aee009c1ed8351034a181c04182fb02c201ec1a881a50c0e020c17d8027150215dc2c185930b2213140c28a850292210c4248307032a15cc0e4826b0142125445e891306960a7430c416194f605ac54284d7109215640b084fd066a15d2180c6110602134c42a830687b72a0c1fa8ab507dd055e0ab84c1037e29f20c2ca810aee16342c98373030a0f6c4018163098e106c26043db8b3e29fa1b9c7bf07b50d4601385770b2207845138a848107009c2bb858d0b22020c50283510106289c542435183c229dc087810902ba29ec2ac8617066a12da0f0ca83089602441f8415d950215a41b940839502020c3df83f681070fdc01386070aee16342c98591142229fc0ae80830122085c0f08a7a810729fc2cf8a830b9a0cd414e86190105057619a853314ee043c0848a810ad2202433082450abe24a40f28917099605743908a790bae059c1a845d788c629dc5408809066a2a140a4841d108e05540cf81a9053a08cc53e455f812e0fd417a81488a6729ec0dc8559096d0586489834b02c11316541844b07e90fde44d83f6889b057c53e43f78c2228721a8c15f14f908ce02c8390812f2a0c2268ae30996025c1f741e188960fdc1f8823302931314542408382be29f2013c6071502180c2bb858d0b26009c2af80830292078450787bf141628141838a7f06a2181c54080271506224c04181e1060e281450781490b1a175c1a5853300fa041454284af0aca12da299ca7f0b1a164c0af8a7c86a329dc2cf8a831126173419a829d0c320f1407782770a6614d420884c101c2) (ReplayFast.packedGroup 6 0xc141ca411b826e046a359c4491d1a3a947508eb708ff3acc236847e8d33214c42384d08d03375c340413b984a04ec61144ef984a308c34c814488ff0cb42838321861211fc140832104910be627782f88d63001431846ad8c4a3a92277c68f09dd1aae6d18db708f613ca353cdbf0d351a9653f83611a091a8e2c9857704a1073e53f82b5039d157e68e825a80bb01742af469f996619f234ec39b0bf51a6e6ea86808d3306a431843b3876618fa34bc22b045a064a34ac2b5000d108e231842312350cbe1cd832e84db2b6c13646898a621a22349c25315960952348c36319b51a3e1b184ea8d1b11fc190468b9b5a36fa344c61b068d1a1e3028dab1c4e36fc70886859baa1a046fe46839a32090a233c46705f119c602980bf067d166e15c8220801f00dc0074451855211442cd44f389e213ca08dc11b05a21b1c1944185830a29e2337c09d033919a6333874303c90b6613d82d88cc70724139464d8a6214ea2c4c88d0b1115ae13b827486ef2a14423856a85b3027413a429b83ca0114334837705b1011e019804681c70a6c54a837f01c610ba1d3ca871d323a841d3450b8a160c8231cc8891296188a1a3c6710cde0d1a0eac66f0cc619340ea42658cc6193413244538cc61934337863908a513ce33784f285e7193433182f28a4f19bc29343278cde0c9a10fc64d0cc6087a141c64d0cc60a0a133c66f0cc6193431c82668063193401844678c9a198c23341ef8c9a07ba085c64d02150d8e33183628a2f198c28b400b8cc6002c6668ce2861319c418443218ce20c82340c66f1bd519fe3318cca8cfb198c664467b8cde37b2023c047097916b604e811e86ef16b41bb40398072032a33cc43d0ae908ee331866f0c9a36dc11d467586c23392320c6410ce7289c0488a82827f19dc09f44ed89da090a171c19d053a0b8c1be407780ee012c2af435390920d4a338ca871dfa293c77f466f9bc2227c6f1466d83921322334c2d9160e0b32331ccbf0452330232fca890ab212ca2f7ca7f19ce33cc2f74229845229fa01fc03f07ad04f62248ea4825304f40948553150915ae54289bb094906ee0dd856a84b3103412c465b89de0be232cc03303c10116274804514f509661e6819d011e096232bca851376052232accd106c23364299465391ba2cb446d46518ab612d2327c335071913661e68274849b193412684d88c9b2f840618be28b47336c67785a28b2b0c946e14291853a0a442e7424d849a042c2f28c0e86a72a0c49283528877156425a44318bf2053412e42ab837e0704169429b886210ea145c2431a0a3462039c3ed00e60fd20eac63905560a6c2ca81d5051638f2121c63904850be631c82f884b718e412d451d8c721472108c6390421087e31c821e847718e411d464b8dca24bc48e46498842286a323c44b1505032e06580530979018e02f806304d517066e285c08c8b226c5094641884228a412845438ab610ca27dc543166213ea2dacca90f6e32aa2d1c3611a0912762ad849c8953054c2d184a88b3716d42664543917222d424e44fb917222d41e844d5950e133c59884d4868f18e474c8a8708d6341468c82431b5636fc6ea8deb1bfa384471386050c4a3a942a184eb09de0be427884f309ea0a347478ea11d7211b41968309068e0c8423f8507074f3acc75a83c91d0a13ea081cdcb1b9a040c1d34589944e183a28ac3890f8e0eba262c7ff10162a5a226c63f038d0f1e27e89250ae903360668a7c8287050c20e43c1800a067a0f8c08b020105ae050826e82470c1c30740cf81161312066ca7f0c722a242c880cf019a12cc05c801700220b4c1e08a830002227c2cd858902d619042ac8c8103ae050465f8ccb0a2a2a147418da317c63afc6f1844d08f238246f98e3308f62a1c5408d111492256c1e4820719a2339c1b08cdd0a3633cc1088d091b6e147c68e852504b60c9c19285291b8614c46ec8ded1c023854715861b089214f4091846312960f1c53c4123838a29dc09181f1199233646778d051a32090c6d58dbf1baa37ac6fe8e111c4e18147468ea71d6e11b41968309068e0c8423f85071d663a8474c4643853a0e4a320c64300b21902321ca8107ee29e2320c351071905ae54086ff0e020c1c543816b144e2a1231fc27d04ee2a5231ec09d00d10f1e53f82bb00b2053c1e783c689370e5c55883928247005c008810b0936303c0918bf88c770f340e346399a4e0a9c69241418282325c64f4637893a18d659883d08c67108451383f08c631d3c3aa819e815f09440578252849f0244151825115b6093a01ac1bb006918be03e81bc8c5b016422e838c80db06741e6808f00cb01b42e68065017518ae45082ea8c5311e4713462785a2067c42988e2887710ec54a45db950a289c2a985e109261dbc2ed45f39136252c48843f395060fcc55c83f48a3314646738cf28ba32a1451483d08a732494449891c8a6f10442e84297852e14e2134c2970a6d090e1218268847308e465b4141828232e229cc5f30a7118962f98e92850f0aac7118e3c850b0a142ca82871b6917d61428db0864b0a146d742ab864a17d2149ce4105250a9e1538a7b0556206453b43a989fe0ea2091c2d3024503f653b812d00fa03f2284c1170a1117862f08a848a27144c54242079126081a2a2ca49150d00d605f8034869f1514540433f867e)) (q (ReplayFast.packedGroup 6 0x30c380833514ee053453c805914fe0aec07c8221053a091c5428a27150e29e452481230c560284229832a81f329e4095863c817b0e9c0a68a79023a224c19a84a3074e053453c83dd11260cd402c8a7f017a04ac04e80cf0b42047c476846311c60bfc24d8357096502f60a68a79066a114c08e814d14f20cd41ee822101f2053453c8335017a12cc0e783570881128e53b8929122e118c11983570965088653f822705ea09e41e785450ae22a1c2498a851662289c10381c707a207164f084b281f329e402c82c9033a0a74110803d048e0adc0e284fd01f1114e06880d909350e9e0a6811d14f20f7444983350b26160c2c8814f079e009c1d38a7f066a29e41f48671053a064c220c0b509350e9e53b8929061a118c14e8232864319c40c9428d88360cda0e7c5eb06b60cda0a6ca87023a1bec2518a7f06c2339c68885930aee17f43018ebf11260cd471982f5150a3a0c2498a270792256c1b681cf163602b43c287830ab6325c1e88773038e1e4c3c48cd104fa09e413d8277190232ac28b810303ae08e428d8c9f19ba1a7c2f786550abe1a0c14285f50a460e246d183570a9636ac0a685c10a4e091c23c86390be629242c4891717f21f241268db70502117c35d83630a5613ac298865b0d5637fc70b8e2b0c36112429e8e09058a384474c88ed075a389c75282fb09ea181475b8c0d051a3a342368453074e0cb422083208637132450e881b06350e2651386fb112624941c482e3103613220e7ca8505ea124c4db89b912b60f245138e830df629fc1b08ce71a223afc4498e33069e098c0e787bf1b46334423d85c90a2e320428d81d70612050466e8cf31a12157c192852305c624a416a8bf9103a093412284691b6e3a6464b8dc308be376433e85270caa1a0c6d582810d761524655836309d6196c3558dff1c2e14bc298853b08f238ac30d84491d4a3adc236832d04921a342838eb31d423a343028e271c1238422a6c60505261aca2a4c79d0f360f42171c9b713721bec48b8945129e0c7c26282e289473afc08e8335066e12cc0da855b19022a1c5428a271d06106c17a849312b604841e842638df60d3c44984c703b22874405881d0636251411f41cf8df6224c4928483071225144a784c5098d048637d8a7f06c2339c0eb81410ee6334466e8cf31a12002c28d8d110abe0a144db89b907920d3c4498e3308f218e41fb894b17f2368c11f824d08f60c946db881d08d2148c6e182451bb23a6464b879b0a4e117c655867d06c6195427586830cb636ac35582811bfe1aec70b852b1c5614c430d853b08923a9475b846d065a098c34685071d663a8474686051c4e3824708411d839e047453b86ef1252224c40482f5016e12645438a850926289c4de8a7f06da29e422e805909161adc09086670eb6079208ec1cf14ee1bbc4048607068a0cdc259841b09ba072453f811d0ab629dc37788090ac619a42ed8a86823b29e422e8059023a02d4316436d94ee1bbc40485630cd2154a08eca79038206fc0c9848b02390d6e0df8192839f181c1a282f5111a10f41b48a85144e073c27380b70b2e12642cc83e5029215f454380c100fe26f421789b7137229e405084630df60ca416f88e505a2267c2c4815106261f8c40d82d505c60c7a0e7ca87068a0d6c30384b306ae091c21e833705560dac2ad81bf150a289c17a849312b629244de83d1040e073c217857d016a0e5a171c9db0945073e0828a7f044e10f41a286070556030453c85550a960da4446845b08ae18fc2d381c7000616bc2b884110a920a840e783cf0b8a178c0fa82e3010a29fc243819286d3015c2a6435b868a181c4468a8513ba0db427380b70b2e126417e857d150e1da4513860f06b60da435e87c9048e29e41c586fb0a710db61a2860706da12ca36ac003079a175a369c7bf10061b462638b15093d1b3e37784c68d9b341412d467b864a19ea353cdd90a4d078e53d82a303c50a066db847b0d4d0926140824886570b24195465f9c4e0a4a156c33b0cbd030606082ac8d97118c29c46c38bea370a271c22709320f9416983e888ff249423f42318462138a072c56101ca0652360c48b05591afe38086ff075e158433cc84309550a2619d867884c7098c14446bd86660ab2352c10b08bd19ee6e1862f9bb219fa28ace0909e914262de809104a90536612814d184511fe2c4851510d621542844071809e01c2235ccd119b211ac35243b79d4211fa148c63f076e0eca147c291051e173a28ec013002a18ba142c51d0509084610882848a3f147428f43098422147a140c3090501098e18482628a4f19ec29346bb8cf6380a33fc67b1c0108e611c867e8283050433f425b9a3e096a33eccb50cf90bee2aa82fa85370a6c53b41239136048a334c66914ed091e231894b048e0e4227dc4fb15090d4622e83508a13043c284437384520dca157c2a7055d003e05f800e8cdb030c336417b820a05ea2d1c5a314fd166e53c85f90b362a5235cc09f0325093e2de824e8d6308b4042825087d302142714145984a308c3588144867b0c14170411d813e047201cc33d007106ce04483e8807306cc01c45ad8e42207438e81f305d104e653c81390b591ade16885530d5e23421d9c3b307991ad67048e108d330b442a98699033d0e56183858885e70414128424385e6090a09bc29d033a) (q (ReplayFast.packedGroup 6 0xca447286070572116c22b811b12961bec21e80c1010a1a5c273800905fa0a2405e8a8514fe0204071855b0a960a3c31f8151103620740df87730bc6071c15085af0875038e53f845b0c0e10f406080bd04960e7c1c38291053a06a40c482d102a207240fd8273041e175407141bf8ab6150c0a9880b063d06be54281af0212045c1ca8a86835f181c1468a85038a002417e82891902075c0a0800b087a17a46d180bd08f2382423d8e83150e0f2444486fb1296046c06c82991492162453f8ce719a20f8c1b08cdd035e146c68885ef0caa0c242af8683064a36ac29185c10a4e14a41408ebf09660cdc35d854b037e0aac70a80c11c563034134810b06ee3a6429d84770ae217640e383b3079a18fc22b82b9060a0e5a23bc4771be637f47088e27052611247528eb708da0cb4124868d0a0e3acc7508e8d050e13d4355865b09d60d8c64b845e86ef1f1c5428a2712b60ddc1778a490a86144c2d285a70952197433b87e30afe12b217eca85150e0bf4084811707290bf617e83a6839f12640e7409b8136175a250c30b05ae238a101c1b50a06080a24ec0350325124644481fe890f03ec2da819e82b323ac53b8929111229fc11381a70d5e103c0ac847d85d2118c123864f053a0bfc32982d7079d0bbe542876f137a10ca147c4e70881050e17482eb11d223940f98195098a0bbc0a140ed81da0a3a239c05908e5082e0e4820a86a7222451988e906a50dfe15d84868633257433c41af83ae1a7c64b8c9e82d329dc404861506fe0c6420e83a30e8a16cc34c81f31466290c0b481ae88a329e40a88329103607ca221c2ff0c5911065428a27061f2a142a984af06ee0c3a21dc5cf08220dfa032c3cd00ca0672218c80908610bf654289dd0ed2259417e400980122a141b58a86886317c4263421384260672211c1c9067d0f8e07d85b50c4d0f660288390856b0ad42b543a78df6252c1d343b188c6117418643a7871614e21c4c20f15290dee05084de86d722341bd40b5816a02aa1adca950c7e0a8412a433f90121b8c26e4339950a12dc2ad863509390ae62be843d085d0a663df858883ff252c37d8482815707041ad40a5814a02ac0ff4295832e082a04ac803012903b614c8295033903a607480ed036101a653c85f9152a0ae4034405f851e017c2e7432b93ae2a5a18dcebf08d90b8e4db87ff0fce1fa419c89a71342238c25081f285ab084c0fd422d8cce07940aa841c80ff08b403f40e58e021bfc072408b950a1dbc4de84b080cb022c03242638542017a12ec6c911b1096e2ad83d080b7016c02c8490847f06d421d422185fe0e4a0fbc2ff0c8507d66db8dc281b3089c53f40d181a203641f141cb99b214cc341411d8ab2072a05ec55508a102de23481cd0cf9017e10780068013047444980bd016e16642c38a7f03ea047444980bd150e2a1453f8a2705ea124c2cc857b15f6139c1b683350012106c2fb8c9707a21dcc3c98789038e3204655827b00be0d8c22f810b049a30345fc80590576018c311405f823a224c05e8a87150a139c17a8a2715f6002420d85f707a21dcc6688c970f1232ac11c8cdd0f2632040eb8c9f0d3e17bc53f836119ce145c28d865504b60a1466c857b0b32124c1b681c704f209ec0818ebf0df61e1458d8e831c6613ac27685f50a4607dc2a78d110712282c183865b1b4636b46db86ab050217046ff86bb0a4e11e44a588551c12238c70b852b122e0eb402f41f7823a224c05e8a87150a139c17a8a2715f6002420d85f707a21dcc6688c970f1232ac11c8cdd0f2632040eb8c9f0d3e17bc53f836119ce145c28d865504b60a142bd859909260db40e3827904f6040c27584ed0bea148c66c8ebf0df60cd458d89b7137a34441c4865b1b4636b42e084550a4e1a6c35d81f704f209ec08183611d062bec7198051079a036c1768e1d1be614ac6fe85311c2e36dc715861b1c120d1a0fbc1f708c6245c48f89270636282c1d341f794fe09ec19a83a883eb29e402c814f05760f3c0fa8a7f14f201642cc84990b2e01f41f4833f07c907d653b89290dde245c1d88463053a0e42031c4630751017e7158688801302f45438a8505ea124c1b68a7f0b32165c004867107d20f92004c11d017a2bec54282f5150e124c4dc89b7112629fc1b686fb066a26ec4de8a270b3215ec273800903921414122834f14161efc153880905c60b5422184fd129e017c0e48afb00b6015c0fb825d07ca12d4318808507b1017e1d382790bfe071c04283d107ca07042fb4009823a02f454282f5150e124c4dc89b7112629fc37d8335137a289c2c385990af6139c1e78263023a224c05e8a87150a16642c38afb05ea124c4dc89b706da1bec19a89bd0b2e016c028805707ca08842318917124e108c44986fb122e13f4311808500b629fc031805f069e07d42eb823f096a09f4004881d06d6152c2aa843106560912211c07f02360284524862708fa12443a885ac84431bec53f88930846017c11080a2884701fc08d80a108ea2924313847d0922245c3a889270b59098e131834f0846282c3df82e305aa118c40e8245054e110c1d3442391261bec19a8a7f136e289c4dc8263069e1efc17182d5103a09141c882a708860a721ecc36b01e90e9e32180d107b2169a195c2a701e9088606880d9072d0536492838b084502f61d380bd0dde) (ReplayFast.packedGroup 6 0x2840c284590c7e160c2eb405f8bfa180c53c8a7f0576089c02c80ed014206140718459087603cc13b82b500d2175c0c7807d0b021282003c07f14f229fc15d822700b2017c050818501c61164230810d054204bc13b8007056a07b419b405f80fe29fc53c80bd150e222402c80ed11da033c08d8a7f11da033c05e80590242118422c8a7f0576089c1cf829d05220f3c17885d5020e2a54150805e8243088416f411b81aa0e4207cc5fd0179035653f82bb044e048205bc0b700fe29e453f82bb150e222402c8a850012030c48289010236180c57d85fd01aa02840c2812701c6050c22c812f026601a420885cf035a02b4110824b11c617244ee80e510ea21f45268a430ed206ac26284a681ab2a1c03f8a7914fe2224338805901da050c04f81af00fe29e453f8143013e046c2fe8afb0c062a1c37f8a850e02158415d80c301f202dc4828227111219c402c8009034a064c06a839f073a0a740df8a7f044e0a741c1815b079d06fe1e785d50b3503563c18a850b9203542ad89dd049506be1d7800106fe064a0adc58105c1050e08d85fd15f6180c543807f14f21bfc54287010ac202dc48280c314fe0aec44480590012061409380e308b204bc2e784110442092c05689dd01ca172406a411b950e01fc53c86ff150a1c042b080b7120224140618a7f0576089c444867100b2002405e811b01420614093845908c204bc09980e300d2173c208810d035a088412583e513ba039443a887d0a3a08fc3c1876901aa06ac2538353035e238a08dc07f14f219c454380b7120a1bfc54287010ac2030c53f82bb044e222402c800901da23b408d83e5013e0fa40c281270b0a11840ad812f014609c41cd827d04420bec12589dd01ca08fc3c180d482371bfc54287010ac22414444828d038a047406a83af10aa0b7a071ca7f044e1754071410d882212ca06ac2ef05a223944748a850ed210cc0a989b7101606bc17140b780fe29e453f82bb044e016405b8a85150e222438086bf02320e5205bc10d030a027405b86070c0617f406a8247073e0a7414883cf0baa046a05bca7f0576089c44480bd016e091c090c39f07420e6c14e83cd079e17542ec811b8b9e17e413140b78ce2004c05b410d88c6117406a40ed94f229fc15d805901b20ba4095809d08c6047a071c27d04e1036653f822708f9004e0098017039d02de06a85d305a60302042c39b074203b203fca8501c6222437d894b122e249c03f84e715f6125c543811b010a068c364861907ca02ac45588ad0ce217dc0a4830f02a226dc40e8450810b038c444807f150e046c57d863917f2093428781410016002437d894b122e0f1c64080b719be14642488da31c6611e4704847b1d062a1453f8ce70bde0d8428f8d110abe0c942918085083615a42fb8ebf192e07d4147845f1b6e37642da83630a4e336c2d185290d0614c46d582810d763854715861b05320d7c66883ad068d021607184911b4618e45fc824d0a1e050400580090df622244a58917078e320405b8cdf0a3201fc2738a870bde147c23d8afb14fe34442af83250a460d84673811b150a38cc23c8e091d0606fc75f86831b56170429385290a6202141d684890cfe385414c8e2b19a236dc30d8cd901b20d1a042ca8500fe2a1c1e48e991d06038c71984791c1212446d1863917f2093428781410016002437d88891296245c1e38c81016e337c28c84e70bde147c23d8d110abe0c94291811b037e1a0c6d585c10a4e14a4298853b123e3afc4938281041e1aec15c8e151be638ac6fe808481b307341b140858c3638442248e271d4a181475b8e8d076d01fe5428a8700fe042408b839480ff038c4448a870922002437d894b122e0f1c09085fd0c0613f42f480d9150a29fc0a180a1010a106c2b4800110860d7c4568339020a1dcc2c885830aee175c1fd8375006e157403f80df0d61021607180090df622244a58917078e04845438a85092213f42f48a7f028602842fe8603124e247c06c808511da22ac456895b05320d3c2c1857709260c7c2eb89bf103a0f3413d83fb065e0914013824b06ea0c1415385490ab613a401b8193058e1ac2042ca87150a256c07188890df6252c2488917123e249c00483c702422a1c54280d509fa17a430185fd14fe050c050810d041e036414c8a490b22160c1aa82c50616175c0d0827b07f6009c12583750326150c042807f020a037c35142c7820a12b2107ca8514920d3c1aa820f063d06fe6738a7f016e2a1432a81bf0ee628f407d85b5058e067a15cc8c1117e0522086c10d02322a141ca41439296050c2b4885505bd050e44483290df6252c48b88ab124e03540a18a85021a04641ca414389262a144db8a4905be050c107c99f062506fe67385a3039a0d8a090ca85150e256c07184911b4618e45fc824d0a1e050400580090df622244a58917078e320405b8cdf0a322a1454385ef0a3e11ec0e2828d1a22157c19285231d7e29fc67383c91c6611e47048e83144e0a6432a868303ea36ac6ec82810a4e1aec2948e150a6238ac30d84490a7a3a647528eb708da0cb4124868d0a0e3acc7508e8d0c0a389c7088dfd1be6172c45f8121029106be52684c481c70da40d7849709320f9454382d30afa068c4a5807f0142038c2b4885505bd038e0d78a87092e1264444836905a60f942be807f0142))))) (q (q (q (ReplayFast.packedGroup 6 0x252c48b84fd066a079453f802d02da005c2c885770b06164c53e82bb029e0f3c013806b003a01340bd8181062e190c11a406b879e03d40ce824105da175c2a283f50142100446f402d9502181c53c889b03fe29fc00b889b0b06164c19a8a7d005a0904044808f0bae02ac01380a10326015c1b780a7053a190c1c882ff08c623642a2402d83ca29ec53c802d14fa2a0419a86070df605b400b889b0b2215dc2c1859315f6055c0b485910aee05b40ab81e514fa2a0430386fb002e226c2c1859315f608f42eb806b004e020427e894b122d02061f680db010105a64a5891709fa0fb417a80df0b9a009c53c86fb01b6020207ac15707da036c0fd819c805f00bc028839081bf2a0436985d10ab602b2058c0e108c9020653d8809066a0bd401d854f0846281412d80ac80770cd41e7819d053a05ec028839301620602016c16d03ca29ec5408a790df60cd444d85910aee160c2c98a770122112c0ab83ed01b600ec0b68591012215dc22583ed02ae036c17a8335150229e453f80171136160c2c985fd0c0628143df8a0b07a2156c016823d054203d453f85910b06164c01e803701be05a4040806b032601ec1374169950229e437d8a7f1136160c2c98027033a064c0d4808d150e06f413980a108ea072405f832881eb0de41d085cf080610140ce894b011a05ac46f403b8ae6072453e83cf03f60a740b4803b07260e4407a82ff08c6151412e40f595021bec2b981c9047a0f2c138856901422a1c1cc818c807729f40e48a77066a067414e8169007a03d41bc803b03a507ee00c806b014506364a582ea817f05441b8402d8bfe17343098064801f29dc05f8091089600b401b800f0c2e08f429a812b01fe02341eb416d83ca29ec540800714f9050e0a18a80805b29dc22580370581005e0f28a7b002e2a0408d8a7c802f0b9c0b68a05002e000400a81e514f616442bb859315022bec1a1833d005a2bec00a801706861644170830b02da28144fe889b03ca29ec2bb85830b262a0430381c914fa07ec3f6841b015a080c48b88d909fa02840c683ec83f707ec54080ed089629da0fdca8101da29dc04883ec805b15cc37d86ff075e29e42b482cf093e29f40cb8a7f054e200c2db8059057617fc036802d03f5080e53e8463048e0e141d4835d00e5063612085d682db079453d85910aee2a04173816d1012080c53b416d83ca0b9c44d85910aee160c2c985fd0c062bec10182e70252287430e4129950229dc3778a7b14fa005c00080150f7e282c3e483070ad229fc33084dd09b6129c0e482cb05c20bfc0948197087e09cc46c81f3048d04a600a801705960b8417f818d02e229dc54384cf09a604a40c8816d13ce27a44f88447089e08bc4a58417029608dc16642038122112c1f641f58112023c01382ca83e709e413d8291076a0ee40ce41e595f606bc53e403f8ab2006400d803e839f14c47168e290a761532037c06f02a907361a1849c837f062410141ad840a06b20d7c3350b9106b60c48200835728a40c2c89b0c1d05a60e48051079e0672097ca7d036a04ba07bc6ef018603dc53b415b922e22c4471415994fa01641bf4157950613041f74155950601e4260807900de0fba0a1c11b14f9030621c80c08273028446f409b94fe10541e6809a8197064c1a680ca826b1b1424a4133995232ac53e821b042504c65248644825f0824028836e824f334453f8ce706c2087a090c24d0a1e327c34f845f06c611ac6688283048619d42764007866a001a08dc335000d04361c5864a81e703cc1194107872203ce069838c81db202436740d98dde154206ac1c9052902f60c482d4800f2a14003836b150d02de50d854480ff03842084069864e14a2004c55100fd001e00485fd0c06181c0038a770dde22244948917048e0e8c1ce839f0c7229e402c82b715f62a1453f8069150e0aec14e815903521a6453c82bb00b229dc3778929056e2024542866703ca055409c85c9083a0a7420d809880ff082c2b9406994fe29e415d8227029e02742ea811f026a2a52004ca7f044e001c53b8809150a1bbc494800914f2016415b82bb0466193c1d083a307360bfc1e68a8702b201fc2738497016e17dc11f841b015608b404f85530bae09d416b8068816f139c53f8a790576016411383cd150e05644448a7712522a1417786990cce07942c584cb0eb604e4049811f033a02841e780d90ade02f427d407f94fe002453c82bb000e29dc3778929056e08cc1cd83a1150e016432782ff074622244048a85051a071408e822d00fe06a41778165053a198409c80b70ac102f60828252816f1aa420740099112001c53b89290dde29fc4048a85001219a431c894b0ac62a1c1b680bd09ce125c05b855b13ba276c4eb85f7047e106c15580ab048a206c40e85ad02d207cc14d84190652024c1bd40bd950a07142ed40b785de0b4417486c7088101fe53f8227079a2a1c1688699034e06741e782f105ae055a034c19709a5017e2a5839f0495001e07c807f000e29e453f846300b20aec0c28233013a0352003c0b700fe29e453f82bb111219c402c8009000e2bec24b849907ca138c05e807d013e120c48b8127030a038c27e812f0262118421d4007816e29fc03f8a790576089c543888900b2002400386070c0617f4241891709fa017c47680cf01aa0884125854b05be) (ReplayFast.packedGroup 6 0x9f413c81f302d20674053807f072100b653b80910896071c01b8157015e015413e81f3005a14da03cc07914ee01ec04980890aba0004173830b032a15a433084dd059a252c38e88d880f729f40f28a7b1502046c19a860714fe226c2c885770b2617f4301815704a61a8c05781f3055e0acc222806b00b2014404a403b866a046c2b986d10a9e207440d841b015a01ec1e7854b00f229dc04f803b011206740ab825307f218fa058c2a70b6e0942035c279066a190c1c882ff01ae118c471806b079901e619a81050122112c0e38157015e0fb413e827903e60bb40ce8051007a0e441fb80e10a6d00b60708390801f226c0f28a7b0b2215dc2c185931502181c2fe860315f6003c0168a7914fe29f40af811b00f216dc5428091011e022453b809f01620b9c09440b1832602ac0d0805715022bec30385930b0615dc2c881e514f6226c0168a79001e29fc53e815f00f216dc542808f0112024453b809f0f92281418380b115021bec19a80a3048a02b42ad83d102ea17ca058c94b0619028e19a8a7d0392207440d80d5079e190c54382ff0af20cc204fc335150229f408d86fb0ae6153c06c881d10360f3c01d819d05da0cf40c980570c86018c06b830080f301e453b800f005a29e453e81e514f62a0408d860714fe226c2c885770b06164c2fe8603066a055c04f87bf04a61a8c05781f3055e0acc222809500a202c41c8409f950229f408d8a8510121bec2b9854f01b2207440d807b0076027c27e8082813f252c1864095879a035c1fc8465072d020e1e780f480770cd453e80510106248c4988399150e0c7c01d4079801e00b453c8a7d15f6079453d8a8102361bec53f85910aee164c2fe8603012a01e420d844b066a055c1f680ad05ea0bb42ad854b01be0f441e28a05079a18fc2a780e109fd01e654085930aee079453d800f012a00b453c8a7d0236181c37d85910b0617f430184c709ba1b4c50281c9078a0f3c2258335010a03d41f6803d05ea0f441fb855b06f101565408607113607fa016c02d0a89011e1768380805b00b400780178b2629dc2bb8a8111362a1402383c5002e09ec53f40478f7e0ffa00bca7f004e29dc048844b0aee2a1444d85910b262a042fe86030c0e08c402383ed05ce005c13c825309c21efc50e404781220cd42258a27040e28741e280af0f921f1c13c827d03e6126c02382ff08c611640a6815b082217ec059819c808f126c1c8804f00aa06741828192805b226c54086070dde079453d802d0f92281440485830b262bec03c889b15021bbc0f28a7b005a2a1440485910b06164c2fe860315f61fac2ef802715021bbc53d88090fd6177c025858d066a0724025826b032e29fc0f980471262248c3f58a0b013e0bfc24d409f950e29ec40484d309aa26e44db89bd03222a5c0b884db14fa199c123818a80f3091420d856914fa0f740a7833500662a1c23184d702ea0ce2026ca8103ca29ec08d8a7c8097072453f8a0b0142027c1658a8700962364231803314f9012e42a83070342064c173830a808f07241d88a7d00670f3c14e8232805b079453d800f113616442bb8593028601ec30381e514f62a044048323039203b420d8afb0286003c44d85910aee160c2c98603005a13f45428033008e226c5428033073201e453f404782ae0fb412980af05ea0b9c06d8335150203b402389fd07a2156c056404794fe03bc540880906460724076841b005a24c44918a7d079a0134023881b0096038420880ac80f72a14047815504a628a430f8a1c80f32a1453e805900a7226c3038a8103ca29ec4048323039203b420d802d125e07d4048893112463afc0a18df51902160c2c98e33150e0f2474c83611b4634440eb814119a233745fb85ef0abe0c9400585190612325c53e8a811c12011c40d81730b7e303c6738c250242119c093823b1b56115434084f50b82371435d8dfd1d06148470a8e11064e14bc0e74047839229f40238191079e190c17f80d509a9011e543831f0077072404c80d5053a08842694033945228742a2402d94fa1bbc186891308c60d2c0e8401784620fc41f6819301b6067401980fc801f160c2c9802d001e023405480fe801f014c01d8a77005a005c2c885830b2629fc1f4800f005a00ec0b680a2801f01e40c98055001e011c1a880dd01ae0e3a023ca7700f201f42c9859114fe0fa42c1804680f3160c2c9802700f601e407f404794fe29f40ac814f0156064c1a180470339028e53f8a77012216442bb85830b262a0422580b301ea0aec53e406b80060dc2029c03b14ee02440b685910aee055a01dc06b005a005c05180531502181c37781e514f62024016816d002e226c2c885770b06164c241891709ae13f41a5815707e6022404782f505da009c14e819d0326029c29a855b008e0f44502866d007629f2051c46314fe160c2c98a7d07ba01640a7804b033a0cd4079405380d600b400b8a7f00a6181c0f2889b003200740138a7d07ba0134025846309ae0d2c3218235062205f40bd405394fa028c44d80a1013e0274013819d0326037406b840100a62a1c1748463071d028e02c83dd0b06164c051816981ba035c19a8392809729f40268169013e047c0258335046505a653e80ab066a13fa053c2cb0cb2064a040ca810dde123407687c908e1018e031830c80d7181c54086fb1136)) (q (ReplayFast.packedGroup 6 0x11a200ac019002901b600f806c8323289c0c84121887a0662064c0c90365030e0618120841f21ac44c801683e714640f982108417042c28742079a220c241038c970135066e53f8ce706c2066a103cce714fe002c1b0851a81ab03540c9410185920402031c00700c506ce1df81b2830b06143778a76830b082c54285891506061433984210df629e4544820714fa19c410781a503260afc02e420f95121bec53c8a7d0ce2081c1d780010326056453f420b8f8e0ebc5448a7f0002081c37d8a7914fa05641904209812216f41158216840f08245418701040e2a1444683190729081e104820714fa2a0c1a5812684131bec53c802714fd081e0048a88840b13dc314420385ea212414441439bea13dc0a141ff883612d20fdc6811b6e13c202ec64700b901362e382a5086e013206fca890c0e037a0fac2a3081504a60488408821f29ec087810913ba199409441f184fe29fa0b4cdb708f61492095c16f02d1034e09581f080ab01541a2845d00b2034c1c841f38bde157a06eca8901de2bec06e406d80320084036411d89ce04742c38a1a83cb19445444095812a01aa0e9ca7b0cc210720e8ca83078614420e7c5211b6e370a0e0c24d08bd06f664f869e8377024412a85090c9104c64ad81308363024c1e941af94ee105c18e41ad8c6e2a120cdccf31a11025e04b8a848333112c54184fd1126245a077c0ef15110646210867307d903be19a80ee812f041404b8b33096106362068559007e1a740ce417582ea29ea0c5c2e5067905860ca838b02c106064a5810c82db0e6c0b6417f950602442de805c82fb1f1c098417b8aa6134a0bcc39b074201b20bbc215152905d633584a682e70cd453e80ed051a29ea0b8c0a70b3a0cda06cc0d9150105b6176837c82d7139c2a04169844e0f120b2ca7b036a078a0b0c413002d056e2ac804108dd0556050826e80cf019c0cf414f84da09aa0a6c6050287145471440c18c0e0d1406041358f0a159a094ca7b0ad2129a093ca8901de001c53d40c1877a0302090c2a709b901260248192823b293c543411b950a2a1c08e811b150104761a2811d10d604845428a27150e048c5404121868a21b408ec499092e15f42cb8009087a2a04217811d0df6117453c411d85ba1b2c217409b847232a40a081d71906320456c8caa80ff01fc540408d87c2023200ac0150135046e449847e819702ac065411988622a0207ec02103f503d60d68a7c802f257400b401380262a2202fc33500bd02f605e8a7c81e70cfc54040ef847e2a22076c3350239037e1568a88804f0f0c01340dd835e2a2206ac22507d100d61a4803480d701ac70e40bb821e046452483668167007400c81328163008c00f813280530e5c014838c815f1a8409a40a795120cdc56b84b281470a4c7138e2908f237d427a405d80ba2a0a04fc95b0c4102560d4848e810f021c541408f9492238a046c2f507be0bcc1e8408994f61564020844b07ae0cd425c80e705ce06ea043c5bd044e0216541809107da0fc42ff80db00c901fe53d81650da21994183407b85ea0fb203cc279040a06c2035ce1f080e05da033c76f0bc1018e0da8a7a80bb0b9c1f64055868a18b2029ca7908ba0164033404d8c021332025c55903c100ee54185bd077a0fb2019c07300ba0fd2016c4d914fd009e0438230804b023c3494017908212aa004c00914f9004623c8df4801f29fc1e6819d078a023407f400983ca29ec540800902362a0a004c009150a256c5434009801e041444d81e514f616442bb85830b262a0430385fd15f62a143b980b1002229e400b86ef00122a0400b8335002229e40f28a7b113617f43018afb010a00b40498091011e022417b8027006629fc13b827d066a0ec422c84fd082210ec29b84b705ce0092019c23314f900b630181e514f6003c2bb8105150a1dcc2fe80851502005c19a801114f2164c2c88afb015e00b40268a7f0bfa15dc3018085066a004453c859102ae00cc0f28a7b001e2a1453f827b1416180c2fe8085002229e43b7889b009e01aa019c3cd01ae126a016c14301da055c53e841b01de08cc03f84b68013094c1e28257011e009c0048a7b1502282c3e4803308c6135c016856914fa05e40b085d6806700cc53e400981da0c8c53e841b0392016400485b101320abc158819b0732014c0cc403394fe0cd415d8032805b2a0437784dd0096163200bc01114f2003c08280170c3900462c9800f020a079453d8a810c0e1bec53f8afb14fa057c2bb8a850ee602c444d85910b0617f4301803b001e041453e81e514f615dc54287730b22164c540811b0022023c0aa84f9085610b405d4011801e041453e8afb03ca29ec540811b066a1f2450585930c0e1bec53f8577150a1dcc3b78769113616442fe860300f2003c0828a7d03ca29ec540811b066a29fc2bb8a850ee616442c985fd0c06015c016800f020a29f402b81e514f62a043038a7f038206841838011001a2bec08d83350f92282c502859302be15dc54287730ed2226c2c885830bfa180c0f4805514fa2a0408d83350df62c5c3b780930122018c051807b048a0bd43c880ad094a0b341ab87430e820e4423185dc80f702440498a810df61dbc27e80a307ea09143c882cd0be6252c3a18741082e05e40ba83710bba05fc26840638df6132c0318791084501560ab8253015e) (ReplayFast.packedGroup 6 0x37a022ca8115120b5453b848d077a08fc1358001092e06540b98014801b037474c8a7b19022a1c0d58a850792334453c82b119ce163c6888a7f06c20a2c5fb8199028217bc2af82110cb6086c6fa82a503e6073c6db868b043e2a24741812d051e09a429d847b14ee325c54088090bca303416a894b11360e9409e8a8115060b5453b8809074a226c53c894b151208fc53f822706762a1c542895b086a125c2c3800d0b0e29dc5408809074a226c53c894b150e06ac54283c9150633441588ce70b1e344453f836105162fdc0cc81410bde157c108865b043637d415281f3039e36dc345821f1d0604b414782690a76325c1138a490b7a0ef421a8a890ab63824708804514f2252c23d8db7035629fc1b08ce719a2084432d8a770bca30346fa8a87150a0f245fb80a10d8e1b242eb810d00de368c35580fb059e096411c40458c56237c0c1804500060b340a880930392020a022ca8111362a1c542895b150616f453b8045150616f45428a87060e28140d082df00cd01160ae80af048a01ec0cf400d896a02b406c80ab05660d3c2118015140a0744006881d079e043417a83d70292195c02289bd0af206ba09ec1731c120054708810d1b461aac16784f5027a0b5c0fd8eb30986098c0ea42df91f2182216ac6ef14ed00e654480c9007106ae5408a87150a06aa139ca8104e50a966db826484bb11ec16842398d5a08e20fdc2d503f508e616b84c305aa3acc0fdc25d049104b6345847b0d0903860708a9480e304b401e83a100e1004614384f30c3607ec09e8e1105ae004426182d51d6609741244145981a32043528239028908be16f82a4828b303453c868f028a08ba0e5cc8103ae29ec25f82871c3a387c20385ab11f203ec0e542dd8d5a14fc140824904fe0b7474184c285c704f416b42cd94ee199c3a182cc85c3183403580b304ad0b3e70480a2850f12fc147847905c1028e167828f1c22028a131c0b1050d001664b8bf7190207040028a7c849b0b4c034822b1c3a387c2038263049909be0ff826e85c337d4342421f9c12087a16fc8ef07550aae23182aa836706640d98a7c846329f4105823085bb3ae418d42d79d6e0c6a10dcdad04350a0675f828085ab3afc272428d8d4e0a3210fc21f05190b4e193828c85a31a9c29441fb83f637fa167c69b1bfd0b2e15384c685730ae453e422f845e29f2006c02100190b0650f8a411435096670481d483bf2fdc64081c119ce334416041db83be076c12c417586960cec0ba42c59142258c50d42a5875623c4243424380a2190a0fecdb704c900160fe8005048508465fb8a7714f230342f282108537325c53e8a7714f2179415c4295858a284a133cebf1d063a3414a829b054a0f241408e9b04cd01e60c48078858f29244ad8a27111a286a162cb33142d0046306801102990126024819c829b13dc0a6428f8d6a0a3a03cc16f00f10b0632d82b5000a07f215ccbf7181a08dc1174133880e04ca15bc7c91146284a15accd114fe339c1b082b483fb32045fb8a77047207f215ac2430cb50ace0e180f285632fdc0cc8c9703650abe11088d8855b0d941c842ab848e041c240423797ee08dc53b40318062095a14dc29905350a96149853f07923a6a0fec1fd0421099e75082491d72099a143c28703aa02cc03541b3854a06ca0e5c1bd0395090e3478243045d087610e84ba82ef01ac10c817684e709cc542429b85020a6a152c5bb037905de0bb800305490a467468290854b387470f806b080a0ff41c4429b84923adc133c46d04fd07561338e2903a90a1e71382868533189429e42958c4a3a9a149c4490a790a462248ea6851f385c716428d9c2a14b2144c5170a35002e00585188507145c28c42819dd2143213fcee90a1509160498494822b09145414015822a2a02006c00d0029053e0a78a7e809b155c02640478736011a139c1ab150d09c62ad84b081f703ec2da827080930d0402441f199fa07c467d41038032006c0814271878204ca093ca89066a049a0a2c0b1028901ee03d808a847329ec64080fb047109be0fd8dfc8463327c11841cd804e073201cc03907c90936673824d14fd06ae3df81aa837f06fc0ce426d9bea18ba112c69b0449014e1a2805284d710d419986c084cb1b0c12a422b9b5608aa0bbce1d1c3e025420283fd02ed0936348824c84c71004099422d99b208b2130cc0f0e5e3032115c21b0455097e23d867a84bb1a3475f850684b7098412f811e84af29fc673836105f1095623d862e84a70d840e5424d99de0d84145414382861812122c0910b71090e2b2813284830d14305423f95120d1400942139b56084a11ec6e507b50816013819283ff36b422a4143840a050a056ca89015a2bec0ff402d94fe19bc01641c3838629f2092ca7b036a1564092423b8dc6154453e42398d4a1a3a012c27b004908ae1158db71b7d05d637d85f2823329ec4ee8174822b045408b87c9023106ce0d9867d192e0702029ca7908ba29e453e80530c1508de53c8c0d0bca00c2118c69f0b76042a117c68f0b76084202dc47300b508b667786cc8217042c33e8c970d4907ce28b81f28457376c33f42259bb61aea10fcddb0a4d073e2fa81ce843717d46e24217864a073a109c3251b89026e04d8cdc8283050466e400b8282002a108c26509d506ce126846883330934287410b8216))) (q (q (ReplayFast.packedGroup 6 0x29f4008800d018a031c1f28a83012216f41de83f1068a002c53d8a87150a256c54081850012071400a8011001629ec1a2800d018a031c1f28a85001207142128273150602442de83bd07e2011406d82f5044e2a045438185039200ac01480b509fd00ae04383cd0596071c50281ac804f061c22b845b14fa009c15382a905420b2c26e83a5140a072401580e3080a04e2015c35b0056083c1c58161027e277409a807f06e21ca446f402b801a2a0c1de804505ea0d140058a7b0a6e173c2088043029210744df821c804f2a0c04885bd044e29ec2ff825100560414404811901f204a200ac27315060ef4022822703b2030c502808c802700441a28273044e002c53d8a81001a2a1454381850346042408b87c9072a048c2b98a83084219cc0e483bd00760fc406f8a7d002a00441a28227001a00240e181710026161c24b83cf01fa15f4024401585960054013803f084a00ba013ca8301220b2c00a85ff00550046540800900222a0c0938a7c802309cc668802717ee06640a0847b06c22a047198a87150a0f246888e99001229f464b81b30bde07cc2af81271bea38240088e1d006a0fdc6d18ce7042e163c034828b1d0607f429884bf0a76186c6db80fa806b004470e8e0900122a04543802714fa049c6fa8c9706c22a141e48d111d32303c1398cd117ee06640a081b30bde157c0f98ce70b1e0a2c0e7806908f638cc0778e8303be14c410d853b0c5e12fc30d82390c1a38446db812c802300245408a87004e29f40938df51a2209cc6688bf70332050464b81b30bde157c0f9836119ce163c14581cf1c1200440fe82d307ee368c01a847b1c662a141e48e991b6e16ac34282871c22186c14b853b01de03a47418c810472070417040119a2209cc668802717ee06640a08c97036617bc2af81f306c2339c2c7828b039e00d4704800915022a1c0c28a7d024e37d444d8a49066a38cc54283c91d3229e460782bb00b200dc02584831b4608ac6db82d319a22fdc0d98ce70b1e0a2c2d5847b1d0603bc0ef864d0021012e231824700ee047a01bc0590142027414e8247055d00d6704800915022a1c0c2802714fa049c6fa8d1104e633445fb81990282325c0d985ef0abe07cc44d847b14ee0d841138e33150a0f2474c80b104f20624673858f0516073c01a858701da05cc53d8c81010207046d18257045609346db826f09e607fc0e580a3029a0a5c14c8db71c6603a201ac1a9079e175c07f81c9014229e4194894b017d009e01a8c8100962a0c64b8a81150e0614013894b024211ec066804f181a08c4352803703a20bb47418a8107ee09cc5418d1106c233445438ce70b1e0a2c6d18207192e026c0cd855f042e37d47198a8507923a64704824d0a6214ec6db809b0336157c1158ce70b56072c342861b1c22004411c82570266183201bca81004e012c543818512960484066833514fa00240558065066a002401b8597066d00de540802707ee2a1c0c2894b02420cd40258a83006e05b453e805700122a1401a8a7b0bee226c52480910b7a089c4ad8157022a0bd404583370b0e12d41ab822100c50196009819280c7236447180a10daa0dc2027ca7d02b219c4102402780962a0c53e8a7902b2009c2258671025500d619a8273044e012c54185bd04122a040238035092e07341fb8a78806b09cc113804b150616f4023824f14fa06d454080090a8e07741fb8034809729f45408009066a001c53d812f0096046c053404b84e62a040038a7b0546018c5438185066a089c00481e30ab203b40b7857b00ca03ac0ad824b01a2048201aca7b14f200d413982a3044e2a045438185001216f403685090412103401381cd057e02241f2834303160d442d4804b0592013c12d40478896011a095c0cd032504a60dd812904ee14dc308803d05da0f32023c2a3008d03ee343823881d7089c1d0839b009503a6741801081bb198c0a840cd819a05fa02dc227045204c4543404d83e20752005ca81001629f2025c3cd054604ac0324047804a063201fca830872021a005ca7f150a002c113822902622a1a005ca87001600fc542400b801606ac1518a85003e002c020843d0ab20d14151804b008e2a0c06e82c6809706d428181eb02de04bc0ce403f88420364210800b0c0e16f45418203000e05941a281b5020a07940d6401f8032007c0108064801729dc5fb8a8703562a140cc833b0ab233440a0800b001a256c524889b14fa08340da8a810dde0b1c098817d00f6286c5418df514fe339c0cd82290842013421a8361004a34442af828508f636dc0b4803f0676117402a823300b20aec1d081be807f29e460685e5129604341588da3007e1a740c6858f0b2a0f340ce8503053e2b2c1458255031216ac10f8685051e325c14d820106de196c0e482bd0d56016c16784f702aa0a5c07485cf0096099c0ed80ea801b181c00640eb99060962070c3350bd1037e31980db0321036644d809e815f069c0fb814a80570fc401585cd0bd902b623d86848107090c0ce407b91521f24509406794fe0d846738cd1041605040cd806680df368c23d82070a49019e085822c808b2a0c21c8114807303ac07880e0801b29f4540812715122a0c00685bd077a10d419d8a81150a29dc53f82bb007229ec404845d047e0164135804504660b9c3c281d300e602f414e40398072) (ReplayFast.packedGroup 6 0x2a144ad8a4914ee02dc04687c703d1004e0d58cd1004e0a0c0cd808714fe0d84366828517ee325c0d98049039e3a0c5428a870162026c6fa8db704ca018c0098015004a14c400b4025802636dc53e8a8908f60cd40d58bf7192e06cc0128049150a2a1c058809b1bea2a0c53f8a770d0a04b42d580d11b46303411e81590192016422e842707760b0c05582ad0979005e0588013002a06ac013819b010e29fc1b086cd17ee325c0d98049150a2a1c04d8df51b6e0994147861b007d00562148e3280272a14543809b0356334401382830336021c53f83610d9a0a145fb8c97036601240e78df51b6e0994031847b14ee004c719823d1b4616ac342828f00ed004e5428a87013606ac66880270506066c0438a7f06c21b341428bf7192e06cc0128049039e37d46db826500c611ec7418a83086a2a0400a8013150e29245428a89002a02fc210800101362a0c21a8a7d066a29fc0ac82bb0192016422e8233019602ac1b7809906b200ca009cc0d01a204b41478013150e292454280bf10aa22840128a7b12b629dc00b866b13ba210443a88790116121418184170126079c47a8632802709a45428a87013637d40d58bf7192e06cc01280491b6e368c2d586851a22034435584f71c12004a00aca85150e026c0d58cd1004e0a0c0cd808714fe0d84366828517ee325c0d980251902070402481cf1bea36dc13280631d0611ec544802b051e09a45408a7b14ee256c52480b70ad203cc40e86e3091a344419a8a7d007e226c4a580c7018204345118da30b560b3c355803704ae30341178443011d004e0d58bf7192e06cc0128c81009236dc068868b004e066c0438a7f06c21b345428a87013637d41328e8319ce29dc2f28cd1002a368c35580a309ea0a4c00982d70522098c026402b804a29ec53b8a81150e2a144ad8a49016e15a4079802b060e1b8c68881ab17ee325c0d98049013637d453e8a7f06c21a1409685ab006e368c60682610ada1c8c43c848480572a1c542895b14922a0405b8a770dc6009453d802b02b900965438a49150a0094114889b017500965428a87004a1084066402581b2372c5428a8701362a0c53f81ab004a334401382830336021c1b086cd050a344414581cf151201947418df5192e29f46738a770bca36dc097826500c614c406d8055150a2a1c04d81ab19a2009c141819b010e29fc1b086cd050a344414581cf1bea36dc132806314fa2a240da8065192e2fdc0118079014a303411b8035025a0a3c03b405580d6067402a8e09057212fc32d861b025a384430680c281b72a14543809b0356334401382830336021c53f83610d9a0a14688828b039e37d46db826500c62a2453b8065047a368c2d58685051e01da06cca85150e026c5418a7f0356009466880270506066c04383610d9a0a14688828b039e2a2453e81b500ca37d464b8bf71b6e0e6c14e826501ea018c15d8c0d046e00d4096828f00ed02c65408a770dc629f40778a7b091a2a14543895b149202dc05880db1b4502c67418a771512036411d822914fa34440778a7b14fe070c2118a85150e026c0d58cd1004e0a0c0cd808706c21b341428bf7192e06cc64081c10092073c6fa8db704ca018c23d85ab0d0a0a3c1348077007e38cc16784f3006e095c6068ca9016602c402a81ed0059036e44d818081b329f47418a85150e026c0d58cd1004e0a0c0cd808714fe0d84366828517ee325c0d980ef0092073c6fa8db704ca018c4ad8a49016e29dc23d889b129600bc0868da30b561a14147826901b22a14543809b0356334401382830336021c53f83610d9a0a145fb8c97036629f402481cf1bea36dc13280631d060a3c1348a89057601dc01f8e091c66384422e865f080e090206ccc0d01a213cc167803e81a3325c53e8a7f06c2344401b40118012004203dc00900f5033600480d8818f002406c40c580120b72061c00904cd030600482c0817f002416240bb80120a5205bc009056d027e004809e816b0024098402f801200ba015c0090055029e00480b6813700241b5408d80121912044c11102260e32043c1ab19a22fdc64b81b319ce163a041ca89066a002c2ac813b0aca308c44d8a77057601640df80230d3a0aac27e830d1501020670480808093334453f8ce706c2012203fcdb700fd020623d828680ff368c12f407d853a091a034ce0900d101de741861b04d200fe74c8a87150a3a0c1e4803e80db0894143406985a20a3423c826c80cb002c71940639bea3824169405794fe339c12940498b1e0122027c3a107b1012e2eb80a1035206240cf80ff01b90126688828a808b29ec15181670371010e13b8694807f14ec171801280770cd404140138026002414040378356077a01ac1ab056900be4b5817c805725a405d40298356058c0af859f08420472008c011150d004e0098248804f06ac6688bf70332050200aca8707922a12009c27f001100461638a8480130024544400d80fa0402004ca7f0022003421e8011001629ec5408009000e29f2004c01300220d1444d8a871492089c0058a7b15020034542895b00122a0c1de85bd0122030402283f114f20bd406d894b002a070c2b48a7d10aa17dc0b8808b0b0e018a00ac011001a2a0c0608a7912962a040058a7b150e061413980910b7a0ef41f8804500260d1444d8a49044e2a144ad8009004e)) (q (ReplayFast.packedGroup 5 0x197c0fc805d02ee02ac1b740039512007400d80190006065c543803b066a0bfc03e889b1492052c5428a8712b605ea004c001150e00445448125007a007400d8019000a29e437d800d045200ec19a800707420bfc027807d1506226c52488d90242003c050814f04ea03c413e80090bce0c5411a80b905ce0b6c1f9854b0071002600485c2802300041508215028e010a007c001089615542e382a906f206dc2414005950e00040078a8308960012007ca8701362a12006ca87016a2a12002c00500022a245408a85066a114c33882f51136026c04f80b515061084173805b002e003400082bb0032033c01683d5031e0352006c00d055200045408a8500b6226c04f86730842026c541802f1492256c19a8059035619040dd801f0bfe0f34008807d02f2000c01e80af0aa607842ad8096801b00045408a8500b6226c04f842101362a0c0178a4912b60cd402c81ab033a0a74008807d000601c401e804f043202bc2a981e108b211842268270800b2a24542802102b200045408005001a001c6db801300de37d445281ab19a22a0c19a80e71902075c0a0819b1a22157c03f806305520a8402f80e1012219c415d8059058638cc704809f00b610841f58015079a003c20384bf00ed003e0008059002a19c40d5819d001e0bc401c806100ea193a010c001000a003400980e112b62a040038a830122229402c81ab1492027c02d81bb08420f3400a83ea802f000415d827905e20dcc35c4015866a008c01080d70c85004e000895b1502001c5418335114a01640d58013054e0a8c524809f005e083c046805b08420ebc1838351021e041c027863a8027000454088a5012219c415d81ab002606940c7822307ce0b6400840138002256c19a88a503560b0c524809f005e083c02d81bb0c820ebc054827b00fa120a008c33500b20a74119822101ca0d42006c001066a2a0415d805914f60594022855900820a8c2ba816f150a0e040d8839b053a03dc164800d013a034c1a880b90112047a002c001150a06440664001950e2a040028011150a256c524807b14fe15a40008014800b2a24002800b14f500465408a7710120014544801314f229f45408011150610d419d8a87150a256c5248a7708ba016453f82bb001602340668421002a00041dd82e7060e01cc0e9804f017a04da00aca7d002629e415d8a89000a004454180c902b2122c0558052800b2a0453e80111b6e11ec0d58cd1004e0a0c00a8da30336147c2928df5010e29fc1b086cd00fe018c6738a831d3238cc0098c0f14f22fdc688828b0b561a14147861b052e03140a184f30cb6325c002820d010600c200ac89b150e) (q (ReplayFast.packedGroup 4 0x2a240148279000a29e437d894b0242000c1b4800f019a2a1a00ace3300ed003e0008a830586024453c82290842288c042805d038e0a9c0c9857d0a0202840a887eb103a206c1958152800f002c0038005181a042c0d580671c1212fc0078e09000a303408581ab19a2344402b800d0f921f1c0028a791b6e0e9c6d18c0d0356019c10985ab08f601b2007cdf50025001e00a8a890c36197c0328c97035629ec5448007001a00146068c810216334468880570f8e1f2400b838b001d005e0008005181a320453d8a89000e29e44a5889b021606ac6688d1100ae1bec6738361123a005c32d814517f224bc00740179b6e001c6fa812d1c12384200ac297007d002e00081ab000a29e40068229151232046418559001606d40038a83113605d41fb804702d610840534013835633446888057002336dc132400f9b6e37d46d185ab015a38247084009800208a40d58cd103ea32040858d1100ad000e0008a8703560d84668800d19ce0a240028c0d041605040cd8003001234442af8285057a00f408180b3003a006c00c8a790df608a4544889b1492252c0ba8a851d06026c04f8a831bea10843398db7007605a402883a11c120bfc027800f11b2325c09780a1037a320402b86a50d86095c034868b025a01b4708807704d238cc01f8425083e) (ReplayFast.packedGroup 3 0x2a0453e8a7f150a06ac6688005181a082c0a0819b06c2339c144800b00ce042c1428001000600040d5836119a200346738289000a303410581410336002c033828514f21f1c3e48e0908f20e9c6db8da3042e165412e40039bea05a400980628003001c23c80010006001c035800d045206ac541809103ea29ec0008df5001a1f243e3800514f230340058a83000e387470f840111ea13bc6db86fb000606ac048806b12960024007894b113616ac3458da3021a2fe468881ef0069003e114827911f2012c47b88f3012a019c0088081002a000454181ab001a08a404881f51136))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4080400088040000040400000000000000040500040a0000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4080400088040000040400000000000000040500040a0000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4080400088040000040400000000000000040500040a0000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 77, 79, 86, 100, 102, 110, 174, 182, 206, 215, 219, 234, 243, 250] 0x4080400088040000040400000000000000040500040a0000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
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
    exact (j11.mp hpred)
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j8.mp hpred)

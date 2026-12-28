import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1578fe)) (leaf 0x1d22c454889)) (.fork (leaf 0x1a21842884d) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d439855) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x19231c62889)) (.fork (leaf 0xd619431823) (leaf 0x12681c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1762cc5583b)) (.fork (leaf 0xbe16c2981b) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x18624c41803) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21c434865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2402803004003004)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e22c456831)) (.fork (leaf 0x1aa15422815) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3446688d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17627c4d81b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023045f8b9)) (.fork (leaf 0xc21742a81d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1b43582d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x14227c1081f)) (.fork (leaf 0x1422744c821) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15a2944682d)) (.fork (leaf 0x1a61cc2d853) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be36c6585b)) (.fork (leaf 0x108175) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b63346588b)) (.fork (leaf 0xda1a432825) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x120810))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2444688b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ae35469853)) (.fork (leaf 0xf61ac2582b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f22e45a899)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021f43a86d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1a233c4784f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12b826))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x85)) (.fork (leaf 0x13a2544681d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ca354628c3)) (.fork (leaf 0x10115f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023c4688b1)) (.fork (leaf 0x12e25449883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b235c698c7)) (.fork (leaf 0x1e61dc3a873) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2bb)) (leaf 0x15a2ac5288d)) (.fork (leaf 0xb615429843) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646b899)) (.fork (leaf 0xf21d432835) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d234464889)) (.fork (leaf 0xe619c31843) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae27c4b817) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf616c2981b) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ca38c52865)) (.fork (leaf 0x11e23445883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c234466851)) (.fork (leaf 0x104169) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12222408809)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21642a849) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ba3546685d)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219c31847) (leaf 0x12a824))) (.fork (.fork (leaf 0x102145) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ba2744d88d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2d84f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1a224447889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea3544a855)) (.fork (leaf 0x10316d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15629c51883) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1aa15429815) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1dc33837) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19a32c6284d)) (.fork (leaf 0xea1b432845) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b62744d88b) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2d45689d)) (.fork (leaf 0xba16c2a84d) (leaf 0x121892))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b435865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844f899) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2ec5989b)) (.fork (leaf 0xf61742d853) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2022043c861) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21a433849) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa212423809) (leaf 0x6604c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1021842c821) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1aa2644a893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1171a7) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2b3)) (leaf 0x1762b45588b)) (.fork (leaf 0x2a0340380600a213824010) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646b899)) (.fork (leaf 0x1ea1d439865) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac33863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e2644b893) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1da394718c5)) (.fork (leaf 0x19224444809) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e234467851)) (.fork (leaf 0x1d21a432849) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11620c05803)) (.fork (leaf 0x13e26c4781f) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1762d459833)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1c23746a89d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3344684d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x10ea1b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da3946686d)) (.fork (leaf 0x11018f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3646a855)) (.fork (leaf 0xda1942682d) (leaf 0x131832))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xea1941a825)) (.fork (leaf 0x14e29451883) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xea1642a853) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f636c6585b)) (.fork (leaf 0xfe1dc39867) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1121cb)) (.fork (leaf 0x1ca1d434865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2344580d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b635c698c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844f89d) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5989b)) (.fork (leaf 0xbe1742d853) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a433865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x101147) (leaf 0x4f01e)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842f851) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1a626c49883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e61dc39853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba15426845)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(filled h 14 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2c4568a5)) (.fork (leaf 0xe615429843) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1b23544c859)) (.fork (leaf 0xea1942a835) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ca19431845) (leaf 0x12789e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1422644a889) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b616c2581b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3b472865)) (.fork (leaf 0x15623c45883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda1ac3182b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1b21642a849) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x102a03) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1a233c6388f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x10c145) (leaf 0x2023e470881)) (.fork (leaf 0x1422744a81d) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x19a324628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023c4778e9)) (.fork (leaf 0x16228448889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c436831) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1622b41882d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822c456891)) (.fork (leaf 0x1aa1742a845) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e43b859) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca1b432825) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b627c4d893) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xba16c2681d) (leaf 0xced96242))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1aa34c62895)) (.fork (leaf 0xda1ac3284d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227c48821) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x12622c41803) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21a433829) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7506a)) (.fork (leaf 0x14227c4d88f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ae33c648c7)) (.fork (leaf 0xce19431843) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a25449815) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc214426849) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622a452889) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x18c7112ae)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x1a21c42884d) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235c6a859)) (.fork (leaf 0xea1cc32855) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b232463889)) (.fork (leaf 0xe619431843) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1b617c2d84b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13224444809) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c64851)) (.fork (leaf 0xf21a432829) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e26c4b88f) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1762d459893)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3346284d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023045f8a1)) (.fork (leaf 0xfa1742a84d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235462855)) (.fork (leaf 0x1da1b43584d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xda19416825)) (.fork (leaf 0x1822844e821) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 62 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x101153) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x102131) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21dc39837) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b633c6588b)) (.fork (leaf 0xea1a432845) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2744688b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e6354698c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4e899) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x102159) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021f43685d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x87)) (.fork (leaf 0x1ba2744681d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ca334648c5)) (.fork (leaf 0x10c15f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1a625449883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61d439833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1722d41c835)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(bitC h 40 0 0 (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2bf)) (leaf 0x1da2b45588d)) (.fork (leaf 0xb615429813) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1d432835) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe61ac31843) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422644b889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b616c2981b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15623445883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e234466851)) (.fork (leaf 0xf61b435863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x15222414809)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x16a2944a835)) (.fork (leaf 0x1b21842c855) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd219c23827) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x105145) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ba2744d81d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c632c61883)) (.fork (leaf 0xc217c2781f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1121ef)) (.fork (leaf 0x16224446889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 7 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1aa1642a845) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c23746d89d)) (.fork (leaf 0x106a0b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3346584d)) (.fork (leaf 0xda19422825) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1762744d81b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xba16c2a81d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239464869)) (.fork (leaf 0x19a2744680d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21b43582d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822844f891) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1b61742d84b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023846e8d9)) (.fork (leaf 0x20220438841) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21c434867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd212423809) (leaf 0x6b056)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19e324638c3)) (.fork (leaf 0xd619c32863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1aa2744a893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622a453889) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2b7)) (leaf 0x1622b4558a5)) (.fork (leaf 0x107151) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ea1d439835) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d232462889)) (.fork (leaf 0xd619c31823) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xb614c2581b) (leaf 0xc4581300))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19226444809) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233464851)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd613425843) (leaf 0x14620c11803)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e62d459893)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11a804))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf61cc3583b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x19631461883)) (.fork (leaf 0x1ba1742a81d) (leaf 0x123816))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14224447889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea35462855)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xee19c1b827)) (.fork (leaf 0x16629451883) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 3 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨(bitC h 39 0 3 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1aa15429845) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f636c4d85b)) (.fork (leaf 0xee1cc33837) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da334658c5)) (.fork (leaf 0x1ca1a432845) (leaf 0x128820))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762744d893) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc21742d84d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19a2744888d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b635c69893)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c4e821) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1b617c2e85b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1be35c6789f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x19e31c4784f)) (.fork (leaf 0xd219c32829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x10c147) (leaf 0x5702e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ca33462845)) (.fork (leaf 0x1021842e851) (leaf 0x12589a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x13a2644a893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee35c63897)) (.fork (leaf 0x1e61cc29833) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xea1942a845)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2b45288d)) (.fork (leaf 0xe616c29843) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1ea1d432835) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x19e3346584b)) (.fork (leaf 0xea1b434865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722844c889) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac2582b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1b21e42c855) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1181dd)) (.fork (leaf 0x1021f43d875) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be3446788f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce12423843) (leaf 0x20238460881)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1aa334628c3)) (.fork (leaf 0x1be17c2d81f) (leaf 0x124818))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023c4748d1)) (.fork (leaf 0x1a22c448889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c428831) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 86 [82, 94, 70] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e22c456891)) (.fork (leaf 0xea15422815) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e43a859) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1a23346288d)) (.fork (leaf 0x1ca1d432845) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xfa1742d81d) (leaf 0x122814))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e2444788b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba3646a895)) (.fork (leaf 0x1da1b435865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf616c1d81b)) (.fork (leaf 0x1c22844f821) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xbe16c2984b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e6394718a3)) (.fork (leaf 0x18622c41803) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21a433849) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4b81f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ae31c61847)) (.fork (leaf 0xe61ac32863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1aa2744c895) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d439855) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20238440861)) (.fork (leaf 0x1d22a452889) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x18bf102ae)) (leaf 0x1d22e454889)) (.fork (leaf 0xe214426811) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1d439835) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1a232463889)) (.fork (leaf 0x1c61ac32863) (leaf 0x12689c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e638c59873)) (.fork (leaf 0x1aa2744a815) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1b617c2d853) (leaf 0x11e88c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1181e3)) (.fork (leaf 0x18628c41803) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a233c66851)) (.fork (leaf 0xf21a432849) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2844f81f) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1762d4598a3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1a23344684d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x129822))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023045f8b1)) (.fork (leaf 0xc21742681d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19e27c4788b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235462895)) (.fork (leaf 0xda1ac2682d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7a0d416825)) (.fork (leaf 0x14227448821) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 62 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2b44682d)) (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf21dc39867) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13e2744d893) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x120890))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2744688b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1722d44c839)) (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021f43a83d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x19e32c6388f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7)) (.fork (leaf 0x17a2744a81d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1aa334648c5)) (.fork (leaf 0x10615f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16625449883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235c69897)) (.fork (leaf 0x1e61d439863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 86 [94, 70, 22] (by decide))⟩,⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2bd)) (leaf 0x15a2ac5282d)) (.fork (leaf 0xe616c2a853) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23646b859)) (.fork (leaf 0xf21d42a835) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1d236464889)) (.fork (leaf 0xe619c31823) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13225c4a889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b61ec2d853) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13623445883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e234466891)) (.fork (leaf 0x107169) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1322240c809)) (.fork (leaf 0x17e27c4781f) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1722d44a835)) (.fork (leaf 0xc21642a819) (leaf 0xb5563234))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xee1a433847) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x103145) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x13a26c4681d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c631c61883)) (.fork (leaf 0xc217c2d81f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x10d1ef)) (.fork (leaf 0x14224446889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x10616d) (leaf 0x106605262))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1c62cc51883) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822c4568a9)) (.fork (leaf 0xea1642a845) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da374668cb)) (.fork (leaf 0x1ca1d436865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfa1742d855) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23a472869)) (.fork (leaf 0x15a2744680d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e635c69853)) (.fork (leaf 0xe21b43584d) (leaf 0x130830))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c4c821) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b61742d853) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1be35c4f85f)) (.fork (leaf 0x20220438861) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21a433829) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb212423809) (leaf 0x6a054)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1111c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2744a893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf61ac2d84b)) (.fork (leaf 0x15229c52889) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2b5)) (leaf 0x1762b45582b)) (.fork (leaf 0x2a03403805109c13024010) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23646b859)) (.fork (leaf 0xea1cc2a835) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b232462889)) (.fork (leaf 0xd619c31843) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2644b893) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1b617c2d81b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1da39471865)) (.fork (leaf 0x15226444809) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c48851)) (.fork (leaf 0x1d21a432829) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12620c09803)) (.fork (leaf 0x1be27c4d81f) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1c23746689d)) (.fork (leaf 0xf61cc3585b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x110a1f)) (.fork (leaf 0x1422744d895) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x18e31461883)) (.fork (leaf 0xfa1742a81d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1da3945686d)) (.fork (leaf 0x12223c46889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1b23544a855)) (.fork (leaf 0x1da1b42682d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x7e0dc17827)) (.fork (leaf 0x15629451883) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1aa1642a853) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfe1dc39837) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba334658c5)) (.fork (leaf 0xd219422825) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e2744d81b) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x17a2ec5683d)) (.fork (leaf 0xc21742d855) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15a2744888d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xda17426845) (leaf 0xea1541a815)) (.fork (leaf 0x1c22844f89d) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xf617c2e85b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de33c6384f)) (.fork (leaf 0xd219c32849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x107147) (leaf 0x5602c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842f821) (leaf 0x12581a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61cc31853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xda19426845)) (.fork (leaf 0x1171a5) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(filled h 21 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a2c45688d)) (.fork (leaf 0xe615429813) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ea1d432855) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x19e3346588b)) (.fork (leaf 0x1ca19431825) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b22644a889) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea394628a5)) (.fork (leaf 0x1962ac45883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61b43582b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba1340e80d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1822e45a899)) (.fork (leaf 0xf21642a819) (leaf 0x11b806))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x104a07) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1a233c6384f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c470881)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ca324628c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c4778d1)) (.fork (leaf 0x1a228448889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c434851) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 86 [88, 94, 70] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822c456831)) (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e43a869) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba344668c5)) (.fork (leaf 0xea19422825) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023e4748b9)) (.fork (leaf 0x17627c4d88b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ba1742d84d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x10e1e9)) (.fork (leaf 0x10f18d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xda1ac3282d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822844f821) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1b61742d81b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e6394718c3)) (.fork (leaf 0x14622c41803) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d21e434867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd212422809) (leaf 0x79072)) (.fork (leaf 0x17e2844f897) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ae33c638c3)) (.fork (leaf 0xce19431823) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63cc718d3)) (.fork (leaf 0x16a2744c895) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722a452889) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18ff1862e)) (leaf 0x1762b4558a3)) (.fork (leaf 0x1a214426811) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23646b8c9)) (.fork (leaf 0xea1cc32835) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d232463889)) (.fork (leaf 0xe619431823) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x117195) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1762ac4d83b)) (.fork (leaf 0xf617c2d81b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1d2394718a5)) (.fork (leaf 0x15224444809) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c234467851)) (.fork (leaf 0x1d21e434865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19a3144684d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x202304588a1)) (.fork (leaf 0xba1542681d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da394668ad)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21b43284d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x15a29416825)) (.fork (leaf 0x1c22844e821) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 63 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x108153) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf21dc33837) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0xea1a432825) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17627c4e89b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2b44688b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e635469893)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xba1540e815)) (.fork (leaf 0x14227c4e891) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x104159) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021f43683d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21a433865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x4e01c)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842f859) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x16626c49883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e61dc39863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x20230440841)) (.fork (leaf 0x1ca2b452825) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(bitC h 40 0 3 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x63e)) (leaf 0x1da2b45582d)) (.fork (leaf 0x1a616c2a853) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d42a835) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x19e334658c3)) (.fork (leaf 0xe61ac31823) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b22644b889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x19623445883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233448851)) (.fork (leaf 0xda1ac3184b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x19222424809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21642a849) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746689d)) (.fork (leaf 0x1f61ec3583b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xee19c31847) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x107145) (leaf 0x2023f470881)) (.fork (leaf 0x17a2844e895) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1181ef)) (.fork (leaf 0x1a224446889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021c436869) (leaf 0x107607262))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(finish h)⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1622b454831)) (.fork (leaf 0xea1742a845) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021e43b869) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3346584d)) (.fork (leaf 0x1ca1b432845) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x112a23)) (.fork (leaf 0x17627c4d893) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfa1742d84d) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239454869)) (.fork (leaf 0x19a2b44680d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b435865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844f891) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xf61742d81b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023846c8a1)) (.fork (leaf 0x20220430841) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21a433849) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xa212422809) (leaf 0x72064)) (.fork (leaf 0x14227c4d897) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ae324638c3)) (.fork (leaf 0xe619c32863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba16c2a853)) (.fork (leaf 0x1d22a453889) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b9)) (leaf 0x1da2c4568ab)) (.fork (leaf 0x10c151) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0xf21d432855) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b234464889)) (.fork (leaf 0x1c61ac33863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b616c2984b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ca38c62865)) (.fork (leaf 0x1922a444809) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c234466891)) (.fork (leaf 0x102169) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x18620c21803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xee1a433863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x17a2744d895) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a631461883)) (.fork (leaf 0xfa1742681d) (leaf 0x123896))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1da3345686d)) (.fork (leaf 0x16224447889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1aa3144a855)) (.fork (leaf 0x10216d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x620bc1682b)) (.fork (leaf 0x1c629451883) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 4 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(bitC h 39 0 5 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ca1a432825) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc21742d81d) (leaf 0x121812))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2b44888d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844f899) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2ec598ab)) (.fork (leaf 0xba16c2984b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be35c6785f)) (.fork (leaf 0x2022043e861) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a433865) (leaf 0x12c828))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x5d03a)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ca35462845)) (.fork (leaf 0x1021842c851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2644a893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc214427811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1111a7) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2b45282d)) (.fork (leaf 0xe616c29813) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1a432845) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22844c889) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1822f45d89d)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc8589310))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15a2444688b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ae35469893)) (.fork (leaf 0xf61ac3182b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xda1341680d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1722d454839)) (.fork (leaf 0x1b21642a819) (leaf 0xb8569236))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021f43d86d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3446788f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x5)) (.fork (leaf 0x17a2744a88d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ca334628c3)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x124898))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023c4748b1)) (.fork (leaf 0x340580a012223846010) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea1cc1a833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1622b448831)) (.fork (leaf 0x1aa1d42a845) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e434859) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a23346284d)) (.fork (leaf 0x1ca19422825) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x118a2f)) (.fork (leaf 0x1ba1742d81d) (leaf 0x122894))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19e2444788b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ba3646a855)) (.fork (leaf 0xfa1b43584d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1422741081d)) (.fork (leaf 0x1822844e899) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1762cc5589b)) (.fork (leaf 0xf617c2d853) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e639471863)) (.fork (leaf 0x14624c41803) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a433829) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd214424809) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2844f88f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ae33c63847)) (.fork (leaf 0xd619431843) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d439835) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd219c32863)) (.fork (leaf 0x1722c454889) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7fe0ff8b6c877726044bd825a87731abc4c08950876f14241d9c62d0bdd0e964ff83a4875712e424f83a9883a107c1284223844627641d2ca0304b50e4e1c68250870f18b41c2c09f051d0e06097813104ad0dfe5f2885686fb266c4cf825486f70a645e6829484472dcc4ea822313b10de61ba8377882a10441284375871e0bea1b9c41b083209421b8c3e107ce095a1b7d007202d0b3e1678e6286db0b3c730436b859e397a1b3c2cf1cb90d961678e5a850b0a146bd4357850a35e21a9c2851aed0d3e1428d74869b0a146b942b3856635b21a5c2b31ad50d1e1598d68868b0acc6b343438566359215cc2b91a9d0d0615c8d4c867f0ae46a5433d8572352219cc2b91a8d0cde0058d3e86670aec673432b85763392194c2bb19c50c9e15d8ce0864b056c66242b5856a32d2191c2b519650ade15b8ca6857f0adc65242a7992e0afc1538c8886430afc642431d96c60d9a18dcb5f06990c665af834a82ef2d7c0bb40a396c6028a02acb6300a90c5e592870110ad0c461c485ac85ff26745ba42fb8962127a17cc7b50f6e2e1a17bc12516d10b3e72b80011cb107ee0fd8b6c858732f465f80978e06025c5b942bd8e222dd215ccd4304ca3512159cd611ac606460c88b6c856335445e38d52855b35f46bf8287837e2db2142cd6f04d235c206dc73501b62dba139cd2f1a5a34045df40ff9a2e03fc68c400b801634a468b8d190506002c15782bb1a5209cc66b8ce719f2002c15d815b1a5209cc6958d0f1a22340467a8ce505863352141cceb177633b2139cd191a2e33345d78cce80170b3c14282bb19d20abc66d82b919960ad465d82b305060a1c15682b104e6002c80a90131895002e0058c5884e709cc63342b1856231c2156c2ad18fd0a1e1438c8e85070a0c64f42b3856632b2142c2bb055e056c15a82b719fa33fc6758ced19ce335c66c8ccd199e331c65a8ca7057a0a9c1428c871912320c63b815d18e90af664b8c911926044415e42cf85760abc0ad8d131a2a34041608cf919ce3364161ccc5197a2ea465f42c19a0233ac5db8cec857f0afc639825d18e90afe1428c76857b1e145b442bb99ba099c66f42af82b60ae4664415b85760af415782a7050a326464d8c93190e32246418c7702b631d215ec2b719510aee15a8cb685730ae415b82b319550ae615a8cb8856f32840018ca2856b32bc12f8cb085670a0c1578c9c85070a1c1418c8c850f0ab41438c7c855b0ac41568c6e85630ac4159901320223122159c00b18ad0ac61398c64855f0a0c1538c8a85070a1c1418c7a850f0ab41438c6c855b0ab41579011201e311a157c00b18a90ab61398c62854f0a0c1428c7885070a1c1418c6a850f0a1c153900f201a3112153c00b18a50a1e1398c60850b0a0c6348285050e402c8048c40850f002c627428584e63172141c283050a40348058c42850b002c628428398be09ce5b18c5a80172d7c62640098012303400542718012302c005426f80123024005426d8012301c005426b80122ff4005400780122f9c0054005800a2e5c0034269800a2e540034267800a2e4c0034003800a2e44003400180022e3c001426580022e34001425f80022e2c001425d80022e24001425b96ca2d845c1425796c62d7c5c0425596c22d945bf425196be2d8c5be424f9676002a126cae10015092656f800a848f2b6c005424595b2002a11fc913000d08ce48880068463243c0034225921a001a111c90b000d0816484800683f3241c00341f7920a001a0fac8c5001507ce461800a83c7200c00341e19002001a0efc7ff000d07763fe800683b31fe400341d78fee001a0eac7cb0005071638f800683471c6c00341a18e32001a0cfc717000d067638a800683371c4c00341998dca000a0cbc6e10005065636e800683271b6c003417f8db2001a0bcc6d7000d05d636a800682e31b4c003416f8da2001a0b6c6cd000d05a6365800682cf1a6c00141638d2e000a0aec6930005056e348800282b3001c347800482af001c346800482ab001c345800482a7001c344800482a3001c3438004829f001c34280048293000c34180008277000c3408000826f000c33f8000825b000c33e80008237000c33c800082270024339800a821f19ac004410d8cce0022084c6650011041e3308008820b197c00441038c760022080c639001103e62ed800881ef176400440f58bae0022079c4e7001103c61c0800481df0dfc00240eb86f60012072c3790009034e1bb8004817f0dd400240bd86e6001205dc371000902e61b78004816f0cac00040b5864e0002059c325000102c61918000815f0c8400040ad83460012055c1a10009029e0cf8004814b066c002409983320012042c197000901fe0ca800480fb064c002407b817e001203cc0bb000901de05c800480eb02d4002407381660012037c0b1000901b6057800480d702b4002406980fe0002033c07d0001019603d800080c701e4000406180de001202fc06d00090176035800480b7019c002403f80c6001201ec061000900ee02e8004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2a9c5bb45df84e22d322eec9f516e9176e4f78b748bb32c245bd45d7961a2dea2e5cb0516f5172644a8b6e8b8f2a745bb45c5961e2dea2decb0b16f516ee5838b7a8247048c5b4412182422da22dcc2d916dd0b6e16d8b6e8b6f1e745b445b184be1baa2d2c7a116d1168e3cb8b688b431e7c5b445778f322da22b8c89716dd15be3cd8b68867f22445b74329911a2dba15bc0090cd90a0e2b885771709032e19f80cb1a6e09cc6968d2f1a721eb45b48d191a3a341c15b8ceb01b633b2065c56f0652346468b82830652345c2b780cb056e342467783270a720b0c19182bf0a920c846408b9d19050a0e6808d0705060ada065cceb019633b22cec2270b370c1416f45939e3a132c78f458f96de229c26f41e583ca2daa1cfc399073e09422c5c0d701aa09422c4c4bf146e12822c3c83f074916165b681b9031207ea221c6b108850fbe5a38b4509390f4e1e98b7680c3018401f83ee824f049c5b4458396f216ac5f985a88a93152464a4329865234822a0c5411fb516062a08fd88adf0ca469142c38586330229cc53919a115b65b988e914a227522b5cb73097e15a647489dc87d33b241f48eca8a67097c20a85328acf3c745028f1e8acb254c35a455d86ee12d42524555800a095a2a8ce3d056238ea2a6ce0f1bda37d22a5cec913063b2a298c49d176a129a227c8a1111d0fde0c7856087970ea42fd405380a61b145b443b396f214341924337877614c412d420384062db2192c5ab17de168a189ca0113fa2e1a183c99d13420b061d98b7a85770a6c14b42b98956134425342b3835a16ba158c2b105660c4c5b642b3917a2da2158c30716dd0abe2278b7a855b06c416a428581fe13920b8c1710326252a0b9c459140a2dca0adc25d0d3903fe0b983cb16d503f676483f71d95002e158854b050a0acc15a8d5f05720c94156800b02b60abc15d8d3f1a5a350467582c101fa33b46978cbf0e9503f66628cd901fe33b46758d2f1a5a333466780fd0eee2da207fcce719aa339467d8d0f01fe3492156c2ad19ea0cdc1398d0a864b0cdc13983251a1e349c0058d408a9706d46c442b19b3a366c2a58d8b056236322a5c2b51ab60d2c1ab8341836a361a15ac3410a960ca469382b5064a34422a5cd3d0652348468b8d191a7634bc5e08d2c86530ad46868d0b05820ade1538cf0856b0a9c1568cf6854f0ca42a5854d056a0adc2a482a68a9b0b0c661454b8a72334a2a4c54916d232443628c928a9332440298c928a8f39240038e4a8a8b3a0c0028e8489bb3a4448e8e9288c311845b48f4d09ba3d3a230cf4d08c23d3a2a1cb771f5e2b247d6454196ee3f5c28f8fd486673fdc1388ff886573ffc0049000864b0ab467d83330a720abc66b42ad86560ab41618324855b14e466a41b59afa06d46be82ad16de202c6bf41b596d635fc0da8b788a7f2dd473a88ff1ced14f60c28209040514ee5b6820d008e07fa29ccccd0142333a29bcd2d1a5e1f0c3e0825a8a6b3b0c76b8ed91d923b2c75e8bf51d6914ce04580808a63238c4aa44c3949a291c5c344bb897612c4261876e8a5f269c37a86ea8a5b3e442ba8f928a572ddc5518c33154914a64e98b728a4f061c275431186222de2292c51f16ed148e2fa8b7a8a4320a45b54287850e202c5b7451f964618345bd451d96d21e6c278851b8f4e096a28cc22904560942283c5b30b7e2e1213ecbab04f907ae5b581ad16d605ac10481ea8a0b0a740b5827e8a07184c150827a8a03063414744ff8456020227ec29d0452058413f44fb81922da2029c05316d913e628b851504a113de2da85c1170913d64c6899704b513c65b4879b033a1e5a277c9d516e513b654f8b7689d70a7414b407f851e0a5403f84e9853e095a273ca171432096a272c279174a09f2271c6f50ed5138641e8839170d137e5b78807109e223a26ac91f04a91336453888e89972854507825a89932f2c10042c78e4e2d1c1638892898b27cc5ba44c38dfa2dca24bc3bb129d12566dc8dce891738041518e0288e329b45ba4027804a016c0138470833327e460e89f2825304a45b44197832e0662241cb790a1211d2240c9dd16e511ee5bc850908e90b5616a8b6e88f3201c3ed87d488ef28345c344758b462de2239c19b03421e72136cfbf04da3f02238cb6d031e0802095c12b16d104965b48bad024911be5848c2d161d0af62508bf70939028605082bd16d111b67768f0288d73d641358f5a88c73f84231446991d22dda233c5090bdd11965fc85f684df09bc7f5446384de3fa2230ca7316e9113e2fc8bdf0bdd0b5e5b782d717ba0b4a221c8a70e4e1db221ec8ed16ed10e65b5882903b2209a21bc7230dd506665ba86ed0332096c213c8f913ed10664a68c371295103e5088b8684df3f941378fe6881310245b4440d90a2213c12a440593621012205c891185a225a204c797183e1e62203cb7514ca27da202c9af04a910064be897f170d0ff65988b33170d0fce5ba89f7187a27c21f7c18f040d0f9e4b88c3712dd0f565638b7687a723a458f8a9e87a30b5c5b743cf984e0f3a111c22316e50f3e3ed8255122e237c4a642d385a62dba1e6cb8504de19021e5c7e716ed0b7616e8b6e8793245c46e894c878b096c1dd88f912ed0f0e5b6818f03f50e4e1ca839283ef27bc0fb89f48783063c2ac43bf83060a621dec22705b9) (ReplayFast.packedGroup 6 0x1c16353815a8e07094428c86e68df30ac4378c0a10b451bae0b286e983161822373c165034e1822112c5f9044a13b2372c1bd035a2dac45082870ae11b2606886c88dc7094428c815e8c8f1c2432346e1837a06b45b5828709991b7e287850916ee2c842dd45e396da1b5c1e1451f8bc6147a36ec2b1060618a201bcb6b041a00dc0f344c996da13240ff46db8c16147e28f85ba8db30e3c067802e8daf0bf41868b848dab22e444e840a8da70cd419646d1805a033c0d5802a8d9f090c12082508d9b22e444d86288a23144c28882508d97082410682568d930c0c17481a905bd1b1e04386428a3f147c5bb402f805e070401546c58e6e16c235fc3a10746094235dca7b14fa095235cca7b0cef23ec31c466d9eea3e121b3cf691e8a0d9a335cf211e65137626e8f128cd33bdc78946679dee3c32332cecf1dc9198e1918eb88cc33a9475c45479d4a3afa29fc5470a7d197e7038e1a8cb7381c71045438a8637c232ccddd1be118d66ee8df6869b0d346e745519b2236aa0dac1b51b4915166c88da489bb13743368ef889bb0d943358ee686cb0d142a88ed0868b0c8c2a28eba86471374191834506ca39b226ec4dd1d4d0c8e2ea83230cd238ca2eac5cf0cce38722e7c5910cca38222c8c5430cc637ca2a1c5430cc2377a2a1c34d0cbe37421a6c343069a36ea1a1c1b50686369a0dac339036a364a227c1bd16de06b40e1844f16d510de4d886f304be2134387843688f3099453e884f08f10c5659b87ee82f70c540bd40598baa01621aac63506a9150632d859086df19642e743518cb20d42153c2a70ced0b0e1538d1d0586150c69a4339854e0ce41b78d1e84db09b42a0467384da19ca337c66f0ce51ade7c78f9e8d533e347cf469f9f1e3e7234ecf8d1f391a6e7b78f808d333dbc7bf46979e7a0db234acf1b1e5d1a4e78c8f2e8d233c6c796468f9e323cb2346ceed1e091a2e7778f028d133b1476d46879d8e3b6a342cec71db91a0e1a98eb0859f389c16746819c520b3a33fcdfd1c2119f66ff8e128cf7375c6f4400b8016371a33cc00b1b8919de68e8338854f19dc1538cf28cef33bc684432b9fde0caa1abcfed06550d2e7f78ff286833fb47f940cb819636ba190c0cb1b59002e065800b1b610ad61908d94819719dc1a083570696032c15a8d5c8cef0c846cc46758642365a195cff1065509be7f1826e8a833f4c2a046739fa215022c0cfcf0b0119c67e6858084db3eac136466f9f5209b22a4cfa70a9114e67d2854888d73e8c29c436d9e960db21b5cf4906d511867a3846b08c23d4a235c46b1ebd19b6771866b9d9a154675b854589ba3a8a1a9ce7306a50d3e738834e868f39bc1a3453f9cd60d1226ec36509ba1514734853f1cf115162a28e8689bb137474a42cf9c720b3a19ece3706790c9e71a83268a8f38c419143658cd20d942a38e2f0aa238fa2a3c5471c9919a670c86679c0a19966f786639bb619866e6865f9b6e0d366d18343836a363a19ccd33058506d62a181b5069a0d0c6aa8d31067106d60da8d808a87346c1b7ccef1a090afe64182be8667320415f432b86de0cac1998ffc86570cac802436f86de150c1998ffa8a870cac801426d84da3ef42a18fb484db09b47e345498a923eec2a18fb28a9309b47e245398a723ee42a18fb08a7309b47e1436d86da11847ab436d88d63d8a1b5c36b08c23d521b5c46b1ec10d9e1b384611ea10d9e2358f5c86a70d4c1b3853f1d010d9e2a28e8e86a7137474e434f869e0d4c29f8e7e86a71514746434f89ba3a6a1a3c347069e14fc73e434f8a8a3a2a1a3c4dd1d310d161a283470a7e39ea1a3c5451d110d1626e8e96859f0b3c1a285511c8d0d162a38e54867b0db419e85511c890cf62a38e52864f0dac19385511c850c9e2a38e5086470d9c19185511c810c8e2a38e4e86430c841a980cb1ab20d1a190c1b51b090b0e161834f068a0cf46ab42c3836a360a15fc3270a720b0c19182bf0642152232eca7d0fba212c300465194de2dd2163c2b1058d13fe12f809f09fd057e13281b90312057a2b5c4b50ad5193625a8b73163e15aa323c25f0de21baa040c25f010e0202061c25f0186027c040452f84be14ba13ec29d02d609f4282464384be13fa275c18309d506de13281b70316057a271c72d09c5190612f84368c7f2cd41e043bd96de0b941de45f796f62c8453d8b06876f0edc5bd42d9864a2de2004c00909ae192433642d58eda30643b941e996de0b545ea82d883cf2dac0f38bc303d117ce5bd85f717f617ca092c125025111ce2398b6883ef07dc5ba440b88162dba060c267018118f62fb8b7a8bdf17bc5bd463b905e2daa222c44516e518e600088d68c6f2a845bb427184e219a2314c89316dd18864478b6e8c3f099c390461d93ee2dd230dc9f116e918664fc8b748c2b275c5b940a38142028a196c001065918464ec8b728c1f000c36f460d84d629e2304c26502bd111e2238b72889311245b9444d889a2dca279c26b09e5112e2258b728c0f097c040402b84ba00aa100c20116d90e0e0028382834b09a40d241fd83fa2db20f6c1ed16d501c600180708b5716ac5bc46058b522de22d3c5a716f106460c88b650fd9180613287d4863f001c18f45ad8b5a2de22fecaa316ed17e65528b768beb20ac5b545f1904a2daa2f6c82d16d517964138b6a8bc3))) (q (ReplayFast.packedGroup 6 0x7c00c84e90f69117e78e845f1e3d207e6978d2d027220a45b447f79ee23ddc7c586b70cde09bc3fb84630ce2207c29c466b9656177a1facec917ea3b2a1f8c3f107ea2e121b3c66b06cd135649084d4918b29ac51d8a2e918737d4705481b96d61ac440d48c181ba1afa3c2c85b0f0914f629e8b6c83df00cc10681ee8f6b0e043da44e9853a13a245fc4130c1617ea05fc559017e158245ecb770fc213b22f9cb7b0c5a08b42f94133826604d41418380916b1a8c0ad48b38af62e12419ce011066380a457cf291f323ce47c4836b1157216c7bd48a597d211223a3c6fd04b51d163a3874504a922660908bb102451ba60dc86e8912f03fc2e34895814216c2449c05105ed13365b787070999222e096811b11162dba443c88716ed012602481249123229c0b28b6a911f228c380876a83cb2dac2e181e4911b1fcc001825691172284383862090e721cc5b648878c6e309c2f041e580720792441c04703f9220614b8bad052521ee5b682011742080a43ac2870c091d7e5bb82550d761d7a439c04710e30c2c0fd486b81221122434c2f700da0482118ced30a9505e64aa81790462096a432cb7b0c662dd44d585bc85d32dbc32980d105d1218e3f485a68a371e9428d40a584ee029413d4861826604d45c2418182c2060430447fb86ee1e22382c73b10121b0c38247f98ca62de23f7cb6d030a082410047779496295c5c34639887a193c31c461596e61fbc30a43339f6e3e2c35b881f0eed0ad61998da116da2dac6c687c7056a36a46de46979f6e1dda33ac7f90d2d0d9e3fd87f906cd11ae7db846a88c31fe4230453f866619d2191c79d0a7d0afe199879d057e0c8c75f43478f3a0d1a2e7c333057e173c710434f8f3a0d3a341c79d0d050c86199832090bf0ccc15a40cb8666032a1a2c3330f3a0afc1a24663857e0ccc3ce86628a870ccc15f85428b230ccc15f859086cb0afc199879d06ca3b920dac2bf066606d22eac333057e17521a6c333057e0d321a1c333057e0d0a19cc333057e0ce2139c333057e09ca33dc00b0cf51376199879d057e1372337cfb70cdd09b67db826c8ce73edc33945499f6e152229ccfb70a711a6e3fd869a8d331fec34c436b8ff20daa1b6c7f91e7e0db242ec7fb1ed5216e3fd8f6c90b31cb4397825490ab295c2ef48538c62136c1878649056d06360c68608877b2dbc18283bc85bb063c14b42db96de0b6c5de82dc9087122c706483390c6217c12d46118c2a30bc308482f934a269c12a418b831607ea416cb6b0c76309c290482b96f2070423a48299a5e1eb4696472b99d633b439548278ca60dd2412c147028a141a411c6bb0cf20952410cb6f037a0c0c16d481f9f363e0c7c3481d96d61a8c40dc8b10bc920667c887f31f2516e65b78305018e16e240bc2bf066636841a643e58b8606c42d343e387c60f945c2481594ca28ba04ac093012a13ba3e0c7c116e9203e5bc85c3035a1812405c08d053e09fa402cb6d0606200e0c78202867f2dbc19f85c90e761032400c3e91d7a3a7c75447ff9b661f1c41d8b6a8feb09bc33884630fed193e48b891b04a907a606882e50c9e07a233ccb77163e2384276400b866619e43ff8d9f0ffa1fd400547ff8642002a3fec7c71b151fee5bc8f650a1e3d9a199cd5101fe354a15fc2bf0d6a0cca3fccf431e8229623fbcff506551fd615a80ca808b0114013802a8fe72adc55a825a8e3b1c745bb475f91be13b2016c02d005505b62db816d0b4507e60fc875e8e9f1e9c356874f182e1db23f8c7a90f562e1a3f7cc1909011fb65b4825b0d821472021c027008600aa3f5cb6f037a0c2416b47e995922dda102c94f040a25320ddcb6d009e2db40c781bb03f51f9e1b0832c8fbf00c401547d581e2117c12b43d189c2183a174cb6f05d206c41e847d38776096c472895487db0fb412b47d18c4e2e123e7c62d0bf5020e04d80828f272dbc1818792858736cc10f8db4854f36842a24273854e09cc16147cd9d523af23e5cdb3106e36d23e4cf91156e3e4a3e3cdb3042236d20ccc19916e91f1641b85ec8f83280c38685dc8f7f3ddc7c344e79e3a139c78f47bd8296095a0d1c481034613ba3ddc8dd0c711ee61ce839704a11ede11d823d04a11ed604e80c08f6725cc61a89748f5f1b044b947a19de63bea3cfc04703f91e76732843d1ccd180630082548f370a1c5b546079e2a3ca2041c0830c0d1e665bc839b0e691e5e26c8b688f2706f4169478b809e1b421b1c36306591e2625a849e82eb17940ba85ec8f0f2b1c1dc47859ef61dfe7c48f988efb1364298477982e6095a3bbc66f0a7209bc338834108c60d5a3b8c16f032615da3b3c4a317e2127a3b2c83f0be11d8e4a78c2f12a11d7e11f861c8ebb000412a475b96ea0e9412d88f90c311d5e37985b08eab13b40ee85e08ea72dbc1698bd10b711d464748179929a05e44aa474f8d5a1e9c3b8474b96d21e9438685b68e932dcc4748b2f09dd1cd639a8b788e871c3c2d8473d949e1ac438088b10ed51ce65bc81bd08e91cd60de84748e63064c0bc876c897712e43d284ba8e4703340678250852b0a4c5e582948e43090c12086be8e3f1b5c101471d8fc62adc2e3471b835a11d2291cb1f16f6149411685228e330ca461586288e2f08e411b86be8e2b1a940ad4713835e0942388c30305bd1c1e404880704a9) (q (ReplayFast.packedGroup 6 0x1a5e4e180db102d19964d086968c031dcc33242bf9386036c30082be8b9f036c4e185ce8d1b1dcc346446d8ee611b2331c0db1386198a2a1c0db1386150a2c8c0db138616420dac0db0369175606d89c30ba90d3606d89c3069909ce06d8272892b270c24a467b938619ea005c9c30016375c6f544dd8ee6270c06d860109b909be4d0826e88c7268423149dd8ee63ba24edc9c31ba927664e18dd293af1dcc7754749949e1d22020c04100551dd6393851b0ee927565b484d90939274e24f8bb9094d048e04e812293a300c44b849cf8b1612721b2cb690e4e29b43a587ec868b270c3b980db068a19941fa83648feb268433987f48d931edc36446f992ce099c3f94187830e0a7429386f90525273658f809316e527264b3855a938f1f7442d465b8cb60c9a478cb7b164223c24a1c5bd187e250a056c0ad04ad27165bd89a311ed0fd61fa8eb493433f743198fde8ee73b7c3b98edf16ea2684770477396e6105c77046e59bf615320f9c1f30dca2db23b7c76f18221dca3cbc7410e4e1e5c15e49c39b9208bc6e548439bda37e4421405d80ba095a492c8ab1f11248e491892504a91c4e0d98712938309f44de49bf8cbe0c8a4dec4e904ae024413f49bb9bb2122c6f088c28ea72dbc18280d90ea526e6177880a936f12945f984a2904308bc6168b6f0cae20824dac99d16e926ce5b78653104126b626c80c9094126a626c80c90949269e3f485a6934b290452c84a68687036c5b48d1710520d0a395c4e905310ce619c80db99d633b439580db16d125866f18df512c1265e46d8ec08a532dcc52787010a51265625a80c909450ce619c8273105234624c8cb7309421274528890d0901263e2e185a6931b06f4388498b874a27944f4816c931303fc2764987837207041d4498389a212bc25045f396f614242f9413d827a0ffc27944b7895a12da48ac3271c16387a19ec22705b50c9e3008326859f180433e8dfb059e38343418e230d120cf423688db0d1e3b0433a8ed70d3a3bac48a869686471804191497f8c020cf2340c6010d0125e630082ce868b18041a246638c02198a1b2c60106c9231639488c4898f131c5b9497596de0c0c169497181ae0134015406780c6019c147496b85c61c423b5ca4f0d621daa3c2cb7b164a26742ec468b9d523b0c29a86851dd61a2c77f868f1e2a19d4794869d11ba1e1434b49698ace3c224b3c57d0afe095a287c50f16f120865b7882117661e4a4b2cdb3107e36d24b1cec913163b2a4b0c48b1c15257e7b88f768e8f15fc3a348c782ea231c2f6495d8c0609c21f6c01700220ea207ecec91d9603f41f6495b96f224a45e984828c7718ec60985ec92b31f043ad4953913a22a45c3422384462dca446c00504b51d1e2be888c84471d1c11147b5811a1ed2485cb7313fe242a4a4c18f0ab12516150829b170904ae04e812a909b0a740c388809097212c426825489eb3b2427a8eca92872dec48685ca927f2db418181bd0785180671682f31c55032e0658da11b51167635d860083630b8c06c81b10b3924e62928b1f089124de3938b68926708a4286818c9263024c177892f84ee2f6c13a492d807607b205ec0b9017a112a424c0f101d6112a1aec35d0659119e423884916f618b4209864b08cd0f0631683c0925314242d6463796ee18dc61885f88c371cdc39d825480ef083c1058b8480eb2dd42ed8c390c3501ae03a807700d60302493c653037a0b7a48aceff1f32244e78a8f891e5223744554711844e1c42488cf251e4e159c7848666881f2824207490f963e2dda47fc8ff16e924364d98b749217239c30a44b7896e2e12484c50b0a1a22da483cb6f01b21faa226cb7308962eac22649058c2e09c23cccb790ca61e6233ec67d1bda37e242dcb77164213b23ceca37134628ba0d0c76d03421daa34dc525163e17ca34cc7410c410db61b6869a868f0db434c4327864e0d1a190c3211b81032e0658dc28d37216c34d435390b63df21a7c34f0f3a0d4c7594903869e3aba46dc34f1d590dae79d836a916f037446d42f385e62dac45b474181b61d045b44511802a1442411c82316ed240632982e501a206f438848eb949e23aa432c62d10c9239631982dc87cb0f945bc418b8372062a3d4c72711721ea42b748b3850e11ea38dc71b16f11b363668b6e8d7326bc35c46eb908a1bdc36241a7834e1baa36ac6d516dd00be1ca802e87ef18b41fb439987322392016c04d00591c667c88f930a5a22ca374c50d0dd118463088b7281df1c645b740bb817603bc2ad48fd908a1c2437786c4863310f418c4349887a2d7c1a447ff8ffe36d22a8c53f0aa1049e5b4809d024d23de59285bc91eb142c479c50d04a123c642385ba91d71c0447548ef8d5a254a476cb1f16f523ae4748b2f13bd239628587e691bb3ce41b542e185ce0b845c245118a221f9a46dc0df04a123664ce8b7a91af1bd432048d5860a0dea469c4d909512346110821b170904a65b48127174204a233ac6750d3100b606281ab0059233e1a1834d092a1f1c6cf445f88be2dd42b38b7282572da40938ba3025501ae035806f04f50c6e21e831a90bb3c94230c85d1e6a1182466c021003213a404e829491972abc7c948c99b6608846da413982721eb45b4407780ee01ec13d407580ea01e413d45879b6636d43e58586918f078412d47b58042) (ReplayFast.packedGroup 6 0x1ae046806a82ef039427440a596ee2b1c0ed85cd05ea02940bb827683b70bbc0ed8276959f014c02885a2931f06b44c74acb846e08e41cf4ac9874a2b06357894a957718b455cc18f051d230e3f085c685bb18b416e44cf9bc2230c50642b38b860aca1c0c5bf099d0a9e2a882a713b1034e5b480d3070104be47f85da81a702e406983de82572da4097812a954f2b2c2d64aa5850e11d2551c82b0f9e11d2550c18f052e0f0c02584e887232da40e081b904a2162c1c849cf89b2273a0accb7702aa05643f088c70b8d299e30a88bd07491f3e0dc82508db3013c36c45eb8736192c3e785eb130e11d2480c2130432095a3e7c22d0c960e6c284862d031e1f3c45f860316ee2b1c480871b07620fdc2ac80bf01ea02bc18c883d8b9a0d542e94195907a13840bf81950626299a54fc8471142172254ec99d16e92a6e5b4812f024d17263108c230b911a6616886989533228c3998620952f382c4bf4a958caa2de253fc8db14fd223e397888e938b2dec5a289c48a5330e42944a939dae1a324a6c8e9129907965b582ef03c9180675a854b0c012a4625c89d2894712bc26984a281fb03f413384f494eb293c3528418915f22bc111471586ee29d21cbc3970e2922be471861486573bf434e88ae84df09bc1954a8f8bba30d426248af8cca3c5c4574a098d1e28220d8c22d074606c435f4a8b845a22fa522c64f0d711bfe59786fe81c7038c27949f78b8627da193cded064d27de01c8a448dff1bfc4fb41a3834605e4240433d96de0c0c19e48d38192234a543c9031d81298601981e6930b08b428b84f903630ea453040c38486030a06dc48b16d6283432d8e150cb206c406d46fd8dfa280c4ef41af835e2612542c241076d0d5e12183b686830d041ab4a83916e06aa447ca4f0d4a223a540c2730a8929fe7608a799dae276a53bcf070ccd29d625889d288c70ea4160426d9ef23e1c7cd853904da0d04231835694e726fc2a3446b9ef23e1c7cd853904da09bc195846388c611ac7cb866d9ee219b2538ce9f14c528f66ec8de10c6a28f2537cf171e51299e261860c94c7151c2a58a2c946337642c8848b137d275e12189d69457280c30e43ff928a0ffc51549d786160e1a3fbcf910e8e3e4a392c3530fed1c5620e87e68d03246c3928714869f1a041a7497992f20d3a341c6810d050d2e4bc868284df09bc1a5434184de0d02346c9d70d1927ee4eb8f0093b7275c77f43218642276a065c0cb13b525fe712897e93b336fc4ec4991857a26424eac74113a9266e1148a3089df13bc5b9494393f62dca33bc99b0ced18963128b7a8f2f1ccc3cb492992862dea480c92916f111a62e187e908d210620d8c6530361144600885108c7304ec0a486388f53089c480451f8a1e147a3a4c74916e51c1648d87048317062c5b6465f8f522da202ac05300a905de07f8176863b23fc18e43238cbe0c8a4cac41313290c065b4886106022e12024cb6902620122530c0870185297e26884a494bb3ca47838f1494b71ab40204a5386b60cb21c8c09f024104e61c8813893a3022c27f466b94a619aa0d5c1a912d504e60d589d082472da409c812280df0a3c037829694b3382c32d4a579bda258252acf07059d28ae51584e88b9f3c1c78843278b9e0c9a504cf1514110cf65b782e30679169638788d68a3b2da428d85a50a391dfe34e877e86c70d8c03a4a4b892a18d232fc5430916197a15ac2b513b1277676a89dc948b12e41e3496396da36843e38344827f34bc09f8d2c9067258c19141ed83da03fc27640db9a0236345b58b691a2e20a406d42ab86160482154ce011c0620cc15582a90aa9290e1a98f8892c7160432f47739d923b2c4b18772945336345b58b6d1b421f1c514423193ba08c251fcebd14590ca63a080d1065128f62458e0a85770bf415d4a3990ba0cca51ace2312fd21367c889671f25061e4268186946736f44ec4a3182ca0632516ced313b928ae1fc89449453151424a43bd85fa0c7a063cb6f018e0ef2513c3e107051d8e5278762944b2f6c1484a099e5219d446e8a08942f3b5c34789d70cea3bfc34e8f15142d288e13c8bc304f5288624a8de28c3f1bf430f4581892a1962231c58108c5287e7558ebc943b19644df4a1b9e22286676989dd1df513be58f84ee942f22bc3324a119e222172506ce1f064d17562ea832294131a74455877f8efe19923b1c3bb0ec5253e356894e93f723a458f81a292bb3e4437c8f92818b0134062802e82b7186c12a86c302b51ef60a287bc8c8f1cdc323430186020bda267c2f5099e25724fcc2550dd71c3c375463d87d23a7a312c6250bfe18f2300c6610c0127de5018610913322645b44381870204924fac4e1106a096a182c09d04ad0b4e18280d905a527ce35587a705a925665ba8a6d12b127c628d82d4895b134c25684a093df1cbc42c837d0ced278e52c8a3b093d2756393873313a91fb652c8a3b094119de47086768e931c043a446c58dea1c3c362415382a61fb24e1c29b053113be47484ee9343242c111498582ca24ca4afc8e10d71233e319862d0b89169660e85a48ec71d8c3568336902f099c12d4041874a277a013c0270081198e33186008e2b1b0c38a4773930a096a338c67108c51a2e3b989a10d150cce4d083530666257a06dc9c301b6233a167c77313420b3a3fbc9a10fed)))) (q (q (ReplayFast.packedGroup 6 0x9dc5ba806316ee063c5bd8b1f01a607844ce843d075a02c428785bb119e08bc4278851051e0cfc033806501d60a8a19fc0b3067e1f3c02783c2804f2da418584810a1e02cc28685c50b76233c11780eb11ca0a3c274809f067e1f3c2c58026890309dc5bb835516d20c2c028818f16f6267426c81230c7e02bc1c883c287ab2dec58f85bb0f3229f453d83af90b21882091cb6909b20c2c0288b7b163e229c2e285bd101e29f453d8859081a1a8c41682d5024607f410f83a7842e095a151c4d5031e0a5c15082bb001213a4550804b0b3e07f424f821d096d03ae075859881632dec1d68727114e27cc5ba8b77031e2c7c058822f02fe18cc57a88e50ac20a3c44382a301421fcc50187a50c3d05fe5bd8b75133a229c5bb80b110a21c9c4f98b1f0b8a203c3cc86bb15c21b5435188bb105a0b543d287ab0f021dec3c185dd03ee28041d2817f106a1df2058c7990b91018e06981e116ea09dc5bd8c2d133a2ddc58f818f00c6143c28685d90c6602c411583a7001a09dc5bd8b77163e267461685d90c66063c5a28a95114e10f439389f3075a019c1bc8a67158d0e9e1c28b68816314340598a95067e1f3c02785a7075e25c40158b69116e2b8415883c280c709dc5bd8b770012063c58f8a95131e229c4ce843d05b220ac39a85ad154e16fc2d9815900c6229c21e80b1066a275456e861480c72a8c28c83a7168a2a54453899d087a1c9c4f98ae1074a0ac430a842d05720dd44a2806305310e161858384875b0ac41818ae0874f2da4028830b09b20e4219fc0b311e50c4654a8b45135907be2ad80eb0afe15d42688ade82f70bf44e141038b7e16cc2838575128a040c14285c681a707841d380d303c20eb41d8818f04ee2dec5ba899d087a1b640bd8a950ca619143248a9f0622143c059859f0a1a14641ea8b7704a21c8c1e98b1f04be021c07f87e10fb6221c2e288cf114e13545988b33057607bc1a485df090212942e98065126a0a3c15886b9067d034e5b480c516d20c2c028818f0192136444c80d307be027c05787cf04a2081c28680ab01321584145815e89031944268847f0aea190c2ad80a111fe18721a4ca4d06910c465bb827716f62c7c5ba817b0ca62a540f086d90762267418886bd04ee2dd45bd899d03c21b640bd8a9516ee2c7c1888ac70c92191432983b1087a194426c84d108fe121c240884f10a21dc413b8b7b00021c1420647718ee2021c32188a70142202c57a8a7b0d761f040fb861b0d4e203c0bf46bd8902213c42884d50d7a03343b880010e0a103235ecb7704ee2dec58f83ad0762063c25280b10ee2019435e87050d751af6467828f05622b820bfc15904b6148435e817f0b41202e0c78887119e158415d85758af615d45c247718f9e1812240c5c9114d0c465bd822f0a3216f4057863e82f707845ba827716f61b641d6818f133a10f40bd83110a1e02cc28682510e462ddc1bc8767163e2b1c0328069117a13b445387db0f521dc45638b7b163e26744108b411686263c2ec863316620a3c2ef82b1090215c449a86b90c351dc6467828f05622b82188c1e107620c4226ac73f14d213522efc9fd074a1abc3b845d3887a15ac240842d094907be0c782ef137214140f7825712ce166605c855a83c310f413b8b7b16ea229c3588a4f133a2ddc58f8ac70dfa252c1dd81e116ed135626a879c897b2dec42388f6884b0854109c2131709108e2308a1b1e490d6639184a4863720f418d41e18fc2171c0f0883086ab03ac05c8ae286a3293c4ce8b7707a62c7c3f086fd04b508ce3588a4f16ee2c7c5638887117a252c119851a86932d0458d85de82f72dec5a28b75133a1cfc534879d1242247c206817b0a1e09fa0bdcb7508ea05ec5bb427f921e16ea0bdcb7b133a2c7c2dd85bd0d7618fc12f80af0f9d02965288b7b133a2ddc58f8ac70ad6250c1dd8ac8811b02cc2878d1704e62dec5ba899d087a2ddc58f8ac70bb222f40c7850d0c661c8c0838349014a0d44298858913221094211806513d227941d28069051e1abc158808c820f10b43c440a589ae3a7c5bb850f087a2b1c5bd8b1f09da1f943d48e15091637b429f80cb1bb237946fc8e0d146a236c005867f069602cc2868723130603fc0c788871f063dc47d08f3116ea26742b38f071f923bc41a4835906a20d540bd84250ba609fc77884d71d3e1ea470a848b1bda14fc0658dd91bca37e47068a3511b6002c33f834b0a1a1c8c4c1818f1f063dc47988f071f9216640838723031e2ddc563857b01ea02942e081d309ee1b5c1038ae5057502962e684bd0ece108c03480870149041e7c8855b0d160f5c50689bb054e362c2e082ef0b6a1b444a282510a32041a13fc5a7038206b428c8d8b05760a9c4dd8a0d0d161c6417a880b109a000c5334107810e09fa052c10701492b960278518801318c4186800895c7063c2af4ae1914e1c9c20549939326252a56fc25706e2012c1ef4add8d560e9256dc30b078527e61be89f88f9f07043e743018fd21812042c085015621ea07cc0f90af20c0256cc237034d2b5e15387fd14652b4e7d085389197061410b81fc8d571aac16a817f10591df65628b868ee3138429045eb91963e421b4c39b0ef909de13b80b1083e1424325839b15450c6618c835106d109de28485eb0c9618b415741db89ae1282046c7711295) (q (ReplayFast.packedGroup 6 0x28d41a78223009e011401586d90da21acc74f8d8b11b60a9c4dd8a0d04663bc4218842f0856058c07b84c884673a7c4748ac71f061a2c7c8895d155e0be420c86c11302291c1e84223831e094428c8065051e0eb20b8c2731a2e0144052416382c60bd44974163928a09d41758575079904263e7825f0e0a193c35c825481a70c6c5bd839b152a11d40d6806716ea0ebc552890d168a30b45a18b4102122da426c80c9135a034c57484b916ee19344748a0113fa058c44e895302e22ab4461416394022ddc474816281a70e6c5b489ad0972032426c8b75154a2dec4868b7701a60f4c58f88e9113a1f840b8416382b2177a084ca9506362dec1cd882b00ce11d40dc8b7502c62ddc1d781ad154a2d045a1879906ee042457488e9121a088c433815907021852111caa50816229a0b8c58913220c4c1d286af1325058e18d8b7b152a019c616839b10562dd45528b7b121a2ddc58f85d90c7e18cc05a8aa3031e1464032828f0759042654a831b16f60e6c03383af154a2d146168b4316821d0439b873b10da042435d8b7682130e6c5ba8b7b121a034e23a81ad16f62ddc1e98b1f11d21f842ec83810c7e0f644c8406781a6143c54a839b02c62754453831b16f630b45a18b41168a009c2868399139e2da4084898f073614340138399139e2da45bd88a713aa143c08489f316ee2c7c5ba899d0d8a1764598863300ce20244038707158e05e2033c99d073614340138399139e2da45bb8b1f0a1e275445383ad00ce05c45634179904623843f08811110e0c040f082d480cf063c286806700c505c65bb839b0ece278c1ba84bb1216088c3f088c70a5504265bb88e90465034e5bb816306362dec6168b1f0f32229c54a839b13aa2a942b882b108ea06e40d6882b075e2d1401387e71546273c12f8b690a322dd418380d3031e00241cd8a950b5a2d1431988e500ce15841f7876701ea1344084894481a7176435d86a306220b544ff80d282c72a5418d8b7b168a30b4013817102c62dda0b8c50f073614c4328836916d22dd45bd8a9d16ee2c7c2ec850d07321c8c3b384b9097e19344f48ac711d222f41d286af02e2252c0b7827682c72a5418d8b7b168a0e6c23a81ad03721e641d78aa506d22da45ba8a9d004e1f9c551872304be1e243b384bf12860cfc36a8b7b0c9a27f45008b4116862e1c5b4833f097223a425f817906c61aec0b1894b049a229c290436391d22dec3268b1f185a2d0c5a085d906c622f4433898a867f2c7c5a18b410e7621b435d836282f323a458f894d02f21a9c35d88bc8637142419f839b152a11d44c38a9508ea2d14013831a876b0c2c1c843819402177a19fc33f16d213641cd8a950702145428b8b770b16273c250898707522b1c4b886b30fda0efc1da85a6877f2ddc474841887030e6c54a8381083a107c55143af8fd216b21c0c33f16d22a541cd84d9093a0354013839715450cfe2848727114e0cfc57f8af3185a0e6c54a8027154a1e6423a8571130e0ac41c083970c5a063c3288aa300ce12721c0c39b07820e5c47f8aa30bb6090c0508aba86c715ac4748a0113fe177c3f088c715510cfe284833e86b70e6c36c83aa86231c9c4538439060107c6157862f09720e6c24f80cd0a62135c26883810db216b423a8aa30b6606e4196835b062202841168625128a141c36b8299077e0bac0f8831f0296209412b433f87362a5419f898708e90d5e0ba86f8867f2a5431682ae863714441ab87ce862314c41d5865106c61c8a180c8a713e1009e1cd802685ef194c2d3427f845e16ea119c2330d620b52035c4e900d6095a13bc5a1184615da0f7ca4f0d621062083c8a7075d041645383d4811b2ddc56387db14fa0f4a013c08d16d20144013828706160f0a052c30b07850236083850f020a009c404827716f60234206884710de214443f8c2d045e201c1438c2b16ea26745bb8b1f0b8a18cc0c782bb01d62a84185830d014a2ddc58f850f133a10f42ca87e90b7e16cc41188bd01fe262c30a843f085a110413c894502260ae2052c5a70c8a18cc0c7843d16ee2c7c443899d158e1d7c45e80ff1316185421f80a5053e07bc47f86388227248c462410784ee2dec0468027101221bc4288c2d045e201c1438b75133a10f443a87e916ee208c58f86bb0fc2171444383550c66063c550856106162ad41b2410584ee2dec046802710122144082850f16f610f45bb8b1f158e13b44088a4f079d04165ba827716f6009c404808d081a00044288c2d045e201c1438875154a0c04082864916f6267421e8b7710462c7c35d881310160d54089831a814b139413c80970ed50236013880710120a1c615827716f62dd44ce80a5011a009c1438a950b4e0ec2052c107014a2dda0f0caab0fe1023613b8b7b16ea26740468107011a2dd413b8027100e20241438c2b014a2dda083c50f04fd02e60c78560814b2dec4ce8b1f0b7a16ec31f863314f61aec05780b90c36097c36e8aa10452018a046c27716f6009c1438c2b087a2a544428aa510c6143c1e9881103c2009c54a8aa5016609dc5ba8b770a1e2dec286828710c60f4c3f08b45087a1c8c0468107014a0c420f0c23305a901765b4830b00a213642c5839105ee21a402e820681a71e043bd85dc80c71f3c128804f0785009e03180d303c209dc5bd8b75133a2ddc58f818f004e) (ReplayFast.packedGroup 6 0x26740c7830b0092143c286850b0b76233c11788cd09d601741b8835f07bd01265b4802b06161364028804901620d841c883c281632dec58f899d0056063c5b484d900a218fc12683df10120f84091406580ca2ddc0138b7b163e00ac058850f01a617145ba8b3316621c9c45382010d620b543f88abf13e62ddc58f86b111d20b5444381e106a101965bb802716f62c7c01580b10a1e034c2dd822f0b8a18cc5ba818f0a1614344288727114e08041a486d90e46094403282b106160eb438388e1110e041455b8ab506c904162ad88ff020a194453489e50aba1852082cb7516662cc458f810513d2262c09585b6820b185408283f280cb009c5bd8b77163e00ac058850f01a6142c28683490db2094439185bb045e1714319818f10a2213c147806505460d7c2ad857d110e23a2095caad0fe10416050853281a7009c5bd899d16e902c609580d30e4e00ac5bb88a70402009c5bd8b1f06922dd418d817f11fe0d7c0cc863316622ccc0588287101221d45528aa10fd20b1c4288af502e102c60138b7b16ea00ac1a480d3025605fc47f819916662cc45bb835f163e1c9c18d818f114e080408280b1075a213c42888e111ce239412a829f09d21a8c02582d50602088c3f88abf087106665bb8b7b163e2dd42e285bd0332203c53d8851081a27fc38386a306222a24058417f804e2ddc0158b750256034c4538b7b163e0d24126863f10121a8c2e2817f101e2a2454685e48257009c5bd899d16e9040e11782270999034e0958727114e2ddc0138b7b163e00ac5ba831b0f52040c0698b77004e2dec58f812b005613a41af824d10121a02081c2c1020621445ba8b7b06e9040e5ba8b77004e2dec58f812b00561ea4393831b0692229c10082c110a209fc47f810314f62bd435d880f0e0e0664351882d15c21b5450189ff140227f445d89f5170d040e0138b7b00562ddc58f812b0e4e0c6c3d482c110a2211c0698009031e0d2436c85c5119e239415d8561075a21d438387e90b7e238408184d1046509fe5bb8b7b163e2dd4393818f114e0804126863f10121a8c1d68ae10daa203c14c88bb105a02845368b750f8217740fb8a0113fa27d418940d380561c9c0138b7b16ee1ea42c7818f0096034c474827e8257009c5bd899d16e9048604f828e81f310342dd404996f62c7c4ce8b69018a0d8c185805101921364004812b0092048404f80f916d21364185805106be0d8412b8391070d03e607c86450b7e16b21c3c18104a10c6e11383630022013c18d437589be13521b4c627052d0d8e5bd822f0a3216f41b0863e86b711b434740d38dc2034a013c64b004d034e06980ee856729944918a2e84032b143354027804e2da4185822d0a12063c1e0838706c22a8a013cb770692009c5ba822d0a1222cc183862d0d362a9c15988bf12160c443584027804e2da41a4864b018a0804009801706c5080625c83a911a507c60018818804f14241a481f116ea009c325802b146e1cfc5348201124228ba013c027072e192c1ad801315450d6e325872306b507c61a486d90972192c5ba8027084226744cc849f019a13e40f843638a2e2a8a1a4cb77158e23a452786b108310cfe0c18256852b026c14a41358c4e218207ccb6900a2049409a8ae307be03e4099431b845e146407781c105620f0a13fc70504fd0b062de80ef05622392119c18f16f613b42e285bb119e08cc07f863f045e02fc257815f06c213a43918251052a0194252427f90a22914206424d96f6252431f88cf0b7a214435d423384fe202a111c1ad0d96081a100c027072e266451b802b0e7e29a451784751546247c116898704be095404682c082f322a41a441638e46127a084c8a10fca17b2069c2b103f502de185858480cf20ec43d402b80560c6c5bd8067121a30b45a18b4116ee2c7c069850f0bb22dd405b8b310212143405b850f16ee24343628ac702c60ddc20a825d02e20eb4031416396ee229c39389f30a1e2c7c5bb8ac711d2299a084cb6900a2136418583910785034e18d8b7b16ee2c7c01588a700ce2434616839b152a2a941d78799105611d438d81b906ee2dd448581090e3620ac5528b7b163e243457086c506220ac435186bb031e176431f8633016a2a8c28c80d282132da402884d90212176453e8a7b10b21aac0b186b082e31c9c5bb8b1f114e201c0bc870682c710e42f283a5151a1852084cb690c7e02d41da40d380ca0a3a015c31b16f6019c4868b4507362a54069802b16d2136406489ad057a12e425f850f16ee2c7c56388e90c9a250c44388bd047e096c1dd8ac0808b217c5198da11b5100ae18d8b7b00ce2434069850f185a2ddc58f85d9016e14345a28b4316823f2454a8b75031e00246f68b310ace3c1c319839b0e46260c5bb8b1f1ee23e847988ac7011a23a41e9888701fe1f946ec848b0f5219ec33f8e150212169c0b8853f0056032c409880d1bca36846c58db51bf215141538e0d092a26ec51a8659141a0d3c4df89031d5614d476186850d1a1a3c33a80451de20ddc218842f0856013c10080f702c501160c780091f06276c78a8f2911ba0ccc45584611f123c9435b8f110cca3bec7cc8a631f223a7c2bd86d90a0e146415d402b9e622ddc5ba8f070ace023447487a91c2a04246f68dd90cf6122c33f800907361c8c4c18f710a7e032c6f28df91c1a))) (q (q (ReplayFast.packedGroup 6 0x129a272cb690a36096c38685a089c706b45b544d5866a11120ffc04b03fd13165b587d9103512fe5b681ad04a20c6c02681d103fd09c6322827089771afc128850b093902f642480bd0abd12be3a7825a893b0cc41ae449598222542240c6cb04ae24b40ff445b96e6184c22d886a84ff083413f4469845a0aea19fc4c90406012c19f4447840600f40fd4441979e07f221dc4b5135110c65bb87e516420892216c6bb16f510ae4238b210bb110861d9831a88072de40dc851705b1030e04480c287ff3f2439240918122288a1fdcf170d2a19d434e866f04de19c429c83ef9f323e2445588dd07b3173c79543d5835a169a1e8ca0b14262e1a1e7c5671de50cbe197835c879b0b0c50643c19e4e118219bc30b11c901fe19b844501ca095c00c807300fd0efe21e84ed158e2dda1dac29d053e0ffc1fd840304ad0e9e02784c8872f298412b418596da1b2c12b818510f50e463f481d486c708241b143718712203a1b1c18304050d5e3f48604849b2db40d6824c80d70bbc274806b02d613921a4c9190f3902de5b68051016d0cde5b988a5088d0cae29f8b6d1b4236a456b4217842e2db218bc701149e277a161c3390a7e36a45198a5683cf1434285872283bb14e416140958b162742034c6b1158e20c202ec8450b6101065b68203017e1b2a014cb7711d2010448e8b79168a0e6c5ba85671e0e0e841d1838f00523dc41a48b6b16da06b47988fa1152a0c5c0348d1700ba3f245278f831d6a152c74f8d8d10be032c0058b6b16da1f1c6d08da91466379c33e82731452378c6fd854d0d061a246f686c912c238544bf8a0d11b63aa429a8ebd0d1a28b434789fb0cea3c5479488dd11563e2435b86651f3220641a8405d96ea2da45368b79133a2ddc4748afd15e614240cc87e909da17840ee83bb0eb61b0402e897680d3293c1a4802916ee2dd44ce88e9012a2dac54a8349005201045bc83a3185a2ddc18b832b01922db45ba83a1066e2db45bc899d035a079c2c1850f0a1a176435f80a50c66027c0348ba115710cde19b80c90a1a13fc35f4337831e13fc38141e796ee23a448e838f0fd211a43a883370d4a1aec12f81e686572db45bc81ad15fa0d5a18bc8e916ea26740f6423f833613120f6ca4f0df9079e0d786be83ab2dac106803303d9066e0cd819f0c2106665bc85090b0501060208b7481b72de40d685b50b4d01060148349152a2de45b58b6d035a267423a850f16ee23a42d387e90bc213b40ee8040812f193c33b4041949e11a43b08a5a80532ddc474834916d62db45bc81ad152a293c014872d0e5e1aec0208b6b00522ddc5bc834906c630b45b6891d012e1afc1d083a3035a08045b6872d0e5e1aec3938b690bb2027c31980a51742063c28c828e80830bfc5ba85a70fd211a427685e10e9a1ab40ee8040812f1cb439786bb04ca27bc5ba402986920d8c1b88b451e6230b45a18b41152a0e4406d80291d6a152c6c6885f01962dac5b687c71b4236a45198de71a020ce45148de31bf61534005867d16f20e3c74f86830d122ddc4748a4f123a0d4440c83a107463f240d68fa11f060e5c2ec8633066e1fa455e85830a1a1afc04b8e9f0a963ad45278b7711d23dc40cc825f0c661f5c5ba86b9166209540c785190d4a1db43f88b69061604820ccc63703c60c5c51e897f074e236c5ba8ea90ace14d475e868d145a2a0c4fd8e150d22066433a86010655025e1dd825b0aca00140f3820d052a1b2a014c39106c60d246168a9516da2dac1da8a95168a0d245b68b6b16f206b41b88391149e2ddc4748af10052293c5bc81ad0d5a11a42d34029931e11d42d387e909da178453a80ff03ba0dd428687d304b6245c002823f0c2a23ac4ef80970dea09540ea818f1506102c158853d0786080c10681cd09d226f413a8519085e10ec014849e876b1764287871a852b14642748294874f28345418e14866f13b42f081dd066d0e5e5bc88e9071e06b428785830fd229d435d825f13361afa06dcfc9149e2ddc4748f7116d62db45bc81ad0736263c23a85a70a1e1fa427685e103ba036c398839681b713d46c6885f01962dac5b687c71b4236a45198de71a020ce45148de31bf61534005867d16f20e6c4c78e9f0d0606b423a8f311f42206412d84e71f0608fc1ba850d11d6376451e897f11b61a1c6f68a8301b6385475481990a6a3c1c531868d13f628221cbc6ad12950e464ce8b74870f1fc43b6437596f2142c38d437196ee23a417f8a4f0dfa2dd21b1ca4f16ee23a41a48aff06c61bf45ba436395fa0d245b58b6d16f206b454a835796ee23a45bc847b0a1224741c785830fd213b42f081dd0ec50d464c088ee85572da404f82aa86932c7c5bb431b84a21afc4b84301949e138a17bc73701dd0b9674f8600858719cc3fa8671152a0d02160c70b0b610a8e2848b78853336cc6da8b6d05860e9a13fc21f0a410936106804b099108ce1cd8796840326745ba41e196de0b9411385b8833337646f6848b143905fe19c853f1b5228cc2a28495147a37642c8848b0cb505c647f8558825715243368f96804f0e6c01341238e0e2a7a082ca4f0d621da2032cb7b163e0192069c1bd05ed02c6382825480cb1aec2dd405d91fe0f02015cb7706ae14aa013cb770692009c032802a809316ec2e2822f11c900ae5ba8b6909b201445bd8b1f0056) (ReplayFast.packedGroup 6 0x5f428b860883b70e6c32481da83c33bcc33481e08f77143c16c41a18d6206823d8c2870785168e14385a6846b3e447c98ab50afa08d45b584438f8e2db20facf911f262acc2f58b6904ee168c0fa82f9170e1ec440c437d934a110a0d1c7550345017e1be81ec807f00fc02f812485f7004c006837705f5198645187010ee9182e30585fb8c9614242fd44d5945a27741fa8660898f131c26a47ab96da01443be477f96de009c5b646c5811a0952199cf831e2a1a54795867511ba0ccc45584610efe3c943e4859286a3293c1a845f58d8a17d2353c415083e23b45b9405b96f206b4326403b80b600ec0fe40958742025435f44b388ae114403b42718c2e0bc425982708cd70e3c32585ae8caf23ec5ba4185835a008c00f801b030914061778504825b024c281411b96d604b408d8ac70d4e19aa1f2c3410cae09ba093cb79071e0f9203ccb69024e027403c44bd96f6267425e432b888207ea174c62d0a010a9e1538d8d114e2dbc6c58b6d065609cc19c8d171a020c241748b7883d307a45b742a7854e09cc68b8b790f560ad23d7c50f0e351eae45387ab16d9048631981208f572dbc32989068f4b210c51a418383062db22f3c50f0c66179c20d47a1913e22b45c3479d938e2dda134c26909cd1e6e5b586a310590f461e88f1c8a27144c56c4687896a058a342c6850d0e0fd47604545867215123cbcacb12b513065b9808f08a61304225478b96f2170c30247818776253c3e9477d96da063c438477b91b61a24760846d142d14c635f85308ef336a45194771936a233a1c6c38d06591dbe59088648bd318cc48685e912510f965bc865307c91d6e6fc8e0c8e132ab45588b868df71f2435b45d59d6a152c51f456383162dd2104c20916ed08d64b2823489e3376424585d482a7053c0a942d1915a2d0442a415382a2054a0bfcda116da2dac6c6817e859b146c37d42c98a4a273422242c58ade16840508562841303fc44b8c3f0bf9060e0c18209040506360e48202831703645b4870916da1e645368b790eb60b4416682c9058a1d0439c891d118216ac0c6818b0fd203fc44885b103922dac18886b110f217c4278883f078a014c49f46fb91461bea188c31116d51db65318efa8ed31da45bc448396f20e6c2414769873611d23b3c0ff02ca17923adc70905a20b3416482c516da1ce45bc85b10e6a16ac3f480dd0d7e063407f889103921d465b586b10be11d362b387a088cb2dec316846488c7118c5bd46e783121b9a198c33114a51cd6108883716d51cc678e84551e3d1c2e6c581d31b191c264848b788cb72dec5a289ab0dbd150e2a1848b0cb50f461e88f1e82ff1f1c0bf46fb8df61dba37fc6fb04b51bf65b587070ddf2b1c3f2881a8317014c0c5457984322e12262c9b10e8501f604c807d040507fe5b6820d03fd0f265b5880709890c4635885e486032dac45386b10602293c0f783c911c61c1c1884573958e171a099c1330ae615e443041df8616063c0fe41d983b2077c42b46ed8a9a1e6c23a419389e215bc0c9825a8dd71f94335412382462dba362cc2b0be1091e4b7824712ed16a658f8ef28987143c2d4439596da070402685de836706cc1ca87de820b1cf44588701183e0412124c24909850a465bc839f08e901b6036807980f20a4211ac7cb102e0a620f4c23503d11af65478b748d6f164c00184e687ab178444387e907aa2daa359cb6b035a0792098c13116f5066635d88f080cb2dec4ce806482631aec590846e805b0e8c0164071923a11ea030c7e9033100ce1068047026200cc03080708957134c25589b68d5726043d7469b96f20e6c4ad429381420a4a34cc64f0f75199647285da87df3bec78b86950cea1a741f786648d172894147467788c2078653b8f26818f2dbc0f08bd7018d19b647189568cd72dac38385e48c9b2de428485aa8c73211c45186dc8c5f2de42e9802716d518965bc850d08e9187e4c3847a8c1f29ac1a44601871e174a295c62d0a5516c64018b6c892b12544aa41c58dde1c242d8419f838a067c13b4321864236cc065885f1b1a362c5ec8db48b9b1fa42e6448189022daa1c0c38116d5065641c81948a5714ac5bd433f867e2db214ac01505290c461888b6a8bdf2dcc52788ae80c7018c5b644eb8d562daa1a6c50909d50b0e1a682c286371f3c18d43cd869a0f32083c10716dd02960528b6c82b305645b545ed95462de214eca650539177e56d8b6c86c70d8c5b640d381a62de22eeca9f16dd17665708b6e8baf2a645b745d3931e2de22e4c38f13ed16e65428b7a8b6f1bfc5b9446596f611942f7446f96f6175c61e85ba883711bc5bd40c38836030a1b8c37116f105e6566817884ef09dc5b4439d873a1e2a2ccca950d3116462e48b6e8b13267c37544e789ce3c722bbc01d00320a622b8c023003e0a622b5cb6f108e228c2e445658a321caa151c2a307ed158e158828e8abf23f43f942c18dda0b022a6cb7908ea2f4c2d6436b86d63c9479385671de6199a2a4c5bb0a1e11d226ac4d516e514d63e7847a84d309a42c9452b8c66219461f85ca8a431bd426640f981f22dea28ac43d083114462b18bcd0abd10ee1cd843a89f7170448244f99302183a27ac83f0a4101ee03d807305210a763288a6d09f626da0d2c29d04120692275c64b0c5a2a2a273cf1f08be1de2253c64909ae)) (q (ReplayFast.packedGroup 6 0xfbe4cd809487b306b420980c316ea21142dc889e8667246c1e283bb0d41053e7798efb07b23c440a7833287b33c5434a86751de63e0c77d83ef07b23c443fb88dd08be28e24aacea90baa3bea4a8cb7b108e04c23b2cb6b0d5e1d924a7c18f13ad253603d87b4810b21cc042825692971824084494381361caa0afc24102bd1d3e40c87770e9d24d60eb8636925b1fa42d546a18d422542111c047044507763258fc91f42077245ac8091169157e57d855e92531b5c2d849218e3205143fb491f90a606b405c85830b8204ca488ce9f1d6a152c53f490f9d5217521e1c053078521865bb8ac7100e20243af43c996ee1f9459088a3158e046c1e4875e8a8f095438388b4859b1f2c4b2854682ab1c9c0aa82cc9023203443088108f8734bc3e18d2c911b3ad4543888c920f0c2c49b86388e3f01dc38f47459d563af411846638a96198a36fc14f02a21dca317cac707a518465b983a50c2117de5bc8b7b1642211c5a2844f0b7617dc53e8744890b2dec2de86df0c6602fa0cccb7916f62c844238053168a26ac32d876f0b7617dc31780b914fa121424c87450b06241c5bc8b7b108e014c2e089050d86066426286f2920f2dac07783c2920b2da409288530265240e5bd89b10261223653c854a8c5f2dec59088470a91151e446829883471aec0d1416f9d3e29c42a3881082d305bc0b4894a87132de41c4862e91fb2d142ee4207835a081a335c5090cd523de0778b6a8c231bdc4cf86108cd706b4335486596d6362c3e58864863f3af43c642a5854a0c7a3bac879035a22ba37fc8a30dfe1dd2479c4d51df523c66d4882a8b3b22142ce48ef9e3e1dea166c157059923ae39a825a91cf014c0e984c8900737b4401415f82ca057a3f3c7df102e23843e38d8b0a8620523bdc8170fce28d43bd48e3952a194c31442df8606062c16f48e194422052231cb7b0a12192c23142ab96d2162c155825091bf0b9477e47779f223e4c2f58ab30eed11de23b82b100a62de40d683c291b70e6c2a648d38d6e0d9a3c8cef314f111de5bc847716ed1e36516881088ef0ac44518053115e21e41e1440f96ea22ec45c87910f1a0fcc207847704b5227e3998b45113d11de503847687170e2c3694835906a164a400ca871001234678e845d1e3d23163e5853691873aa445848bf8d8627e22bccf1d1e3e09a422e84550af1200e5108802917b116414c4835906a0f4245bc18f065522c63fa886288732de447a880e87df3bcc1f741a188720682457c8af16d50c965bc8509064922be3f28854915b385c2b18e14915313a447248a5922e21fa297c52f0dea27a44ef489f93561e7a44ecb6d09c61eaa434c7df1b4236a201fc869007d20ce6f6848b1065204e4188f76900329e44008812899f122c26748039bea122c48a41e183c211820ccc19916f51b3e40f82988ae715cc5bb449791661762007c00f0d9e057a0d0c1a1092d1e7e52088028c473aac2a345ff95e62be42c841e18f3e07822fdc6230bfe17ea44cc50f05b121fe46f86b8860b0c14395487983862db243ac38f152121c63258844806f2dac0d685c3006d19ae2e1866a8d1b2a4c430868c90db1c9c3708b6c90d703343fd486595021602048c29f01210fee7c183fa90c729e4409886187ea3af2332c4e90e560284332403d96da06f4402803d127d21565b58ac7062121165bc86bf08f520f6143877c826f04dc09d8851020d0ce619c89d91b421512392cf711e2a1a5433a8b771f063c441ec83fb11ba3e447c987c90e4a15fc418432b86562db241dcb6d03f6132418684b30d9513d635784f487e30fc424a47678ece057a41cca4b09162452418c4610d6e3c920dacb691a2e20a40da482b94661ff413948258b021ff42a8433d83520cf2410c50b06c2156240dcb750e1a28aa174c24105d10dce1b9860a821304245b548178cb2210a305c62d045a182a03acb7514da01d240acded091637d454b442b8c6618b42154097812e09523a4c8470c962a54098427384e627646d08a808a5314a45b944438a8628842218d8a8a5323a459785290e911e9633d87a48fcf002c32c867d10861f9a409ced913b5204676c89fa8d1b3b64346480d9dae27ea342c9030d091fd64818ec28fa7236c342469991b63b0a190c3211bc91a5e1908de68197032c6f246598196379a005c0cb001518d634b86348aa31a5c32c45438d2e378a19cc3390aa114fe19c853e84e709cc2a8448189022db2161c2c30a85187e5fd861e8293052434c429580320a52193c2c3064d13ee3fa8b6e833b06745ba417d837205f20efc1df16d90b2658f82c885e30bc427d46018c022de2215c42b16f515be06a87d2823b014c158811d0add06160c28b6c8dcf08a4373480b9b6623446da4803923220523fac72f111511e623c82548dd72dac45086ea8fdb104426347a58cfa1e923f3ca3512f11e963d289788fbf09cc29f475b9bda122c3ad47d9811e03ea2fac5f516d5138e01384e28faf26745ba403f807e095a213c42716e91f4e20a89d08c7718ec5b542ab96d21364155419d9406067435e44a189720e3c25043ab871e0eaa155cb6900a20aaa2aac81f027e155429b479f8cd2244239fc86d0051183e58f8b7681df0ac418180ee8c132db410f860888832db40c787ab06160144220460996da0c2c3cf45178e7e2d14307417d82c2) (ReplayFast.packedGroup 6 0x36841068a8104d225741548a211e0e0b3a0c9cb7516e6119c007850916f60564131891d10fe142c1d186c9158e0ad455e8e150a963a7c0038b691d6a143c590846f16822d0c32d8f311f423dc47c18ef303322dd45b98467001e14245bd891d10fe143435f825f000e2da4536850f164211bc4bd8941032618dc0af8726833300cc3d980c30c36221432e8ad115aa0c540c887dd1269030e5b48a6d1f92345c3ef81991a2e1f7c4f089eb0185066620d89e713da030e78380c283272da43ee87e30c36056c43b819282bf2dd45a18b4112fa2da4536815f0e12197a0afc97b13022da453684e482b32dd40038b69001e14245bd814f96d610dc1e4412996d229b401987b311fe27b4122855b04ee017e17c86f8801f003c46d800f0e36017c5ba8129133a001c5b48a6d001e098c74f81ad125a23a42c48b2f123a0e8c1d0895f0d92053c48e81ad125a098c0ac414f82be1624361814f117d057e0af88ff0a22252431f87c10e3a10ac19986ba82bf2da45ba858911d206b44968f711f423f2470a85171e6226744238a6d0a963ad47c18567165e345c3ef809f048e1f8c3e487550e3a171c35d80b903c61c143198f07056a12f430c877b16862d041898ef11136272c42b415987ee2dd44ce88e9165e1c740f68762829f1aec3ce4129801e1c6c5bd8b750e421194294405f801e1c6c1d181ad16e6017c4cd837680bf003c38d800700be0e841d18b7516d229b45b9818f096a06b44cd8703012614643918643017a020c05086cb08120ac42d840c383ea23ba04fcb6914da00cc1dd870d033e0fca04ac9ab168a14aa02fc00f16ea017c38d83a307421b2470a88db000e2da4536854b035a16ac2e085b51ee23ad47d08fc904c63a7c5b98f831de61f1c68b87df0016014c0cc86c107863cc447384770e4e3684264830d1b1a0ad43a58a81041a15e432c881914420aa452a4067968622ec314405f96e618b4545405b94da0f9a007c00716d2016c5ba858916d622843f2811b00ce2dd45b588e90b122cbc45087e502362b1c27686bb00be261c30f8325001d017e061805f076d019e5bd86bb0545017e39086ec80b7017c5b588a1158e1f941c78aa50bca251c5b98467096a046c0038b6916ea016c5bd8b2110b6024c2d6873905b215cc53d8a7d0d760ec42ee81c10372186c202870f038a2bc41bb88c70d7a283c225405f96e6119c5b588a10fca046c0038d171b1609cc56387df16d22dd47b8805f16f63f245908fa100ce2dcc02f891d16f62dd443f8b6916d602543838436812b2dac45088ae80cf2a9439c84750c7605d470a85dd11fa07040dc8b4316823cc41bb87fb0d0e3c1c3a081f3106a3684540806706c20e64288843d077e15cc2af86ba80cf3bcc00586590cfa3a7c1a58817146a1f4c2368f831d6a24442a5814f0ef6175411a88031d51017e209860a80b7104c305403394da25da003cb75019200cc03381ad005a025402d8067006602545ba8b7b031e26740168b2f0616001c47a85e7013e1a2a003c067035a001c02985de800f2dd40338007026a00b41d0818f019219445368129013e1c0a003c05f11fe019c5ba83a1031e00b40038529082a1c0a003c39b00ce00cc04a8b7516f6211c48e89771302091c0d6892d0b06214c4ce88e9165e03241f785b7078a1c7405c86330c4e271425e831709462d0c5a080070625017e0338b75012a00cc5bd81ad04c624b448e899d11d22cbc28889490e3a10ac53e805e80b7016c31287fb0a51017e53a805f0ec5001e00384f6826b06b42c185c10b6a214c09a891e812b019c04a802d1309025604a871b00cd0256033815f0361019e0198b6b012a2dec151850f006602545bd8b6b0fca228408d8b75108e0a8c35d86f7158e2cbc0338033012a2dd45bd8b6b0fca228408d8ac711d22cbc1c782d9154a02340ac86a102ea18443af406785d20e841d18b7516f6211c0c78b6b0fca228408d8ac711d22cbc185808d0b8e1d7c12f86f70a321f3c1bf885711ca093c35884bd0be210645a1806704910ba655284750c7605d435081d90c210a8e3f2862e81872dac56388a10fca05d408d8b75045a030a007cb2f05462b1c474891d0e420e8c1d083b9060e030c20983a90b6e003c3f9889681871f9459782a3158e23a41db862f0d761c741a68610812b2dd429485090c5a2a2a02dcb7516f626744238b2f0bee2d142a4403396e6025401680330ade23d2019c09516ea016c7b88fa11f92098c74f8033005a06b45b988531e0e12d4779830b01921da438d85ab1d6a0e842a586c90186123c7988f831c2a17042d8818503a607440e684e71b1a0ad442f877b1f22213409987d881872dcc04a81ad07de1c6a02dcb730a12030c04a81ad031e0c2c02d884507b2005c00782e9132a072408b820684c70e3c2e9409596e6025420a8263072a23d2131cb6b11421f945ba85b916e6119c3508095082a046c20b841116f611d448e83a30d7e21fc132825516d62b1c3f288a1031e0c2c28c86e304c622041bd86b10bd202842f288850ead04be319812f0a2102565b984670b722dd425a89570a16143432d809502c5255e5b984b50b721a84049818f08ea02f41d083a3031e0c2c04a8519030221cc18246a1896a03240e081b906ee1a5404a849e8d2b2dec5ba89ab0bed16e65b984130c1500ce0d6830b0065))))) (q (q (q (ReplayFast.packedGroup 6 0x19ca0f1cfc90ce1075e7e5866e838b3f2c33841c384521d9a0d8c6331391067e29a8b788333004c435419390e22de20c8c8cb16d9019e0338b6e82fb236c5bc4167916e2db20afc4f516d505761698b6e826f04dc5b741498c3e2de209dc13b029105660068294829f1cbc45a414588220e2a09ac33d16dd04be11b817c813f027c31a412990f21eea071c5c104e1030e400888c813f0ce42a14089825e1582036c20b05da0bf40a282a480bf21642a34007800e2de202dc46107a23c92020c2b100dd00ce2368690801f3a7c487400796ea001c32a864b0ca62dec4238b2108de143c53e8a7b0066003c0d683710b061fa402d804113f212f4474863301721c742b58a4f0d4a059c10286608083001c3258b7b16ea211c32a8b2108de143c019800f00b606b42c183710ca619143248041090e124448380cd16e612d43f4839d035a063c5bd8b2108de29f428782030416017c31986270b7a01dc202806d16e6051c26084530ad610f4279816707e101b636580bd09660fac071405f831e20843814041800e192c5bd865516e6241c25a8b75000e192c5bd88470caa2c84237850f0066003c0d68583031e2fcc3228649040607440e680410c4e02542f48a5f00ed0106020808f00da03ea02dcb6901920c2c09a84d91125003e0038b750c962dec4238655164211bc287803314f629f43298b6b001e186c09185dd01de26c43d885bd07b618fa007c033004e2dcc0038b750c962dec4238655164211bc287864516d2003c06484d900a210ec48285e9017100ce0038b750c962dec4238655164211bc0c78a7b14fa143c3298bf3006612f44ce86330c7e121405c88ff00b6186c45f8a6d0b1227e4227858302461fa45b588e9101e1c74199864f04ce021404f405b96ea001c3258b7b108e1954590846f0a1e00cc25e86330172063c322864916d20c2c099805b035a160c29481ad019212d443d804103a207343ec405b96d20c2c5ba80070c962dec4238655164211bc2878033097a18cc05c818f133a12145b588a10fca253404281c30c7623a4563860912ce171a019c00716ea192c5bd88470caa2c842378a7b0a1e3e847e4865317e62dcc779805b0066203c74f808900be126c79884371d6a152c70a8d170fbe002c434882b0cb219f41a5868908da1f1c5ba81231b4236345408817100623844468ea90baa3bec783872480bf016c003864b16f62dd421b8ef31d6a152c0038bf316ea192c5bd88470caa2c84237850f0066203c74f86531c2a2dcc02d80891a2e1f7c00588691056196433e834b0d1211b47b88a7d14f6186c22785830b6a1f1c7d08fc90c8a19240918da11b1a2a0440b880311c2223475485d51df6017c483818f0406030c105806d028e1f4202fcb7300b600cc003864b16f6211c32a8b75164211bc53e8a7b0c36143c2278583096a063c049884700be228c16340c3888e010442680951e620fea044cb75000e192c5bd88470caa2c84237850f14fa29ec30d844f0b0612d40c78bf301920c2c09a884700be177c047811f008202542f484a48067001c5ba864b16f6211c32a8b2108de2fcc2878a7d14f6016c30d844f06ae194c019843680b7001c5ba864b16f6211c32a8b2108de143c02d8b73096a2da40648135035a160c185818f0126017e10181d1039a03ea02dcb690616001c5ba864b16f6211c32a8b2108de063c2878b6b11421f9408d89030b7a121431980b9129a02143ba403396d6211c3a486eb02ba222a007cb69061603245b980070c962dec04984b516ea211c32a8b2108de063c287849309121a543b780bd1536021405c4007800e2cbc007850f16ea00cc5bd884708de228c151802880671424007400796e6003c0038b6916ea142428681e708ce2dec32d803307361fec1ce814e8067003c2848b7b16ea143c5b98467164211bc5a08b430cb6079c286850b031e001c5b48a6d02b206b402d8159035a003c2848b7b16e6079c286850b031e12d4287800716d22dd448e83a30d7e21fc1bb825f0112064c01980530d8609543ce843d05e214642258083107500ce0c9800f0a1605641d186c91c2a14245bd8b7504c6247443f850d0d7e152c74f8eb50a1e2dcc2338b2108de2d045a1865b1e623e847b88f831de6001c5b4803300be1f943ee82b50c36030a02fcb7511f2097c5bd887f1d3e2da45368eb5164211bc5a18f711f0618dc276805f03ae04a412281d715a22b5418a8190825325cc355893d12761bfa02fce150a962dec590846f16822d0c7d08b6903320ad4061873b0b3900ce007850916f62dd448e887f000e2da45368033130225ec02f87dd0fc6186c272405f96ea2dcc233800f0a122dec48e800716d2143c0198b2108de18dc0af872680b71a1c3fd89a7082e097402186d10856106c0298b31033e04a448b81c50fba18dc02d8b2116862d045ba8b6914da014c598819f0c6e13b4122892b0e4e2dd4598805316d229b45b4865f0fe22e1c0d885a080b7016c47f89ed0ab609dc557805e838b2da412a861b098a1bca094cb3116d229b45908033025223e44f6863704ee1f8c28d41b193d218320cfc4010cbd066638284788327003c285815907461b2470a8b7316ea119c284865b04c6152c74f81ad0f8e3ad47988fa11ee23f247c18ef3000e345c3ef800b16d22b1c6c682b50cb2064c02986c10992) (q (ReplayFast.packedGroup 6 0x8845ba8b6d037a2da440281bf1f42340429f8da1062e06d468b8829088637b46fa8f0702823bcc74f8659048a1b943418eb50a961a24236803d04d21a3c0d18dd909162054276891114b2181c00788dd1df60db4788885d05523dc2110c4370a8503de5b680570ca6158c0138b7307360af426884d7114e1ac45b681bd03560c0c402818f131a0a9407b82210b4620b2152c2e705c10a8e61f85bc84db10441cc405796f2015c5b68b6f0ca61e4c2bc84990e7106fe35884f882e7122c6ec8d01067237846f68df5122a14fc0658843146a3aa43fa844f06961f4c34688c307522ddc5b4882909663bec1318f1111ba0db41748f1d1e3e117c0b98a1505321fdc0f984f5037d015e5b7805701b22de43298510838f3c440d3c3a904c619d446e89250d520dc41a9405783462dd470b8d0100ae069c6c58b6b16ee2da468b83431052055c5bc81411de62db46d08f071f42385c29f8dd90196362c4218a351d3e3aa43fa844f06961f4c34688c307522dbc3298f3116d63e0c0e38b6f0ca615e43cc41c7801e3bec1318f1104da0a941728f1d1e3e117c18a8a30836f2dcc58f8568835313d433482a8834f2dbc5b681a916f2194c0db8909034e11d2086c8dd021906fe52182c7152a0a8a0dbcb6f0ca60ab20aecefb079a003a086cefb1e220ba206fc7730d6e28b477d86071e2223741b682e880af2dbc02b865316f1015e5bb815d0ad62dbc5b68303037e25d416d80df16da1e641818b79127e16c42c1803d036e043407b80550b9a0dbc02b41b7839a071c2d781b71181069e0d388c0837f06fc0d485128ad72dbc2b5865316f10b4e53c82d28b133e44426854f00dd15e65b789090f2515ae5bc8b6f16da24243c943cf9ee22ddc77e82631e222374154885d079e13d2143c3230ed905763a9815d16d60a1c289455f91461cf4014454796da340429f8da1062e06d45b488291a2e110c6fa8535122912be0aa84ae8a87229437e45399a023bec77e8ef305ca05044df8d8d0aa114de35684848a472dac5bb8513050e1eaa289c6ef16d5068e0d1864b16f113d6334867684c7173c13143a99e0e093a0d2c16b034905de511844902ee11120d1c4f516ee2de42848b6d0e36144c0d6891d0746064c49683a904be182c31683b716e6148c4748a4f14ea2dcc47487d7034514ae171852a8a6b385445681aa8a57158c4c643878f420e1a28bc2e30316166a288c7eb16d913e641f848489eb2ddc5b584f5069a2de227ac14116e50f464df83d1000a0fea276cd011a2e06d441244b3891637b46ec8d011a2e154453984b289831a6443144bd8e4e229c4f944b3945a152a111c019044512a60008858894b23fc33244a386ee12c425444878c661a2a22bc8511362172a1e8cdd91bda122c1e8436989620ddc25241579a02055a166cf1d1e3e1cc4109845d1251055e22b881f1bb234046c583391bc22dac41c848702ae0b32170c94506d20b82247c91d0e710fee6c58d0110ca0fea243cdd91a02362c19c8de116d6115c462883887a30f444df44858f4e11e636084f888ef1c9c45387050ed61034290446b837a21e42ec41a196d61ac40d0446792c63bf2232c94304ad1186680853f1b420c5a22bcdd91b16027c228c48b12290df626c878306f9109e6ec8a4b084d113e0658244889700c41f183c68857204412782cf07e21d3430341f39a022da468b81f2836b34040da442789162a5a200cefb067a2a5417843ff8ace21741ff42b38e6628ec15943ef8e8a3bea1ddc45f1099044e4d1811285db0eec336825a83df0e942f741439f060b3a0a0c8e9158e07ba09fcd2f1a5a04fc0a081430c0e237417642958c0e23741b6866706ce3c4442e829483e720a41a2412b9f061aa47c38f9b03e609bc09581e2852b3de414a8f83081211aa1f2cf79052a10021e0c85d05510ba642e8f7105533ddc14a840906e20aa209fc13f0f8609a2152c8dd06da217452186a9040a3dc41f2837105490a8e15182e884db3e0c127866711ba0db41e083ef14863e447c987c904da15fc46944179d6a198a204cf830d5110067c1826c87f714dc2a842ad96de0b8c15643f79de60fc477d8a2d0a950fc6783824f1e22098c16743ef91ba0db41518a43040a3e6415283e485db3e0c38c82ec87d71a5c42143e7950e0ee2169c691145a19d434e8efb040a29bc16943db8ae2139a169c26f11ba0b4a1a9c20506a50f661588ace84db1aa41364317862e0ce21e8c5810d9e20920a6c84d029a1c621e4cb7513fe109a056c18f0c5a0fdc05f80ac877f20342a543b99526152a1d8ca270717114422b8b8486e33e0c7cc8f9b1f223e4c3e48f870afe204a124cf0704910bc63488a6f068e0bc2176c69d05d90ba610282e886a70a9413741dd9f32077219ec69114de0b3a18bc7fd0ef1084e2bc800304250c5650a82cc858f1aa416342a9840a0aa2169c92505a509c67bb8270800f001c5bb4313837a0a1c2c8430d9d6a1a242a542139e3a3c7c273845d08aa084a17cce9f12a909261278f110cea0924178c69d11ba0bb6102892505d309bc169cf9905490b3e33a88dd0d3a2494163c2051f320aa61a082a58a72078a151c3530d3d0a561a98f8a84ef22ac34f427191563e2a131cf171e55093e78a869284933c54795400b801619fa123c67b0cfd0916005867c840b3f2433741f39f92) (ReplayFast.packedGroup 6 0x19c7d0888f06c61d3c7b88ef309ce3e0c200417d9d3e03645b58b6d0f8e34046c683391b42151406a86531c2a200c754853f0cb228843728a350fea37b468b8b6910520c8c0b78a711bb2122c1a28efd048a1a0c3e9868d152a068c7c180d682d303645b58b6d1b1a368406a86531c2a06b40c78169061606141ca887302f905a674f87c71a020ce42a288031d5214fc32c8a210dca28d43fa82450d061f4c346800f077e37b454a81a316d2345c414832305ca3bf47c180d682572dcc77885290ace230c6ec88330d1e181c53888dd1df60db47888fa107fd035e7838b751e623e847b881c681ab015c06a872f0e5a03645ba81a316f6229420680d700ae035406c8b6b16da06b43938b69061606141ca818f0a7605f206bcb730e7e019206ace9f1a0214fc06c8d8d067219641228b6b16da1f1c6d0854514421b9434181ad1e0e2dd479880570346035475a854b0d1205a40d38b731de214a42b3846d1bb2109c3478a4b1222181c46e836d1f063c1c5ba8ded0916145c2c08e1514b226fc00782e51df619a4333885d06ce290c7bc80d7025506ae47a8474834f03645b58b6d02d20c2c0d68185072a063c29d817d835e15bc1828377097505a65b680d50a963ad474f8d010a7e03646c683390cb209145b587c71b42151451086e50d061a24470899715263c1c5b488291a2e37b4161800f077e093c5ba8f3100ae068c7d08f710cea0f3c17283231c2a062c0d540d581b22dac5b681ad16ea015c0d18b7b0736269c3d7816901b22dac0d380d91b1a2dac06a8f3102f905a65b98a4f163e23a44ce890b036e106c4f289e908821d545b489a10a3605a42d0417d9ee23a7c6808da116da1f1c5b4882900ae228c6ec8d17064e3aa429f83390cb2151451086e5084e1fd412286830fa61a341798f0716ea068c6f6824d04fa14d424584f109ce07cc538816f0d1e19d47d083ce81ab03645b581a701b22dac5b68f7101aa3a7c680853f1b1a0ce432c82450f8e36842a28a210dca1a0c0d68f0716ea3cc402b81a316f62da468b882902fa0e6c0e58b7482fb38542058a35079a0ac43e98ea90fea07fc29e8ded0d1a139c0c783230d1e05bc3038fa102fa16247c182ce83972db40d682df100a07342d340d581b22dac1cd81cb09b203520e5c0d916d62db402b852b07363cc46c681cb16d5037e7798f0716ea037c1fb41cb96da38543d781cb1a02345c5b687c71c2a36845b48829079a14fc19c86590a8a28843728a351d3e3aa43fa82450d061f4c3468ded06463dc45388f0716ea068c536874b02a620647d08f830855072e6808d1716da1f1c6d08b6910520f3429f83390cb2151451086e5146a3a7c75487f5048a1a0c3e9868d1bda0c8c0b783a914e209340d68f0716ea015c0d18b7b056221dc437836308de139c5908b1f1bb23bcc2458efb03e63e8414a41a789b20e6c06a415796e6267458f81ee81af2a547d083e481ab0af42a680d501ae23d207bc263075223741b682e9152a3dc40d340d981ee03640a08b7316da06b418583950b62074c0e586e906ee160c28588f50b16274206cc0f716ea2db402b88a703462dec06c884716421f942a186f30e5a26c43ab837f01420b6a06cc1411de6068c6d08d011b16151407b853f16da0c5c32c82451d3e036470a834b00ae3cc44218a350fa611b40ab81411de6340429f8b6d1b420c5c32c82451d3e036470a834b1bb2210c51a87d308da37845b981a316f6015c5ba88a501ee3cc4382840d1f063e840e78eb51222265c6f682a882af34640ab8ea911861fd4173814116e62b1c45386b116da01441cd830b072a063c2b780b703be20f415588f506ee09fc416849d03220c12173cfa11f060b1a171c1b90c490b865b6830b0ade02dc03142db86160dea163cef31ee20602156c4d907360af406a80d711ea17b4208826d134a1452154cef31bea11440c08f70839f0e6c5b680b70f560e54436846b06ee2a541be40df9f223e4c3e4884d0afe099c06f417396f62c843f28513086e218207bcd010a7e2db46d083170cb2091474f80d91c2a0d2c5b48829036a345c22186e5146a1f4c02b8f3103460504779846d1f4203dc3e38f71039e0aa45b687c716f62da45ba88a50e0a3e840a08ef31c2a3a7c401824d1d52230c3fa806904aa3e0c21b8dd9106629c40b942a982823bcc74f8eb51222265c7c1818081ef068c5bd805701b22da45ba8e9f02823bcc6c58f83044203da0e7ce15100506061d486751e0e2dd474f8ea9001e3bec1318f11029e071c46e801b152a10ac37d82e882e73bec0a7406996da06b445388070fb60eb403482110b61053e13188dd1e0e3c441d4867516ea071c54a842b07760ba207bce151a0214fc5b68da1062e19645b48829036a345c22186e5146a122c6f68df5122a230c75484b31df62da47d08d010a7e2db46d083170cb2091470a834b105206d468b84430dca28d43e9846d1e0e2dd47988173152a071c7b840d996da03dc06c8309124e0b8c5ba805701ee068c5b681bd072a24fc402803d00a62dec452814116e606f43298ac7114e1ac42b788f5091e053c20687390742073c35f86e3013a09940c080ff080a095442c82570bea1d94160800511d5073e1d080d90612249c2b788f50dc6096446a40f781ee194c7988b7516da06f402b82df16d2068c5bd8805039e))) (q (q (ReplayFast.packedGroup 6 0x227c7988fa116f23e0c09f8b691a2e20a41e6812a829f00fc5bb8b2116ea019439384370c9e1f743ce8225125612ba0a1c22700ad048e5b68b7716f22b1c091850f086204fc35888a516d20d9421b806910ee056a091cb6d16f21c6c1d183a10a3104165bd803f16da2dd45bb8b2116f2015c117846f0f5e0e8c1d0851881b72db4106888280cb2dbc11380568017002c01f806516d604145b4852280cb019406d864b16f1036e032814f00ad01960058b75007e01944478057045e036c54a805116ed036e0058b7516f600fc032888f00ae08bc5bb852900a22de4119855e80cb2de45b7805716da08f411d839f0ca60dd4032400b80162de206ac30b126e1b72005c00b0c9603545bb800b007e144c43c848281ab002c325869a80172ddc00580d516de015c5b687990a1601965f081bb0f6d002e5b6803f00ae089c5b781a10f8e2dec5ba88a504963804680853f1bda002c74f8e1506963cc47798065152a3684220831707d606d45b48d171f0628d44018829086e048c3e988c31d523634236828701ad019601f8057044e2dbc451877503422dd41cd8f7100122dcc0718fa104963804680853f1bda002c74f8e15069608a41158ef30466019406d837516d2345c16680631b4209342a3882914da118415881b51d521f9c0a987f509821f4c4ae8f070772181c34881428343228c3ba8b7516f608843d58b68807f00fc5ba416f9a022da468b88290aa105a66d08b6d16d220a4276416791d22c7c1ea414f8f2e2de201fcb7916da069c01f889f16f6192c5bc850900ae08e411b89190e6629040c98717035a21e41d78b6b114e068201fc03f045a015a09fc22902d2019207bc911030101965bc81ad0e360dd409f85a680a32dec527899d163e23a403281b70e5a14ba01fcb791f42072c70a8d010a7e3764065875b146a122c6f68b6d1b420c5c6f08df5122a3a7c75487f5007e003c1df80f7089e0d2c3e9868d1e622ddc02887c7035a059c0a08f831b1a063c2a288731ee220cc46f814e82cf2db40e58e151a0214fc6ec80cb0eb628d42458ded1b420c5c6f08df5122a3a7c75487f5007e113c1a587d30d1a3cc45bb8ef31f42003c1df8f831ee20602028cd010a7e37642278e9f039638541a580cb0eb628d43e9848b1bda2db46d083171bc237d448a8ea90fea1a3401f8fa11e622ddc5b58141091637b46fa8915001e0efc7c182a8807f03dc0d38b79007e2db427187aa807f2dcc5b680f700a20c2c0b380f7034e2dec5bb8b6b158e229c3588b6d16f2014426c8057045208ac3dc830b045e0e540e782e10f62077c156837711ea0d844168599042e0cc401f83de81ef3e840d4854b091637b40e58e151bb22ddc68b8b6910523a7c5b68d010a7e368418b8de11bea245475481b5104a26fc53185391d6a032c3ad8a350fea05bc227834b0fa61a3479881d10ace05047c18b6b1b1a1f1c26e80f683a33cc47d08f83058d06a65b68b7716f206a454a8e9f039638542458ded1bb2340429f8da1062e37846fa89151d52032c3ad8a350fea345c5b48829036a20944df816f14c6113c1a587d30d1a0744779877f1f062dac6c689631dfa035a0e8c1cb16f206a454a8f831d3e38542458ded1bb22db4680853f1b420c5c6f08df5122a3aa468b8b69105206d441289bf14c63bec065875b146a1fd40b7844f06961f4c3468b7701ad06a67d08b7b16ee015c1158e9f039638542458ded1bb22db4680853f1b420c5c6f08df5122a3aa4065875b146a1fd468b8b69105206d441289bf02de298c0d38727089e0d2c3e9868d1e6208bc0d481ad09c621e437087cf16d62dcc7798b4304da1ac456386d507523bec7b8843d0832098c3bb8f83059d06a67d08b6d16d229b402b822904561ee474f81cb1c2a122c6f68dd91a0214fc6d083171bc237d448a8ea901961d6c51a87f51a2e20a40da8825137e05bc53181a70e4e113c1a587d30d1a3cc45bb89a70522169c28588f51ee2018c02782b109921d2c0a988190e1606a4779856706023e0c233833c8353015c114822b0f722db42d3829111ea013c264870b1e623dc4680853f1bb2113c74f81cb1c2a0d2c065875b146a1f4c2458ded1b420c5c6f08df5122a3aa43fa868d1a2e2da441481b5104a26fc0b78b77034e142c03182b1075219d47d08a631df6098c46e81d10e6a36d41a281a883a32da43938a6d02a63cc42c983c11e0e3c420e5c22700ad06de5bd82a30b95069e02b822716dd015e02b8b7883473854329853481ab2dec44f8b7480af015c06a81a316f6227c5ba4185803a088a06ac0d516ed05f658c8ac305a104ae00783bf16f606042d4812a82d306bc2b786be827f15bc0c7830b11ea0c6c02681d1040d04ae00783bf1d3e3aa47838b7516f610ac0c08f911f261f247798ab511d226740f6835104b50366783813f16e9035674f8d010a7e03646c683390cb209145b58b6d0f8e36842a28a210dca1a0c06a86531c2a28d43e98a951e0e2dd479881a310063aa43fa868d025603645b58b6d00ae06b40b4817d0e4e1eac5b4417d81b22dac5b681ad0f563a7c06c8b6b16da1f1c6808d8d067236842a280d50ca638544018ea90a7e196451086e5146a1fd46f68d1716d220a4191816f14e2093412286830fa61a3402b8a95035a2dd479881a316f605f44518847086e254431c86cd02aa) (ReplayFast.packedGroup 6 0x3aac3fa844f069e1a14346824d035e06b40718d1716d2063c004884f045e12c4779886300562db43e38025091636845bb8dd9020a2dd47c18b7b1356101403f8efb01ad00ae045800b071e2db40d6878b020a048c1708b690e4e063c1178b75005606943f7854f00a60352015cb6d16f6041417e80250016048c1c781ad0f1609340d780e3031e002411784b116ee00c431385e70aae153c1f18525005602441288257009e0cec41d83828063041400581af0b86063c1c784b116ee2dd408483e106be0cec2ad83c701e200c4052410996f606bc091825702b2094412e840d1149022e0c1820300c6083c105808b082a04242324129963e1c9c005802107c20d7c19d855b03620f1c0be88e9149e0a0c35a85e104d62af41c3410990920d7c0a740d594da061a052c377089901fe4148d0104620afc3828d8c80fb13a403e829314da04c203ec2570122056421f861308960942032c00b024601940128dd916da340429f8da1062e378406588430016048c1f4838f0962113c5bb810516ea3e0c5bd85c30f8e06b4261846f163e3bcc6f6881509160b840d7824d034637d40b4834f122a26fc5b48d170d0a3aac414872708da1fd4431802b00c60944077804f1b1a06cc15f8a2d1df6029424d80d680cb2dac032810516da009c453800b024612c40128b7716ea2dec3938313031e03540fd8447009e146403e86530b1e18844048405036e18cc4548527017e143447a851f06ee022c03f407d82462db40c781fb009e146422384b10ed20ecc44c88f506ee11bc0458525088a0cec23284e900fa09e2032c2e116d100ae29286a7011608ac0bb402596da2ddc5bd8025152a0414451884716ea002c5908b7908de143c53d8a7d10b20e3c4078b6b00562dec4238b2108de29ec53e885910121c1c481812b0eae06dc5b480a1031e0c2c243402b8ca61882012cb7716f6041442388a3004a2dcc592870100162de41c78b6d0ba62dac3f2837f16ea267448581530056002c5b685d316d62de40828b7b10f21bb409483b30a16097c1ca8250805700ac2878a7b14fa2a9c0328859021205d416081d904b500ae5b587e516da2dec4238785066e18cc1ca818f045623d405c8ac7129600aa012c00b02aa00940a940a596f2170c38985a6804b2de41c784b113a610542088b6d0f9e18940ad8715004a02920adc42116f105565bc810516f6211c5ba800b168a196c1c781550e722db20aac6ed0bad054e5bb8b6916da002c5ba81050c022dac0b9412996f221e43838129134e19e20a8c48b137e267458f890b1bda362c5b58d010a8a0fec4198d191b6636d43ff89650f9621044d0895914920ff20a7c33b0761050e7c88f930f922ad427240df8006259415f80de827f1f243e5813e81bb037417d413f857e0fda098cb6d0fde0f6429e412b96f6212c21b813082470cd4136410596da002c5bc838f16de194c0de873912120c0c16b4069921a01a207bc18f0da60cbc25240699356209a032cb6b0fca1bb4553881d1045017602788f480af2dec58f8653037a0bfc2a4403f846a105a014ceb507cd003e754831e801700a4005864b16f1002e5bc8b6d00162dd40328029152a2fcc2a58eb500ae0b2c70a8e9f1a0214fc6d083170cb209141a58689045e00fc45180d5031e2dec44f8f311f06003c0a88b771ee21f2459087751f4211bc2d884470a1e1cd413486051b6a1c2c2a28a210dca28d44cb8a9310063aa475e82d31de6223c028402980ae08b45bc8b75007e01a45bd8b75007e01944518057045e2ddc02e8ef3111e0504014805080bb017401f806516da2ddc02b8b7516f604fc07b405d80ae01741d183a10a3101a62948b7680bb002c2a58eb51d3e340429f8b6d1b420c5c32c824500ae00fc0328b7516f62ddc07b87c7036a288437286830d1211b45b484371052345c45187751642003c3f187c91ee23e847c1889f1e620dd44d382270a32385412e8a350ebe244403483f11b1a0572007cb6d00ca003c5bc80570482090c01f88a316ee1dd40c9400f96ea00fc0918b6d031e2dd4032803f1146015c117800f16d604141658a9501aa13ec02e8b76824714a45bb405d96f6150c48181b70e5a1bcc02e863301421a2a082c00f16ea01945bd803f00ae2ddc07bcb7916da228c110877516d208ac11483950d7e06aa007cd010a7e2db46d083170cb209145bc8b7500ca002c5bd889f1e623e847c1803f1146152c75a8057045e3a7c3e381ad16ee3dc4590810505962a5470a846f01aa0d2c28785b10d12160c385854514421b9451a89971526003c48d805110063bcc07b400f8016152c75a8d010a7e2db46d083170cb2091474f806500ae04141658e1506961a243e38b79035a2dd45bd803f16ee2c841178a9508de143c2c188a301aa16c4385854514421b9451a89971526063c108832b00a62fcc1ab853d1ee2227c7988fa1001e2dd4032800b007e05545368781078a3044242400f96d234642aa83cd001e3a7c7548811072a2db40d685b1039207340e983570a7a3e0c1158229097e0ddc24e848104ce06043b18ef2820b2dec5b68b79035a015c082891d134e1ebc0a7813f16d1041674f800b1d6a340429f8b6d1b420c5c32c87c700ae00fc0328b7516f604140918d8d0a8a28843728b770286385451a8997114600a4779854b048a1a0c344846d1ee2)) (q (ReplayFast.packedGroup 6 0x2964236888d0082385449f887d06061ce411380530bce1bc4147404196e6159c2458ef116ee2dec05887451df60cf43e48156805704140028a9500162dec5a28b79071e2db401584b113a6105420887cf08ea0e5447a402b80162db40828b7b000a2a545b9838916ea159c7788d010a7e00946ec80cb1b420c5c4218de1168a3dc45bc838f0ba63e847988b41089e2054429818f06160d3c1868f0708da1a3c33a802b1c2a062c069898d044e12b42d982a480573c1c6ec8d010a7e0c5c6f08ded1bea032c42188151d6a2dcc2b38ef116ee2dec2288151111a1d14303810c800b00145bd8b7716e62c7c5ba8105133a2db4020802b16d62da439388a7031e002c5bc838f009229ec02b8b7b14fa2da45b5885100c9015e2de86e10dba18cc2a4868b0ff202842908641099901265bd8b77000a2dcc58f8b75020a2674020802b16d62da42dd884f10a20192020cb7b16ee00145b98b1f16ea04144ce8b6d061600ac5b588a7031e242c0058b79071e010453d8a7d10b201245bd8a7d14f621644ce8b6b114e214457a840d0e0e1a8c27582d5033a096c3f0811a809316f402b86330a42133444a868a80832db41ca830b031e2dec2dd85c5119e0124117884f024201bc47a8561017e021427487cf0952019a018c1190d1500ae0828b7716ea2dec0028b73133a2c7c0058b6d031e00c45bc838f101e00ac2f3822b070900c60828b7716ea2dec0028b73133a2db458f800b16f23e84093838f1c2a3dc4407850f0bce11bc1178851109e3bc4082802516ee2dd45bd8b73133a340429f8dd901961d6c5b68da1062e378440a8ded1bea122c0b48a59137e3aac3fa8863035a113c1a7868508da2da4393818f163e242c2b38f83022629b47988031020a00945bb8b7516f62dcc4ce8d010a7e3764065875b16da368418b8de1102a37b46fa848b02d229644df8eab0fea3bc4227834f0d0a11b45b488291a2e063c3e38b1f1216159c7c1800b07d2009c1268d8d057e0b4c3e4884d00820d92018ceb50e8a3bec17887c906ca146c158808a800b00145bc402b827210e2002cb6d00160e3c00283950ade035400283950ade23d45b6830b031e01fc005838f16ee04145ba8b7b114e02440158879035a06e43e7813706ee000419780310002002c4d5873314ca040c07b40318d6220b4018822f020e1f6c42a4031871e0c143958191022e04441b4402b804a2ddc00584b100562db4002818f0ade041445380911a0214fc6ec80cb1b420c5c421807f1c2a28d475a848b1bc22dd46f68df5122a2a1c3d2830d00523c1c1ca88f510a600c468c838f1f062dec0528d8b01623aac3a2881107523e8416c86050c8a16cc7b882cd0c0e0d1c06b877d00a60e542b788f50616063c4d5873314ca124c24d84890b1e01e43198095045e2144159892300be23ec35c86650c3210f422c844c81af3cc40e388dd01b23bf449284170d5208d40ee40d588722daa03cc30b031e01e405f80850171017e491805e816334046c585451bda37641e840a58872002a048c30b10e6036c3048879105a1ac203fc00516da002c1c78653072a15bc47a8738806300145b6800b071e0e542b7807f000a2db40058b75020a2ddc01883950ade23d4185818f0e4e0e3c5bd88a70b1e019c048843900150246048872713561e7a048c0910dc221e40dc87cf045e21441bb8001065e0954182872b0f3604640c84091872a15bc47a88530616063c1c784b10efa181408a811f0232042c2d985bf06d21a2c00b82290c4e15941bd817b170a0e2c1da84f280ff10e45b54067861621cc06d86090dc221e43e7879b10a21d72018c38f0316194c0de8395044e24fc388811f0232128c46a82590dd100160128dd900562db4680853f1b420c5c6f080cb10863ad42278b691a2e20a40188b6b1b16027c6f68815091605a41a7830d14b200a454380051c2a26fc75587451022019c0828b690e4e2dec5ba89ab0f3d019e7988fa1020a2da43938b7b0b1e2dd45bb88a714da2db47c1817d114a1c140328477081a1c3c779831301de019c77d83c31ee207d4124400596da2dd40828b770062063c5bd803d037a0c0c40283c30016062c034822706062dac4538b6914da1c9c56386b1037e001427287e1106e17c203ec2270606063c0024031804a00ac5b6807d1a0214fc6ec80cb1b420c5c4218de1036a1f1c213844f069e0c345b488291a2e05fc0148d8d16ea04140188e1514623aac75a8a870e8a20442458ded082e3bf403f408b87860b1203fcb7b020a2dd444f8b771f06035a03ec02b1a0214fc0128dd901962db46d083171086113c6f081b50f8e109c1a7830d149604145b487271d6a2ddc5ba8f8316f637b4245816914b200a454380311c2a20cc7558745102201f442889b10e1e235c7798efb01ae1e7a03ecb6d16f62dd40828b7716d200c4393858f00cb22940584031835a062c329896a800b001439588a9014207da015c00b02460194170802b16f604145b5884f10a22da45bb810516ea2dec45280b0805704140058123004a2dec03282e116d21c9c5b6818f001208bc1c784b116ee2dd42e180e3035a06bc12684c30056267458f87710b8a0aec5998b31025201f2015c0251bb22db4680853f1b420c5c6f080cb10862dec0828065102a37b46fa848b0016048c170816914b206d40d187c71066) (ReplayFast.packedGroup 6 0x5b62c78b7a82d30034157416789be2dea0aec63f16f5056e2028b7a82b30fcc5bd415788162dea0aacb3116f5054e4d78b7a82a329ec5bd414f95e22dea0a4cb1516f5051e61e8b7a828726c45bd413195da2dea089cb0116f5044657a8b7a821f21445bd410b94fa2dea07acc3f16f503865a08b7a818f30b45bd40b7909e2dea043c00d076d020650c807180e22dd203ac74101c22dba006c00d16f101c67838567142101065b680b70616018a006c62d0a12192c038800d0c96010434d8b6a80e32a2c5b94041801a044c5b7802716d900365b6800d000a07a45ba8a65069a2dcc5a280c7069100360a185090c9600141a68b73001a005400b83a107da0cb4307853111fe2ddc32880710cd621d45b58b69158e00140f4864b16d622cc5bb834d16e61f5c5ba818f0c5a142404680650e1e02e42ed8af7008101c600680150c96005c00283ed0a6219440088b770a1208b431683cb0c06050c1d0832d11fe17ec1a68b730c1e0d7403a8ac700e2192c2a640718c961424316834d16e61f5c2d688b316ee08b40c780b901ea17342e8854100822bdc2ed80710b1a006c08740758a12192c2a68b6a808300140f48b7302f22ddc47487d716ea192c0208755155e2acc03883f30bb627f45998953070101c6116819b0e8e0064087400d869a2dcc0028b7500e201d4325838f001a067a03ac075069a2dcc3eb8b75045a18b4284864b00261b9c37481b916d603fc5bb892d07a62c7c4748af7028e04443c380b911fe2adc3f983a5047d01d63918075000a1c8c1a68b7303d2020412f8087083e13fc5b48b77011a0192040c7cf032501d65b581ad16ee23a458f8193000a001c5b582ef069a2dcc116818f0c5a1424043841f09fe020404181470a0a2da405088ff00ea02fc57b813104ad01c61a68b7316ea192c038810b123606b43e78b6b04be1b12006c005001a004c06683aa828718b4284864b151618b42848142828f18b42848948828725241aa80af06320c7209dc657027504fe5b588a7062104f62698124827310345bd40c78e661ca4063413781f61eb2021c0cf008504c636582ef035a0e44095c2ef035a07ac1cb412990420942093c141056904860468705105d045e08b8b6c823324e407282c8822f2de43d48004822b05b40fc847304b5044e5bc8b6d0f520012088c64d03261fa444b86e8821f18b405f8110814f192c26d862b056d001e00380048133026405382748203099c0a3892081af3ad406b40dd96f200143c481e70e35010e1d181c10085035e74f868901ad036610e80d8800f03740038b6e81bf040408780de822313a4149410d9d3e188a085c8a516ed042606183f514f1041606e8b6f000e2db2081c341152a09ba07bca1f004a18f450c40f190361fca06bc7cd0a960d6c488860701ad037606e8b6c81bf03cc5c240c19406185203fc07f1f061efa047c08f08a6051c06040c7818e2da206ec7a916f1036e1fc84f281b3085412b40d791ba2864788885d06da290c35480690682078c06ac07f1ee21efa069c91300f902d646e80b1924a01f2024cf070091025630382630ace0252024c04904c63c441b540a59d6a287c05240ad80be0d6c4618f1d1e3e117c45e8802804b188c479400b9d6a0fba002c00516f2192c012800516f2002c5b68325080607041b94025800a2de43258025000a2de4284862d00160e3c5b68149055d0096002822d015a2dac5bc864b16e61424316802516d2002c1c780b1000a2de4284800b071e192c39c8b6c81632dbc24b88b3114e2db415885ff12922aec47f80a100e902b60028b79001619ac5b640a58f1a152a04fca190a9502567798a18812300340cc408b96da1f7c478407f9f362b4a03ecf9915a501e675587f480df3e840eb40699f420812033ca93049d017e236824e80bb2a4c347405795261a42029c4d51df901265168efc8083059c5bb403f88ae2dea01ec02102b100ae1a7830c80531e941864025800a00940058b7900522db41ca840306e500a6002864b16f100965ba80050c5a2dcc0058b6d129e063c185822d119a11a434582dd01420a845bc864b0a1215642018325060e02b447f83930f9e16b405a85b310a6141c25b84d3027a274c5028406800b0104082802b16d21c9c0028a9500162dec5bc838f16da174c5b588a716ee2dd453680251c2a24fc0c5803d111221f403480d3037a2014029807d0fd214743f087c4804b34040828005152a002c5bd8b4516f20e3c5b685d31b1600946ec802b1a2e2da4414809f091637b40b78a590a7e368418b8de10196210c40a80491d6a2a1c5ba844f069e1a140148fa11e622ddc7c180b11d561d147838f7110220ea433a842b007e0f3a024c041005604145bd8005168a002c5b68f71152a2de41c785d31b423e847988b41004a2dd47c183890092385449f80dd00ba1ce2024cdd91a0214fc18b8de10196210c40a844f069e362c68b8b691052027c2458ded02de29643428ef308da2dac5bb80b11d5622c409f83a901be2da45368f070e4e2dec2c98607059e17ac40c81430e9625b4207404180562da45ba800b16da04145bd8005152a2dcc1c48a6d1d6a2d145bc838f0ba62dac25e899d004a2ddc58f8ef11a02362c6ec8d171052027c393853f0196368418b88431bc23dc47d08f31089e3e0c6f688150916063c0b7834f061a)))) (q (q (ReplayFast.packedGroup 6 0x1c00a818f073a143c3738377035a0e6c26185b50f5e192407184b505de14641ac812d09a21c7a00ac005014a0e6c00a8a95073a024447a854c802b02940028007035a0e6c5bb8093096a0e741778b75002a06c4292812f126205940b58377094e04640b7818b049a05dc12b8519005e013c22980b309ee160a00ac005000e06b41ce822f049a014c0028411002a0e6c17788f504da12741ab843d00d62704292898880a70294002800705de0e74117812d01c606b41cd84b5035e0ddc253835909a201dc1ee84c8809f01b4002402f800a2dcc04984b508b6068c2814013800a2de45b68093031e0e6c25a8b75039e00bc13280130452143437481b90bda02f40b08a9503be0a7c0328143021e1cdc07781be805f0294002819b1f062de45b687a91c2a010468b8d8b04e61f7c32c80071bb2210c51a87a50d0a3dc4004839b1de612d47838b750e46058c1ac864509a200bc0028b79152a2db43d48b75039e097c363822b0136013c29281d1036205440858707020d013e00280a109a219445bc864501262db40c78009000e12d42228449087a03940278b6d128a13a41408052809f09ec14282eb009e00140048645000e024c13d82eb05e609e421e8a95031e2dd40e7859f062602dc563811b0326056c2ba8088809f013c5b680df051a036419f404f83b215642ad850f0aea17f4563402f80c609443e782fd005e013c38c8e9f0992230c02f86750d3a003403e892511ba181c78e8f1f08be084c22c80d883bf00145bc8b6d0f522dd40e78257088e0ac40eb806483bb213405a871883b313443288b6d11fe0f5c0ac84c908ba03642f141d196ea0742060c00516e604bc0a680c116e604bc0a68a050c2903063da87f70181075e08782f683a302dc0878064808302940028b7903a210ec2088415008107465bc889d16e5073e5bc8b69039e22745b941cf96f202940028b690876104417041cd818601ba0e5c10900df066c019808700dd07266d0808a83373cc4052cb79000a066c5b787a916d901267798a190092029204acb751f06025207bc00500320074053405b950e3c1c5ba80f7143e027c788806711ba17ac02d807e838f1f3403341a9800a0e3c06282e30e29048e0028011002e0e843fd40fd800a0e6c09185ed0db223d2033cf0700ba019c03740959ee22ddc783809511ba01fc49280fd0d5206a20dec1bd036d057600080af016604e40ae81b68237001413d828505e6046a0cdcb75033507160b086e8829721e422340b5800a0bac10c814b016906fe47281b716ed06f6002800700d623dc45441bb914e0c4c223409f813e01e40848262833f00042b78250809b01340cf4181809a06020a4c04d0291064e0268192824301340904119809a046206bc04d01ad0196026806482fb01340be8b7a836f01340db4051809a014201fc04d007d066e026819a833301340cc41b5809a13bc5bd41b3809a064a0c8c04d0321062e026818a830f01340c340f9809a03e20d8c04d08dd05fe026841a82f701340bf4179809a05e2046c04d011905ce026817a82df01340b7416d809a05b20b4c04d0859059e026816682bb01340ae415b809a056a0acc04d02b104e6026813882af01340ab4153809a054a0a8c04d02a1053e026814e828f01340a34143809a050a098c04d0261044e026811282230134088410f809a043a0a6c04d11b1042e026810a81eb013407a412f809a23b2070c04d01c1031e02680c6825701342de4125809a16ea05bc04d016d04067c180b0810302045b940959e0e0252078c1010f7a053204ac0950a95035652186a901aa003205cceb51d3e152c3e68066814f2dac365812a814b078403fc271081201fc006405381b2012c0fe40259d3e188c01280531de6009c172404d809a2de2043c12f16e901863e0812510350136116804d0c96021c4c38b6c809b192c23d85090c9618b45b68169083a107c5bb81730a4a2dd40528b73045a0c1c4a488ff031e02e4002891d071e0e8c23e86e30e06029c026806111d2225c5b5878701e10676474898109290296209860a80af3cc405280570cea1a74006807d124a2374783860682e318cc0c78560801f0554007412f8ace297202ecb751e0e0172038c0f700e100ce02f896900650496319817081033bc404040a78ca206c4026cb69061608b4064804d061e029a026ca9b0a1205cc316818f0ac2180c05f8133024a011c0268257025e06720d8ca6d16e906ae47f8948835300343e4807c80cf1e3404a405d80ba019c2b38790834f3ad40528a1f0129034e34e80d280d309dc03441759de63c1c02f41559bda133a07ec0fd0d6e108a0a4c14902aa16f2069c0d3001902d614d83bc80df19d403740b18d3a02c2037c69d00dd02c6058800c80df02d4006406980fa0036006806f00d104ae0958b6a829b0534002411982ea04645bd41a58c5a1dc45bd4095812a2dd207bc0f70015040e3f08ab70ae5003600681028347104428c402f809e00ba0d0cda116da001c6ec8320820b0414002400d83c600340e2419f96f62144323412182422dea037c00d00dd01960328b7a833b0034231419b913e2dea0ccc8a516f5064e1048b7a8323179c5bd418b85922dea0c3c4c516f506061008b7a82ff0eb45bd417982f22dea046c08d16f505ee2ec8b7a82eb27345bd4173801a17ca0b7c93916f5) (q (ReplayFast.packedGroup 6 0x66c00380050026034401b80c91c2a345c6d0808b02aa3a7c3e6854b0fbe032c014875b146a3dc4543801f109a3e0c033405389ce217403f4037800a001c5b9805308222de41d081e7093a03245b4804b16da063c15880cf019a024c25a8335098e05145ba844d0c26185c47f8a6d00be0154003800500260054006819b0a9603245b4805316f2012c5b6818f0002034470a8d170fbe032c6d0808b00523bcc3ad8a3502aa030c0ba8f710cea2ddc45d88b9056215dc2238037035a1c146c58139150206ec41980e11f06016a02ac4e90e560a5c0508073014618c40ac82570152115402c842500aa07f202fc005002a03245b48b7300a62de45ba8a6d096a104419a844d0126131c0258b6d031e00045bb82b100ea08bc12986b30e0a017c0018447114e06b442a87e10fb6132c0ad8255032e1d0a02fc00d000a066c00380130192012c5b68b7900a62dcc0498411098e094c359854b096a0cd42268f0716ea079c1d08ef301a2385468b87df01961d6c51a8da1011605540618a87101e362c540805f11ba018c0d3405f801a066c0028007002603246d08d171502034470a87df0196022c0148ef30eb628d40aa80c302ea3dc433a8b7700fe017c788800b106608d40348f831249018e30383db1065017e002819b002a03245b48b771176217478f82691426282c29b817d09c1014e002801516da2ddc0678b790e4614640d786e901fe224442a404b802a00140688b7916da01d40ab80cf00961c8c28c88910dd1012e052800501a203245bc804b16da2a545b48b730742104406e8b6b02e5012e00280c916d22ddc5ba8015000a0ca400a80b7021e066412a86808087004c0028d8b04e6055470a87a916d9010600a850f11ea097407c403f80261f7c0658843146a045c70a402790be009a017cd1904e6009e0a08d8c804b28d400cc91100dd00560028b6f044e2db44d98b78802704146ec400d9d6a001e0038b6c8013066c6ec8ef116e63dc45bb80c3010e01bc46e823512ba01fc41986df143e0202003c00516f21ea400a8b6f16d62ddc0e781d1000a2de43d48b6f039e00343938005000e2de400a8b6b0f522dbc0138b73002600245ba81470db6362c0208d1704e638546ec8155008610545bb818f0c66208400c80ef00c608a428680bf0379004e0028b79002a2dac3d48b6f004e2dcc0038d8b0082345c1398e151bb20554021841516ee063c3198821001200640e7850f02a2042c08880bf0c3603bc454822900c500360048b77001a03d4009800516f21ea45b781cf16ee0544085861b002a00245b58b750286044c2664013825600ba006c00516f21ea45b7800916ea00fc006800516f21ea400a8b6f00122dac5bb81cf0026001400a8b790f522dbc0048b6b039e2dd40a981310e0e16444534013836e0742006c1b1005d0026052819b000a3e0c00a8d8b16f21ea45b780411a2e36845408b6b16ee009c5b98f711c2a001c6ec885f019609cc4218a350f4a3bcc1cd8f07152a024407e80091d3e1f4c1ad8675000a066c74f87a91c2a2dbc0038dd902aa230c30388dd00fe249442e84091e220034012807d046a20ca004c0a5000a00645ba84e716f200545b587a916de009c5b988d10e623c7425a800903b6001c049839b0122048c24f85ed08521434009842505ea0262017c00516ee2de43d4801516de2dac0e781d080272de43e783a704a10026002801316ee00545bc87a916de2dac1cd81e7158e1bb409f80a5000a066c00a8d8b16f21ea45b780411a2e3684540839b03ce033400985ed16d6009c5b98411057238540038dd910be032c1398843146a1e9407e8e9f0fa609b40048f7101263bcc78380ff02aa02b44618675005e24bc073402f800a066c3d48e1516de001c6ec86170c2610cc78e860711ba01fc42e8f11004a202c4194013800a2de43d4801500ea2dac54a816d000a2de43d48b6f002a2dac5bb802716e6362c0208d171c2a001c6ec8273152a0554248802f0025010e0028b790f522dbc00a8b6b16ee009c5b9818f0c662084009402f800a2de43d4801516de073c5b58b77004e2dcc5ba826d0e0a056c0ae4019800a2ddc5bc801516d61ea45b7839b0096017c02988091856201c3d882b1003201d40f3802f0dda00040354019800a029400a8b790f522dbc5b58b7700be014c0138b73031e012c43c84c9043e201c6158043003a006c00c839b0ea203fc0ef8933152a1fea035c13911c5017e00a8b6b158d014e0028b79009600545b587a916de073c0c788a702f607f413f86b0805f00145bc87a916de00545b58b7703ce03340c7801d003600641cd87cf0bda2a540ef4015800a066c017845f003e3dc45bc87a91c2a001c6ec81a1026a00545b98027056a210c51a87a516ee0554342812f1b1a0e6c6d08ef10f8e0e745ba8f07008205341ad8d170cea2a040d7883300f204240298191101e043404a4053831e00f4094402f800a3dc45bc87a91c2a001c6ec81a1026a00545b98027056a210c51a87a502aa1a146c6824d1b423bc43e3884d0082345c7c18a81106601e40e5401596f200140038015031e0e7428786e706ee0e6c3d78649035a130c0718093049a00bc198882109d2189c029805f000a0bbc145828d031a270202fc08f04ae1404144818280a716d40d684f7009e2db436b8b8512020cfa017c0a5000a) (ReplayFast.packedGroup 6 0x91c5b9809316f23bcc3d48e15003e28d4015800b02aa36840458d170616005c0768021122205d400d8011002600145bc87a91c2a002c0aa8da101160e5468b401180223dc40c484fd0cea00ec1828f830039006e002801316f21ea470a800b02aa36840458d1704520e54008c013000a029400a8b7916e61ea470a800b02aa36840458d170ade1afc68c82b50e0a006c3fd819f16ee2a5400840218026001400a8b790f52385400581551b42022c68c82b50e0a2dcc68b80c50042008c54a822916ee067c008402380260414052800516f2008432486450f5238540058155002e00e46c580451b6636d410d88c90ae200d46d0808b1a2e03141c780e901da0c2c00d8b73096a04b45c284d30aba0624182838b01b5008600980a5000a2de43d48e15001605546d0808b1a2e03141858b731a32006c1bc84a1023e161200bcb7700260294002801516f21ea470a800b02aa36840458d19056a1c1435882a70e4e345c1858b730ade2dd4536801b03322b1c09c8011152a048c18d87cf04ca01940ad87430e1e014c1e18759038621dc3d140118026001400a813916f21ea470a800b02aa36840458d19054e1c9c68b830b056a2dd40b3862102b606dc0c7883d0c6600c2005c005001a001c245801303363e0c6f6824716f21ea470a801f146a00ac77980c302ea2a1c7838b7500420034003801309160294002819b1b422de40c78f831bda091c3d48e15003e28d40158ef3018605d47838b7500362dcc25a838f1ee219d401b801d0016004400b812308220cd4024850b0aba1914324844d065a184c2c180f30b66141c36b85b104262404303807b11ba154c7c880b08017003400380130916066c0028ded048e2de43d48e15003e28d40158ef3018605d47b8867516ee3e0c00d8b73012612d4011805316d2345c025800d000e122c0098015000a2dd45368da1006e2de40c78ef30f52385400f8a3501863c1c6f6801b16e6024c25a82630c0e002c78e845f137e0a642c08a811b160bbc07180390e4e20ec3658137023a16c2025c8dd0162012c7c88f931b1615fc17780e30072180407d864901e1008e002800d0336368401b8b79071e3bcc3d48e15003e28d40618f0716ea2dcc40782d90b06362c32286490b66012c46e82cd0c0d008605c82f911ba2ddc788836d01aa217478e8f1f08be28543fb80b11ee100760cd8f0716ea0074011802109ce2134069405396f22dcc2b7839511e9012e00680050916066c00380131b4200dc6f6824716f21ea470a801f146a00ac77980c302ea3dc433a8b77031e3e0c7838b7500fe02c47c88f93046a1f242bf86b710ba3c4400588331502345c1858873010a0e5404e8564806f122c052800500260034003819b1bda091c5bc87a91c2a007c51a802b1de6030c0ba8f710cea063c7c18f0700362dcc04984b5038206b40dc837706f2362c32286490b3e02f401b800d000e004c24580a5000a066c5b984b5031e2de40dc81c106ee024c00d83790b3e02f43248645152a06b46c58b6b071e15746f682470f52385400f8a3500563bcc06181751ee219d47c18001066a01240a2844d0c2603cc02580070916004c00a8f071bda2de477982630c0e002c22f89bf053216045408d190e0a04e4436404b91ba02c47c8852d03ba154c36b807a806f1f3c28c856f0106345c14c8a811066287c005809f1e22237403f80b110ba1cc40ee401f83421d6a00dcf8316da012c00d8015000a012c5b68b771f0603245b48b75006e201c404815b003e18cc0298a95036e043c032405380260014006800703363c1c0688e150192345c3ef80cb006e210c51a8a871ee22ddc5bc8b7503ce00a43d28879019e033477982d908ea3a7c1d086bf0a961f3428c81c501ae1bec033401f800a2dcc25a8b7916da063c0f38093006e014c05e85611292001400a8b6d16ea2de40f381ab006e201c404815b031e03245b48a6d10f201d406780cd16e612d400f822f0452146435f8001015e2a94383844d152a1c3c077861d029616c405587d4803f001400a80c916d22dd401b88071012056c5bc81e70356063c536801f0562052c332401f800a005401b880918562de40f38075019e033400f8005002a03245b48b75006e201c404815b16f2079c0d588790b061fa45bb818f14da03445b98093096a03fc02a8005002a03245bb8b75156e2ad41b24055836610f40c584450bf209840b4829303ae053c2ed401f8dd21b8c35f800100d62a9200dcb6b000e004c002800d03362de406681af0d7e034470a80c91a2e1f7c0658843146a2a1c7b88029019e10e402c8e9f0036007c2a587cd00a901660098005000e00340cd8f0716f203340d786bf1ee2034470a80c91a2e1f7c06580291de6210c51a80c302ea19d45438b7716ea033c21c8e9f05f202e42a587cd1e222374033807f0f9220c202ac84d00cd014e24684911549012e00980050192345c0e480d11c2a0552024c00516e6024c3f64037801a004c003819b000a034470a80c91a2e1f7c065804b1b42022c0148ef30eb628d40aa80c302ea2db47b8867505622de40c780371d3e152c3e68b7500a615dc22381ad1b162a0441982e50091014e5ba800d000a066c00380131de6034470a80c91a2e1f7c065875b146a36840458155018600dc17c826311ba00a40ba8f710cea3c1c7888053001a))) (q (q (ReplayFast.packedGroup 5 0xde41bb80010da62dd403a829d04aa23fc387818713960562004c0050016004c00a8003071e203c6c5885f0196005c68b8843007e2dac0088121048a063c3d48e150086368454080070016066c082800d16ee3dc47788979061a030c01986751f0600d400d81f10011005e0118b77002a002c001838f101e2dac0088705024205e40c788e9002e00545bb800b024202340638b7500ca169200bc02511761e3c3c1879501120f245ba80350206066412d81390d5e11e40a48194802300140098003071e203c6c5885f019609147c187a91c2a3dc468c827310860064009800d0016001c052800516d22dd42b387a91c2a000c1c7880f1b16217c06582451a3200fc4bc830d04e6214c0628b6b011a0604185818f1f06152c7b881a90c8a05545438da100222ddc24580130046002c6c58a811bda2dac56388e9137e20cc432858712ca293c35881ed13be0bb437a864e8023015c7c88f930a5a0044099857b002d0066778801916ee08d40038013001a066c0058f7116ea159c7838e151b16217c06582451a3200fc4bc830d06b619d41398155018636840438a8111ba20cc038807e803305540104011800a002c5b480c91f223e4c426857d15361ed404e847f086a01ec2b285530719000e0058005014a004c006819b16ee23a42a587a91c2a3dc474f8027019609141a5868900522dac0d686e700062da468c802f01920c2c016803f132e3e0c0c78853030a160c2e0801106ee12ac0aa87cd00ce2134027871880232ddc003800b16ea3bc406080188007002c001814d16e9000e01b8013000a2ddc005802916d606b42c187e9031e3e0c373802701961ea470a8f71002200540058b7711d200a4018815116d606b42c187e9152a00e40058b77152a23a4014803116d606b42c187e9031e05c4088803b000600d43f9403b96ee2adc4b386f904ce1b040038b77002a002c4748b7514da0ccc0284039836e04e453a40118e362dd401a891d07420e8c35f8a6d0e4614640ce87f3103202240508010806f3e4c0cd800d002600140058b770a963a7c3d48e15004e032c122834b0d123dc400f8a35132e017433a810111ba021c3c687cd024e0552008c5331de2004201ac00b08e20182018c015000a04140118b6b035a160c3f486e705de05fc0ea85e1131218cc0b88967007a26e435f822f0e362a54092402980162ddc0a04025800a00545bb800b011a1ea4090870503ae05a409d825480472ddc097800a80370034003801b00150086003800d001628d400dc02b0399005e0028b69019202d4023813d17090046009800b000e210c014802480172db42458013000a001c082819b1bda) (ReplayFast.packedGroup 4 0x8bc0a681a50b2a063c7c18ded048e1ea470a801f146a00ac7b8854b0332010401e8011070a363407b80a71a2e09cc42680bb01d605542e48a871d3e071a001c02316ee002c00a800116ea05340c8850b031e143c474819900062b1c04688870eaa003c011800b002a2ddc0468001029a0644286850b031e0e8c35f851904be0022007c01111ea1f3c020825d018e025c2d3839516d229b430d804d0e1e061c08a83c9056221dc433825b0b62074c0af4003800e122c0058015004600140cd8013001a152c0008b75029a0644286850b031e3e0c6f682470f52385400f8a3500563dc45b58d8d05de000c1c783a30d7e165c74f8519007a07ac07b8997070a095c02e8d170cea09cc007801c80072ddc01180a5020a00140058b6b035a23a45ba814d0002079c28789a713120794001849f002e10bc4984017800a002c0118b770002143c5ba814d16d606b4474898903ca293c5bb800508321d840da4011802a2ddc12f822b00130e140328b688007002c0118b77000a23a452884b50ada10643b0400196ee0054011800b0022000c1c7880f16d600040128c2300121c14090808d16ea0664536806502721c3c0c3812b139618cc0d5815880030054052800500160024001838f101e2dac0088705011a12e454a80c705b202440e081b90f9e)) (q (ReplayFast.packedGroup 1 0x145b580010a1e000c54a81a5031e2dd40d880b7029a01040084005800e122c005801500462ddc0098005001a066c0018a950002143c5ba81b1016e) (ReplayFast.packedGroup 0 0x2de45b68b7716ea066401180150016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4400000a0000040400020000000000040900840000000a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4400000a0000040400020000000000040900840000000a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4400000a0000040400020000000000040900840000000a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 86, 91, 100, 103, 110, 157, 174, 182, 205, 207, 230, 234] 0x4400000a0000040400020000000000040900840000000a0000000000000 hsat ?_ (by rfl)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j6.mp hpred)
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

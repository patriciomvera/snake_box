import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c64859)) (.fork (leaf 0xe21b43584d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3d479873)) (.fork (leaf 0x1a224446889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdc5b124a)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee1cc33837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x10c145) (leaf 0xbd5732e4)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf75e725a)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xea1cc29833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1a233c668cb)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722644b889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe7dc838e)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19224444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xda17426845) (leaf 0x121812)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x15222414809)) (.fork (leaf 0x1161a5) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x103e00260)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 20 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b632c4d85b)) (.fork (leaf 0xe21bc3582f) (leaf 0x114621440))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17e2ec4f89b)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa25449815) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe2dbe24e)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de39c718c7)) (.fork (leaf 0x2022043e879) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc4d82302)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x5d03a)) (.fork (leaf 0x16629451883) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfedf625e)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb4561234)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x112a23)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12b826)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44680d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd45a1246)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x10a60d264)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 10 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b23544c859)) (.fork (leaf 0xda1ac2682d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc5388f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x13625c49883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x101153) (leaf 0xdf5b736c)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1d239c71867)) (.fork (leaf 0x104a07) (leaf 0x13d84a))) (.fork (.fork (leaf 0x101147) (leaf 0xc157b2f4)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x20238460881)) (.fork (leaf 0x1c22844f899) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xfb5ef3dc)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc738e3)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12a824)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19623c45883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x122894)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xea1541a815)) (.fork (leaf 0x1d22a453889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x106e06262)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x17a2ec5a8b3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1288a0)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x12622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc8589310)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1308b0)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d2394718a5)) (.fork (leaf 0xfa1d42a835) (leaf 0x126645274))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb8569236)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17e2844f81f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12c8a8)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de39c5786f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd85a9248)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762bc5582b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10ce12422)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 6 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c23646a899)) (.fork (leaf 0xda1ac3282d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xba16c2a853)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3cc71873)) (.fork (leaf 0x340580a012223846010) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdd5b324a)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x106a0b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbf57723a)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023f478881)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xf95eb25a)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x138840))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b22644a889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe9dcc252)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x11e23445883) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xce595242)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x151872))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x105603262)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1de1bc35867) (leaf 0x115623444))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de39c578a7)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x10e195) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe3dc037e)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ce38c63867)) (.fork (leaf 0x2022043c841) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc6d8623e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2102202402803004)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xffdf825e)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21d432835) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb6565234)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4d81f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf15db256)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23bc678af)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd65a5348)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x104169) (leaf 0x133836)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x10316d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x17e2bc4f88f)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f63cc71873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xe0dba24c)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021fc3783f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc357f23c)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x87)) (.fork (leaf 0x14227c48821) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xda19422825) (leaf 0xfcdf225c)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x2023846f8d9)) (.fork (leaf 0xfa1d439865) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb255d2b8)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xeddd4254)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13be70280))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xd259d338)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7a0d416825)) (.fork (leaf 0x1722c454889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 17 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021c43786d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3946a8c5)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xe6dc6250)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239c728a9)) (.fork (leaf 0x18624c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xca58d240)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x102dfe260)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d239462865)) (.fork (leaf 0xf21dc39837) (leaf 0x128649276))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xba56d236)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x10ea1b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf55e3258)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x2023c4748b1)) (.fork (leaf 0x16224447889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x12581a)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x20230440841)) (.fork (leaf 0x17a2c45688d) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10de14426)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1b435865) (leaf 0x110619268))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f63d479873)) (.fork (leaf 0x1a228448889) (leaf 0x144681286))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdcdb224a)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1dc33837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xce12423843) (leaf 0x11d80a)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023fc78881)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf85e925a)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61dc39853) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ba36c6a8d3)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422644a889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1298a2)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19226444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xcd593242)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x131832)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xde1ac3384f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x17a2d4568a5)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xe35bf24e)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de39c71867)) (.fork (leaf 0x2022043c871) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11f88e)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7506a)) (.fork (leaf 0x16629c51883) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xff5f725e)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ea1d439835) (leaf 0x13a844))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb5563234)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x14227c4d897) (leaf 0x159eac292))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf05d9256)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15e27c4888f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd55a3246)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xda1ac1682b)) (.fork (leaf 0x15e2b45588b) (leaf 0x154878))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10ae0e264)) (leaf 0x1ee37c6b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f63746d85b)) (.fork (leaf 0xda1942682d) (leaf 0x13583a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2c45788f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1a625c49883) (leaf 0x146685508))) (.fork (.fork (leaf 0xb215429845) (leaf 0xe05b924c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021f43685d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11e88c)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x85)) (.fork (leaf 0x1822844f891) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xfbdf03de)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf21d439865) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb155b2b4)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b627c4d893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xecdd2254)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19626c45883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xd159b244)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722a452889) (leaf 0x152874))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1328b4)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 17 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ba354668c5)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe65c5250)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x18622c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x120890)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x11620c05803)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x1025fd260)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da39471865)) (.fork (leaf 0x1ea1d432835) (leaf 0x13b846))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xb956b236)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf45e1258)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de33c5786f)) (.fork (leaf 0x12223c46889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd95ab248)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2c4568a5) (leaf 0x185703604))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10d613424)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b43584d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f63dc798e3)) (.fork (leaf 0x13625449883) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xdedb624c)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de3a4738e3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12d653278))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xc05792f0)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023e460881)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xfadee25c)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be35c6789f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11de34270))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c728e3)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b22844c889) (leaf 0x1478de))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xeadce252)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d239464869)) (.fork (leaf 0x19623445883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xcf597242)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622a453889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x105e04406)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x17a2ec568ab)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x115195) (leaf 0x1458da))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe45c1380)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ee39c63867)) (.fork (leaf 0x20220438841) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc758730c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x1005f93f0)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1da3a4728e3)) (.fork (leaf 0xfa1d432855) (leaf 0x125643484))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11b806)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17e2844f897) (leaf 0x14a864))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf25dd256)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19e27c4788b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc214426849) (leaf 0x124898)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762bc558a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x10c611266)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 6 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b634c4d85b)) (.fork (leaf 0xe21bc35867) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3545a895)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63cc59873)) (.fork (leaf 0x1aa2644a893) (leaf 0x148689288))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x12789e)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d239c63867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc3d802fe)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x4f01e)) (.fork (leaf 0x1c22844f821) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x12f82e)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xea1cc32855) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb355f2bc)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xee5d53a8)) (leaf 0x1de344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3946686d)) (.fork (leaf 0x19a2b44688b) (leaf 0x141852))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x123816)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x15a29416825)) (.fork (leaf 0x1d22e454889) (leaf 0x153876))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x109e0c264)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021c434851) (leaf 0x1378be))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de39c678c7)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13225c4a889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xe75c7250)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13224444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xcb58f240)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x12222408809)) (.fork (leaf 0x1ca2b452825) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1035ff260)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea39462865)) (.fork (leaf 0xfe1dc39867) (leaf 0x12964b276))) (.fork (.fork (leaf 0x102145) (leaf 0xbc5712e0)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12d82a)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14224446889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb615429843) (leaf 0xdbdb024a)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xea1942a845)) (.fork (leaf 0x17a2c45682d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10e615428)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23646b859)) (.fork (leaf 0xe21b43582d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16228448889) (leaf 0x143856))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xdc5b1360)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13c848))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbdd742e6)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xf7de825a)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61d439853) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1b235c6a8d3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b22644b889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x129822)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15226444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x121892)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x19222424809)) (.fork (leaf 0x15e2a4538a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x103e003fe)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f636c4d85b)) (.fork (leaf 0xfe1bc35867) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f636c5d89b)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xea15429815) (leaf 0xe2dbe37a)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de39c718a7)) (.fork (leaf 0x2022043e861) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11f80e)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x72064)) (.fork (leaf 0x1c629451883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xfedf63ea)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ce394718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x12363f272))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb4d62234)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x11219b) (leaf 0x149862))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12b8a6)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da3345686d)) (.fork (leaf 0x15e2444788b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd4da2246)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xee19c1b827)) (.fork (leaf 0x1762bc568ab) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10a60d418)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be3746d85b)) (.fork (leaf 0xfa1b43282d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2c4578a7) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16625c49883) (leaf 0x146685286))) (.fork (.fork (leaf 0x108153) (leaf 0xdfdb824c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1021f43a86d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x10c147) (leaf 0x11e80c)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x5)) (.fork (leaf 0x14227c4c821) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xfbdf025c)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb0d5a2b2)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17627c4d893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12a8a4)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15626c45883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622a452889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x107607262)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f63cc5d8b3)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe5dc4250)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14622c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x120810)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x101dfc260)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239471865)) (.fork (leaf 0xea1942a835) (leaf 0x126e46274))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf3de0258)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd8daa248)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10d613266)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1da1b435865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xea1cc2a853)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3cc59873)) (.fork (leaf 0x12e25449883) (leaf 0x145683286))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12689c)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e43a869) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbfd782ee)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023e478881)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x12e82c)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63cc6d8d3)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722844c889) (leaf 0x14785e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xea5cd252)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f23a472869)) (.fork (leaf 0x13623445883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xced96242)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15229c52889) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x105e04262)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13683c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1622bc568ab)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x111195) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe45c124e)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ce38c53867)) (.fork (leaf 0x20220438861) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc758723e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xffdf83ee)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21d42a835) (leaf 0x125643274))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb6d66234)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3ec798db)) (.fork (leaf 0x14227c4b88f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf1ddc256)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15e27c4788b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc214427811) (leaf 0x124818)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1622b41882d)) (.fork (leaf 0x1762b45588b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x1338b6)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 6 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x10616d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de33c5788f)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63cc69873)) (.fork (leaf 0x16a2644a893) (leaf 0x147e88288))) (.fork (.fork (leaf 0xba15429845) (leaf 0x12781e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021fc2f83f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc357f2fc)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x4e01c)) (.fork (leaf 0x1822844f821) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xfcdf23e2)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2023846f8a1)) (.fork (leaf 0xfa1d439835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb2d5e2ba)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xee5d5254)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2444688b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xd2d9e33a)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xda19416825)) (.fork (leaf 0x1d22c454889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x10960b414)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 17 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021c436869) (leaf 0x13783e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1be35c678c7)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x10d197) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe6dc638a)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d239c72869)) (.fork (leaf 0x18628c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcad8e240)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x102dfe3fa)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239452865)) (.fork (leaf 0xf21dc33837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xbbd702de)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be27c4d81f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf5de4258)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x2023c4688b1)) (.fork (leaf 0x1a224447889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x107151) (leaf 0xdb5af24a)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xda19426845)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10e615266)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23646a8c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x110619430))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1a22c448889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdcdb2362)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12be50278))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11d88a)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023fc60881)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xf8dea25a)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61cc29833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1722644a889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe95cb252)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1e23a472869)) (.fork (leaf 0x1922a444809) (leaf 0x140850))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xcdd94242)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xba1340e80d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1318b2)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c23746d8d5)) (.fork (leaf 0xde1ac3382f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1da394568a5)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xe35bf37c)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee39c71867)) (.fork (leaf 0x2022043c861) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc658523e)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x79072)) (.fork (leaf 0x1c629c51883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xff5f73ec)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d432855) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb5d64234)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2023e4748b9)) (.fork (leaf 0x1be2844f89b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf0dda256)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e23bc738af)) (.fork (leaf 0x19e27c4888f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd5da4246)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15e2b45582b) (leaf 0x1548f8))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x10ae0e41a)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 25 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x1358ba))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3345688d)) (.fork (leaf 0x1de2fc588af) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63cc718b3)) (.fork (leaf 0x16626c49883) (leaf 0x144858))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xe05b9370)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de3a473867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc2d7e23c)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x7)) (.fork (leaf 0x1c22844f891) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xfc5f13e0)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x116a2b)) (.fork (leaf 0xf21d439835) (leaf 0x139842))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb1d5c2b6)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17627c4d88b) (leaf 0x148860))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xed5d3254)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1962ac45883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xd1d9c244)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x14227c1081f)) (.fork (leaf 0x1d22a452889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 17 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 9 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3546685d)) (.fork (leaf 0x108a0f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da394668c5)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xe65c5388)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d239c728c9)) (.fork (leaf 0x14624c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc9d8c240)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1025fd3f8)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ca38c52865)) (.fork (leaf 0xf21dc39867) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xb9d6c236)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x13e26c4781f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf4de2258)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023c4778d1)) (.fork (leaf 0x14224447889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd9dac248)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1722d41c835)) (.fork (leaf 0x1622b45282d) (leaf 0x15687c))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10de14266)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1b43582d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c440871)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f63dc79873)) (.fork (leaf 0x16625449883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xdf5b724c)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1d239c718c7)) (.fork (leaf 0x102a03) (leaf 0x12de54278))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xc0d7a2f2)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023c460881)) (.fork (leaf 0x1822844f899) (leaf 0x14c868))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xfb5ef25c)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be35c6785f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3cc728e3)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b22e44c889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xeb5cf252)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d239454869)) (.fork (leaf 0x13623c45883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x122814)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xba1540e815)) (.fork (leaf 0x1722a453889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x106605262)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde1ac2782f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x17e2ec578ab)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13e2644b893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x128820)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee39c53867)) (.fork (leaf 0x20220430841) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc7d8830e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x130830)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d2394718c5)) (.fork (leaf 0xfa1d432835) (leaf 0x125e44274))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb7d68236)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1be2844f88f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12c828)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de39c678af)) (.fork (leaf 0x19e2bc4788b) (leaf 0x142854))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd7da8248)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x720dc1a833)) (.fork (leaf 0x1762bc5588b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x10ce12266)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 6 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f636c6585b)) (.fork (leaf 0xe21bc3584f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1be35c4f897)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e638c59873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148689510))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xe25bd24e)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d239c53867)) (.fork (leaf 0x2022043f879) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc4581300)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x5b036)) (.fork (leaf 0x14e29451883) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfe5f525e)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e639c728e3)) (.fork (leaf 0xea1cc32835) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x11a804)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xeedd63aa)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3945686d)) (.fork (leaf 0x19a2b44888d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x123896)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xea1941a825)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x109e0c416)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee39c6b8c7)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1422644b889) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe75c738c)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15224444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xcbd9031e)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1322240c809)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x150870))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1035ff3fc)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1dc39837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x105145) (leaf 0xbcd722e2)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12d8aa)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16224446889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdbdb035e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xde19c27847)) (.fork (leaf 0x17a2b45288d) (leaf 0x15787e))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x134838)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28f43bf44b390d221ac16244b18f161e1416944af86060bfc3f384ad92b2269a255c4df0f161d52254c4810891120e241899e89431fdc25044a7905a209c4d944a586ca0d34251c30906160b0a235c46b0fa612863fd82d2893f267c240808b03d9126e2e4886b0b5112663168a290c4d125606e80df0591124e4fb86728917253c49f844e88eb1e5c3cd82c488db267c0fb89e303e511ae3e7826d0fa5119e183839586020bf41614307855a0e52182c307060a0b0a230ce071c2d0ce619c8c62887b0ce4630443b8672317a21cc33918b910ce19c8c5a86370c6c5bd442186362de220ac31b16ed102e18d8b7487df0c6c5b9432f865e2db21f6c32f16d50fae1978b6887cb0cbc5b343e3865e2d9219ac335169d0f8619a8b4c87bf0cd45a543dd866a2d221d6c335168d0db61b68af487570db457943a786da2bc21d2c36d15dd0cc61988ad686770cec56343a386762b121a3c34715710cae1a38ab686472aa4191832b15350e861918a96873f266429c4399932a149a147c997051d09e64c9827884ef264c13b41139326044a047c997011d015e4cb8056807f264c01f42a7854e0fea1cac35d06990e3e3168a1b0c5500f64cd803d01650e262e3862a870f18c42da8608870716542cb89b286e31bb445b871c86c7034c4ce433998ae000462c433596860bac5a2432f96c22d8c094c129133d0ca65a889dd16a50c7e5be85e716fd0c6e5b782ef16e1002e57c800b06d60db4595831b15ce2bd4582800b165a2c2c58a431b963a2c6c56e89d515bd002e1b8838306da2bdc1b58ae906c62b6c19d8acd06720c7c194832f066a0c6c0058e151c262972005c00b14d50c6e18d8a78866b0cd4541432f865e2a42194c32915410c7e18f8ab086730ce455f438395f22c221b8cb0b16310c8e1918a8505be2a1a191c32315110db657582ed15d90dae198836315b10cc61b5836d06620cac1918aab155a2a9454c8a9b152a2a240c78a8686db0d1c55d436b86762b221b1c363068e0ce455e436386762b2a1a3cab300062ad219dcac105ca2b0a19cc31f06622aba18fc329063e2a7a194c32f06522a3a197c335065e2a0219ac3350672384c7088a5a8673002c5344335863629da198c31f06562a7218fc329063e2a32194c32f065229fa197c32f066238447078a588663002c533432f863629d2195c31f06462a2a18fc329063e29f2194c3290656383c7068a568657002c5324329863629ca191c31f14f60c8c1948e0b1c12294a194c00b14c10c8e18d8a6e863f0c7c1918e0d1c162952191c00b14c50c7e538831b932e29b2005c99314bd00260048a1500150c5e0048a1300150c560048a1100150bd60048a0f00150bce0048a0d0015001e00489f90015001600289c3000d0bbe00289c1000d0bb600289bf000d000e00289bd000d000600089bb00050bae00089b900050b9600089b700050b7e00089b500050b4e4cc8995135d0b264cb899313590b164ca899913550b0e4c9899713510ae6005899100110abe005898f00110aae005898d00110aa6005898b00110a86005898900110a7e005898700110a76005898500110a6e4be800a8533259c005429792c6002a14ac8fb00150a2e47c800a850723dc00542718e36001a137c719000d09b638a800684d71c4c00342698e1e001a132c70d000d098e36e800284bf1b6c001425d8daa002a12dc5dd000d095e2ed800684a71764003424b8bae001a124c5d3000d091e2e78006848b173400342438b96001a11dc5a7000508ae2d280028453168400142278b3e000a112c54f000d088e2a680068443152c003421f8a92001a10ec547000d086e2a280068433150c00342178a82001a10ac53f000d084e29e80068423145c001420b8a2a000a102c513000507ae288800283d3143c00141e78a1a000a0f0c50b000506e62838006836b140c00341b38a02001a0d8c4ff000d06be27d8006835b13e400341a789ee001a0d2c4f5000d068e26a8002833b133c001419b899a000a0ccc4cb0005063e26480028313001c2638004830f001c262800482ff001c261800482df001c260800482d7001c25f800482c7001c25e800482ab000c25d800082a7000c25c8000829b000c25b80008293000c25a8000828b000c25980008287000c2588000827f0024257800a82730024256800a826b0024255800a82670024254800a82630024253800a825f0024252800a825b0024251800a82570024250800a8223002424f800a8217125400441098926002207ec48b001103ee21e800881f310ec00440cd85420012058c29f000902b614e800481570a6c00240a585320012051c2970009028614a8004813f097c000409d84ba000204dc25b0001026612b8008812f04c40024095825a0012049c0fd0001021e07d800080f7029400240778146001203ac0a1000901c604f800480df026c002406d81320012034c0970009019e04a800480cb024c002406380de0002030c06d0001017e034800480bb019c002405b80c60012026c061000900ae02d8004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x266a059c0b3133502d605a899a817302e44cd402d85be00b2151c005054510fe17a843e80d7000c03543f987f226921f9c3f313490fde1fb89a487eb0fd44d245a985d616a20f8c1f1133d07ce0f9899e83df07bc4cf4259800e09620fac1f5133d0fee1fd89a4908b0c5c4bd483f924a269a41dc929134d20e60048982905b24844d346b18d622682414c92b134d209e49389a69023248c4d340d181a22672406c44b134d161e2c3899c900b0b9428c458b8b1626722c0c581133916262c4899c8b07160c4ce46b38d6626822c2c58513391ab635689a090031aa44d043df801212721e9c3cd07a626c21d3c8db08ca22021a3c3df074e2ce459d8b31165e2c2c4cd80e516362c845878af9068d0e9e1d38b0b161e2be41a345a39a2e168c68c47e593421aac51786ae85770ad415d82c28fbf0da4415834e8c731c2425c44d392ee0d2a02fcbaf0c722ec2026c05f009a134a06ac0d51339136616f872309de13621c4c63107111f2e24c82450c6a0b4a3e4c809101e26ca3e2c3f913491b5636a8aa68d4b1a946ed47c18d4a37621d3c3a7164d1a8e3518ad28d2f1a5c57047bf8de220dc3e747bb83aa277c0ec47b986d21ede37887d685cf331c1738cc88d1f0b94180868e8ed3345c3fe8d188ecb0e541b083528ec31b2c272862c831b191c0c682d3000a0b223a4cc3d06d630ea3a3cc0f17d62fca39bccc70f1a3322397c0b313351c6e4ad895905120efa38cc6cb0d511c5e2ad86a88e2b1aec3554713824e0ef2388c4a308a51c3e4cf81f50d320ef403485f88e1b109c1f8467f896219fc16946f5926e24cc4d943f187f228041f846e38ff21fd44d946df8f321e7436ec4a9134d1b6e4cd80bb138e02da36cc99f03f607d2367c42f027a0ff229fc4dd0ea10dae36789a0866b14fc4d343318b7a172a197c2df09b10ca61de83b7014a1c2c147431b8f461e7c162400b86521b6418d832f06762d7c19a800b15f20cc45808b0b1625002e585836b162a2ca40058b408db30c7c5c4432997362e6436c832917151b6619d8b5b07da10841f0c31f170d0cee1f086d9074e2ca419d836b162d1b6659f83a7164a2c6c58e8b3d1662275c59743a786762c2c589434786462bf219dc32306622c0a191c3a70db21b6c19d83470daa0c8a36dc6a315a91b6634b8ae28dab2a8c2798aa48da331240038c4a8d93320c0028c848d8732443928c928d831b044ce8d4b06fe3532360cd4b10a63532353cdab11be36b2352cdd708ca37521d5cdf7062e37e21b6cdff001238021b5c331160e0db434b836b15cd0cc61d586a50d460cc2352c69715c91a8e567899b010a2b4234fcc750e1631da34cc1ed133d1a5e56e808d15bd1a4e6608cd519ae331c6648cbb140e32ca347c07d00e51a3637787d684d7171c314426584d6099443f4687816602dc02d80e9059119fe37587588cfb20d441989b28cf7363c1e88d908cf3189c12281b905a519de3e68a470fa919ae4428a39110d0bde4ce82190446160a122c623048a189a178c2f705e20b222ecc99f023e1762334c9a71242291c49441f783ee267a153c9a5084a0a9a327c6cb0b01119649e8465134d192e0c88193058518be49c885f12551876200840d136118664d2841102820fca30ac495059200e405e460f824a07b22fec19300e517ee0fe8191020207622fcc3c707920b222fbc403081e26c22fac853133917ce378882b0f4224e43e745dd8fa628e43ea45db933a161410a85808a9f1fc42a787e68bb307f40fa409583da07cc04a85d783fe0b222eac0830165174e6c788bb1b211746406881105a5173e169851d09421f522e6c6411365172e0e989cd03ad17064d283f9140a0fca2dfc6510c9e26ca263c7b9098d169e4d085e90cbe1aaa2d2c7270589168e402880105a516862db888a805f00bc4cd459f976a2f2a2cbcbff040630022cac6eb05a515f63f88a1f0fd5035e06b899c8af326842f186b284532694212855883d307a411482c48ae31c2447784d08adf26942b6c4270ab115ae2f485b10b51159e1f889a48ab30fc44d245559b7e0bd46e045518b620b122a7c21909a9148638489590a4103664ce824d01b1153606c899c8a970b4c37587d681a726744e980d28a932494519892a8a6f0d3c504834a811b023429b899c8a8f33ac67f45459aae0bcc6ac45419bc215022a1ca0b089d140e2818dea8a83140c6f444c18bc21724260453f88a227c4224453d8b0e28642c445398c0a0924301452d93fa1bd413c45278b6e0b4a290c4fd0fcd146e37d87ee8a2f194c2d4444d88c6113228ac7010fdd144e4d38481099514462f186c50c6618aa287c6330c6e26ca286cd8f07963642285c8f507e1141e3c08a1b0efd14163a88a410e9d140e6f283151bcd1406330865f058913f63d984fc89ff1ab451986b289fb1ec416244fb8f0e1e244d944f98c0628ac30044f792a2255c4d944f58e021dda265c9a7032a132a26bc7ef14921fa226ac27105a5134e093842702e513463bc8a410eed133e37889391101133651385b1058a1c7c37387508997117c22744c98be617ec1c744c78f6e0b12246c31509190236046899e898b0b4c25886fb0efd130e26f86350c151306175865b0b5e16a225fc127076d046e4cf811b03ed12f6325864f094112ee2e48622897325643cc87e6896f178424d44b58ef6) (ReplayFast.packedGroup 6 0x258a4e1c5b9119e21fa4e0c6bb0bc61ad24dfc08d018216022b6c13d0ad903de33089b5135e140207ac0f701ea26c2357c801145a1aba4dec1a1033e258a2f7c5ef0bda0b124ddc5f107e526e60a082c2936f23a431b862684d31ddc3bd82690cf126d62f585e9058926be26e832e935b00c42ea49ab8586192c4cb49a986d602342c049a3820626660918848932f040c09b8848932b1bc44ad49919112221c37685b905a5263e43088630589263637388569317101c4c0498390c2260a4c4c2c30c9603fa4c3c8b711720b4a297c52f0a312616156896693071ba4370498187e627a41fd45d5933608c42ea497f847a093c4d846c78d8e1ae427f497d835606a4161497b934e117c0cf880c92f3266c1188079016525c61b5880082430484424417582ea05e4164496b88ba114a4b4c07910b9259e019814f005925962a9880492c70af415f82c292c3219443382c492bf21944aec70110ad256e41587ce92ab26842f186bb0d61254e20382a691cb266c05d89cf016923060408852917b35c46c0443b9aca350c21d48b59a3a34ba456c5291a19228e6798d0c914333cc683489f999a338a44cc3a5196d224e6518cb68da3328c65e46c38da21b0a448cc051835223e6028c20911b0fbc5f7474997b22fba38acbd917e90f8e1f18bca831b06345d346c9971e2e9a354c18d17411a9e5c78ba08d3f15ac45e8d308ad714ac45a8d1e8a5714a44568d088a5314a44518cf48a5310cc4508ce488670fac3a48cce87d70e943648cb8874b14a41d283eb086631b2294c69f19490e9628b83a5113e30ca28bc49111323072248c48f1126301a247c3ef11222fc21f7c3ef111e2f6a1f7c3e3111a2f321f1c31f07de2eda18fc18d07c62e8a0c6c3ad063e2e420a8c9a102a21c520c5c63f03160632244c9a10bde1b2c2ab86a888c317b443182eb0b9216cc28b443785d6219c32f856a87d32584295425592f214a208ac2550229024612a809085f710dc17d427f891209fa1d0c49107d109f6247827c8083123c020432386462c841d086a7166d0eb619183ad08c22c8a352c8c10d4915562aa88e4929f2304472494b9b1a36724a2cd8b1b3925066c68d9a927b362c6cd49379ad635f2499cd6b1af524be69d86969257344c69549299a2a34a2493cd131a5124966758d00924333b467f491799863362488ccc519b1241e6628cda91ff10e46574339984e0ce247ecc29067123ee5fd8c1091f32ff460948f797a62f92005c00b178523c60058bc0864723c41918afe91e32bec588436d9bde0db2210cded06d90fb66f78df287c337b46f9433b86762eaa1d1c33b1751002e19d800b17590d1e1d18b92867723c41f0842107da0d1c19d8b5c91e30e8c5cb48eb87462e521b6cdf106d9140e6f185028d4b374c35248e59ba21a923e0cdcf0f8123666e687c08aab36a42aa48c19b4e155236acda50da91b066d186d48d47368435146979a921a5a21ecd47087915166a285450d8235422a2c5451ab922f668d88b59a0a22b667888a399c222866658749996a1b2634f8ca0887331cc21c441598e21052205cc6f08151b0e63583ea8d3f10cc36186c918d21a7c63c46c98d92321a361c6c319290ce661c833887cb30dc1f243dd986a0f72368cc31074910ce44f84330da230bc3a48c3e8da31b44626489f98322266601889397da22465eb888f979222365d983ef973e0f8e18f8b8c875b2cd41d0431f8d4e0c7c1f783e316aa2ccc1d6431f863e2e02353cb1f08c32bec586432b952a0caa1d5ca9306550db6230836d075637f21b6c36d1c09118623086a7075637ea353c36d1c0515562aa8dbd0d4e36ca2aac5551b8d1b5636a8dbb0d4e36c236ac5551b891a8e3518db90d4e36ba351c5551b851a5e34b86c11aa91a5e2a28d60887b10f43608d52887b15146af443b88761b046a7443b8a8a356a21cc43908761a7c640443b8d92323a21cc6c31939105620a84390d3e31fa21cc6c9191910563618c9a8817102c20a869f18f910563648c8a88171b0c64c43eb87d6102c34f8c7a88171b2464443eb8d86325a19cc33907d61d2462343eb8da231521f2c43d07ca1d2462243e58da2314a1eec43b07ba1d2462143dd8da231421d2c439074a1d2462043a58da2313a1d1c3a3082a0d1c5ac83ea87470c7c5c243a18742102c1f283dd16ad0e8618f8b8286570e9434b86a307460cac1d086d4910b36d42148db68b9b1fe43fa85cd0941025604a899e8bfb0b9404585fc81ff0bac0a5812101fd1b86000872b0e061b823dcc3610f71204e1b089390f711466172851d0a3117d6403868c84d718c4135407385ca01e4039437f90260dfc2fa481390260d4243ec2e5011601ca38bc9a112ee1c5a42ec2e50bf918be31789a6896f25644ad84bf133d07b64cf83af076207b21b8c00506e112a64d3893b10ca248a24dc2eb0935127617584b6885712a44d343f187e22692004c42b00120de424e408f80c60234047444f889e269a069c0d301ad130643584c089ff13fc4d040a785da029a42dc44f134d216622489a688a311444d346d7800e1b5a42bc0010dc1215617a88fc8e3b0c544b44497800a1c7218bc317092d214e05b899a8d5f1abc4d046ab8d5626821cfc08d073d098600082608a13000c28442f385e62172424c2eb01fd0e1617983848bbf0bbc2ef40bb8176))) (q (ReplayFast.packedGroup 6 0x2a2e2028a8a8a7b14f44ce462f92b218ba596c3d7136117962f284d896571ff42464b2995c635da46bc6bd11ae2112593c0830be52c965518987024a27fa591c427076d2c8621383bc963f157c2ae82c49633020c042895a9333052c4cc4b0f9342157c5874b178b7a21fa58ac8410fcd2c3e0a48143161e2682025c04b01a52c4e49c885f144d0216042899a96232a8c00182c8961f1aec4da86aa944f220c5138888961b00e44e648578e0a215a584c8410ae11c1e382870693a7267c0fa89d303e12c1e081823103a12c16393898c8e0f1c1c1db47e59342195c35d87e4960708dc0e84b01849a267a57fc7050e0e0efa54fc2c512c22a7a57ec5e30c112bee42f8959125929b62ad8a6d1335019e1b1806701a127c639b8cd086070d841818a0284df1d644f8826f05a5025e0e8809703a92bde278858495eb038407189b08233040408c884893831b2c4e0444b934e11742254af3934e118c42d8451033e0c121d6c323075a2a8458d4af188be2a3a577c395142917ae2ab85eb09da26ba576c36b03e92bae17782d28127024c1db4ae992c22632504c8e90f1229921d5c3ab1b12252c5608a0894bf0eac50446a587561a92497ca5f125d10ee6b18a5f08751a8e1d586a28a8b297c2a248eb910a23aa361ca5d0d850e964428a5d06560e9465e440b94ba102a248c88506561244610441594ba105247fca5d11fd0e8e44283a2868f22141a3418d865622140c6433b910a0cea294c32b14ba22142948d0687d7221452e832b07d52266195888514ba2262446c88506562232247c8850656123a295c32b14ba221429544338656221452e843319c51aa619588850d51145e442832b0a2d2b9e19588850922306a1f1c88506560f8a18fc88506560c7a1d6c88506560eb2191c88506560c8a1f7c88506560fbc5fa48f7801623da456c88514ba0cac456494f8756253a2aac3ab0aa91b561d586d48d830eac36049379ac624da499cd63126510f652f843c8d2f297c69e869695cb358c6b34ae39ac635a2570c99b06b6214a56fc48508460df412883de95bb266c06f803701752b6e09288488e331c644d04ad993360d9453d4ad7824e07d256ac2c50f4e1b943e74ad38b2e3032170c2e1070a26c24e2c0b9138a214a381c70314d11f4e3e88a350fa51e9e3d287a705892a4e49c8a9295a3182c5138604959f2694217814f0ab12b364cd8365006602ca565c4f111de1dda107cbff041e3002146c28d0fe12b262de85bb03b12b1e07580e90c3918b6365862c958b217c4c3888695870b4c37c854e91e3258447882c49583365c6cc85d31afe360a55fc6ef05a52af66c78aa31b210b8e1958885063e017c2cf42e185c20b8c4d84abb8e5a2ae64208824956f020c04287ce939b266c05a89cd01712ad64d28411027a0fda559c07f03fe0762558c2e71976327c6534aaf8e3e1c8c1624aa98106266a478c9390dd22202005c88511e22abc5ce8aad1552002a557c3a300152ab60be8b8a910b2d442de8b52875722144d2432b865613841d54aab9bea0db2554c34706752a9e21283fc954b10941db431d864e0c740594047808e00bc0164aa3919e23341694aa1966203945974a9f8dce220254ec1e703320b1254dc051153300c401641ad835a06d42c145878b0e069c2c04045805e011401648b18e1222c254bc8db0b7613e22c8c28904c100d601a802c88ab1154229458f8b22163c4d94a9588120fca509c4b114260b4a52ac4b114a92a4e42f883e94a7294c3ac4a9188521dea471c78b11c52a3e2408452951b18c42da8387142e182a545c3ff1361088610b82210b052a2631882d2944b1f9c51287f104320b4a543c21b0426160a542cd831b250c8e585832287270e4c1de4a8389c202ca0c0c18101de0962540c4b10ea529fe6538cba94fb363c4678d9094f7214c02d80b282fb2ebc0be8bb083bb07744ffc3b913fe0ef253cc7fb0a661fb253bcd731b0529d603f85f884f71bcc4c9827a841b01fc10687ba94e72ebc3238bb094e3043c0e84a6f88be114a536c0df1339174668b85d11a3129ae3eb821f0f9d29a6372885694cf02240534a658ef628ec3be4a6389ce1dea471c4df11c61d4a530cbaf0c7e2ec252fcd3f106e350252ecc650de6319a2b1c3c50ac5296e3f882190fcd2966378888a8b5716ac2d44a578dd61d6413787d694ab0b4c33f86eb14a7285c3ab4a4789e22672312c6310c5a18942f3850a8a4b14940594a4196622cbc51fc0ed01e60b2251ec5a9058928e616984a10df61fca515cd0f1a4928a621283fa944b1bec3f8826f0f01287e25882d30df61e0250ac3610699284e37687548363180c0d886089423236c2554a0f944a1812506cd771b0e365a505c37b069528264a786c10a0623641f085410841158e1e189b085ab0b5416c834a87d30fa42b14a0581ca1b5a501c35114060d32500cbdd17e526064c089a48ea71d4c51a875493fb13c42b849fb8902267a4fcc5230fb127de26e82c493e7128416986fb0fe1092e440824b1111162e2c58a1f0b0927c63a881b30eb1152e23584a10a46152a4f4c4a105a61bac3ea45c1934a10242e049e788c620324f0c6f1129a1f3a4efc5351009277620f83ff07f5276e37885bb074d26464c3899093af25343df49d58d7615e24e7c1f113c207ca197c2c50bde0cba4e3c1ab0352) (q (ReplayFast.packedGroup 6 0x2c5e98be6915b2f1c5e28af915c622b2281cbf90a0515065fc854097a32f1c6734bcf978a2f424facbc5179d11465e38ce8808718dc42a402d808600b2219c9a708a227d44064105820a2122073c23f01ce2d721f5cbc5178e2be41f5889f182e10ca617c59717d126a65cd82ed154517664cf811f133e07f42ec89a903e130b65e089d4985716cc5b04c2989e2176c134488f911e0f72613c1290c4530864d3893b16b12dc64138a4f16e1307626f82d298371bc45de4c19934e1e845ad4c17940e32ca5fccddd165a377a5e3ccdd0f3a337a3a3cbf90e8d04860828120978b2f140cb8bc698272694208898095a7267c5f58bf715a5065e0cb899e9823213c1a54c0f8bae1eea603cb291b0d22de395872d0589129e25387d686df22dc44442cf86de0b3a4dcc147137130164498c0391221b0a167c039059d2ff645b8a2697f72f542cb8bdd167d2fd61188ab297e328cc4d04bef96622cbc2ce859b13652fb61bd834e86a70dec1a94be595f2267458e8aa1063d2f6e186834a97b3041c07f4bd78bae07da1d6caf907592f365ef8bf317312f2e278884d0f052f265728cbe88bb1b344d9444b88ba112c4fa845097872bd4069453b86c20d4212ac39904aa14ea5e0c6530caa0b125dfc34f069620dc3da87d6977b20ac3eb4bb788220fd22c2caf501ea16125dac08501061f425d9c4a10fb61f8c2c34bad8b7a043c4404a5d8296053c251488586ea0d6c1a7456b828e0504251454587ba302460f42f1998e0bc4664432b95c615144428a5d065615ac69a43dd95c60f7221ccae308711b0e57186c287cb2b8c1f248fd95c623f219ccae306710fae57183ea91332b8c44c443395c610ca5d5c93f0f9d2a462128a909753013c0164ba7824e0f025d1c9a7127e1e6441f4a0d856e10bc2b34921994e3304349890719d2248467d89271a1e2d34692893d16aa283452f4ba1934e25dc3d5882c8cff12c433f84df0ea52e7e23981d097370f641ed82c8969f13a45a7462b8b8e18ec315424589e21b2c1224791998e1e446644b998b2e3022588c3db1621095e0d882570c112e5e3fd82130fdd2e5622d831697271cb427787768f871f1c3e188809723005c00884a2971f1fec10987ec971b24e457d4b89934a28a44f2822896f7182c50bca170c1127a60b7818713d1126e24d8b7b0b512e1e53c89f2970b1ae435f89b28ebf13a431a86268cf31d7c33c4b8396ea0cc2132c4a105a62a8c3778265092d2c461ec8b10970301fc05e4b7f884a0f025bec5350b01299e03f8a6696f704a45524b79824e2c8a5bbc12913a52dd610081fb1361272e04489ca8a3314c428c46b7933e07f408f89d28cbb1adc36286b08cb7196c32e82c49697266c06e8b4a886b10d425f4b738f8e20125b8c9a70f6a20b2571cc2d046e30aa19dcae3067627b45d2433b86762ef24f6cbaf176227b45ce4b6f85fe28525b6c5bb0de22dae43f8a4d1101164e2c9859905a502660e8809903a52a6e0c88ada9487020c118865983a2073e4f781ce850b0a1413044498cae19644cf89a709020bfc22444bf890212fa3f4c147153505de4cd836f00761cba053c5530aae0b12038c17b02ee26c2037c7e714861fa2032c06f00e201940534b6995822d9e3b48d2096cb18c42db860896c7128416986ff0fe12afe49c8987158a2c4c2db8abe93a3075c4e881d891f323e45f58bf696c324ec440493790561e84412493388ca24e459a492f925e24da34bc697126d102e34b893287bb0f7420543a387462ef2571c33b177d24de57189368d3f2b8c6bc443b8a8a347469a44398876297419588850d3d105620a8a5d087232c25afc41519592b9620a8caa8a8b1514572443d9a7210f2596c487133d08de11b899a8b7305ac2dc4ae982a62ba256bc99f090e2b5a47ac8f507f51c0e38f87028adb15b44d249d593aa26824afc7b112bd2bae32a851f12c9268e09b89a28d8f1b1c4d04923934e24e442f892292cf0ac44b3498b934a0ab44c5499389021c4a15ac2b50b2104ee027813a85e31e3c178879115d5179626e85e49307363c6c8867b16591abe35789a08bd3194c2d785e90b511e7e3cf898292a7254c4d2452d8a5a09ea1ccc085073109de379827684eb1bcc4c982748d9323ac36448c19182266a5aec99d011203525adc93f104d2d6632b881096af24e44d34a93934e1e644ac8a9296ab34dc21e4b5389e2188a5a8c99b006602e2441c799134d16e64c385b911052d3e31a86288b57170c2d549c986f60d5206bc99d01aa272406b4b4d925e24ca09dc13b1531272e4ce80d513961532032c06500d207525a5c99b00fe1b6a13cc6f304f12d266908ac195ca34cc2a249cf918e364203ac9cf133d01c6038807b03a901be037807503a92a2631a8a8884af095c1694a678042007c00c85d714cd2aae010801f1482266a4a5cd6d1ae636244a5894f0a062aac2a088d915821b025a3ccc70f1a3322503ccc7140e332245ac8b508752d1639c8c9e8b4b1ca42d24b43933a211c2c04b418792047c4ff49c5938a266a075c56301d603c42fc4b3f97e6302259ec4730106076a1d6c99b16160eb2506cae31419299e24a8a668baf07f42eb4b3b85fe118c2294b39876e02941de49ad93360d844d6899a966f16dc4404b35934e12040ca844e8f5b1ea43d682c49667038407183d30929) (ReplayFast.packedGroup 6 0x32cc39b8c4498970d941a64b4386b60ddc1a84a4786b6158a4a5cd6d1776343c4958b4d12950d761ca835c91fb128432286e285670acc47e4a3b857a0fca35eca47168511be4b686bd0d610fb62378c4a86db0fb41b647ed8fda28ec3f54cfd832e195c42c4cdd8962337267dc72507e5337e0ca82bf19be258a3abc78b14ca06943ab4cf5832a2cea4fec84d13f933ce4a68c3a95971c244268aca99e32bd447243dd97d60f72676c4f10bb533ae36585ed0bde029c5be4c3b8a4630ea17bc2f7150e1f4a674ca6b04de1f5a28ec7fb0a3a1f4a2e7c7850b9d339e690843c99cb2344459888899c70ab46094ce196be32fa66fc4a3192d21f60d5887c99bb13a43be49f98ff627e266dc4b1143e13a45324cd984a60b4a51ec5ef147932d622d8cb4960b263c58282c489072564241844c988721846214bc782822f1a669c1ab085533462af855d163e263c667c6e910ad2d2e2ad8b4b133907e609481f8884316b42d443e187c21082666c9770e5a1cac2484ccb834e0b4a31ecb310b262cba31dc63b0c7a26ca664c3af10b1331e19186a6998b32fc661ccd5177532f617f835d86ba0d3265cc4a30db9113617f844c996f00ec1b280b2996b115c57a40f5966203d45974c4788ee311a4ebcd6d1179239605d80b511ca02144eb4cb19a223492657ca65034a1d4a656c67d05e532ae368873718f1329622f8b348387267c2408195166a070c4e94c2f8aba31ca247cbd5091e300c6178ae699470d843df4a1d88c62cd23eaca1d0fa932863fd87ee8317062c5d74c259b1e2c446c8463f975e18fc5d8494b99ee252a492c4e50c4d23f61848590882b23f420a43398672105247fc8fd11fd140e19c88fe87db140c1f643e18a060f82228c45112492f3e2288cfc9777114467d43a387462f3a19dc33b179d0f9661283e493eb2eec4fa4bbf8a6e2efa63dc82b109e20dc1a840b7846e02da624c19118f525763cb895c979b31244d34b7196e2269a4f4c18913d128a651489a495d3104446e86f10a09283650689a48b7305fc2dc45e182922ba22d5c5e10b5517ae39185ea822716f4089428f8e160a3a448cbcd133d1b0e44886c2993b0d844eb4c9b933a21342788bcb048a176c2584c9985fe14ea62ac0d118a931ce4158ab88483267457a82411361308e4ce8af501a9307e6118c1f07ca31ca025c99d01be012a315c6c50c55325e03c887c826f2cc459781371481325617f83611405324e22f880c992334946818d0e991f022c068407d80fa17f2573cae70d85252e6928d0b129501a634c806903e9048609084a293b32dd44ec488f9812223a073c0e713392f365f58bcc991b340c68546ff8942261c37f82d2892314045c643dd89220f72645c361072a280a626c78b09d21e0a538cc4d13d120e622f8a708da71b4c41c459f8b3e1c52644c841172522464468597112117362e6849898ef164c4e646ff8dfe1bbc24b4bd199a62f4222ccb31165e31dc5204413882611641b38239062d321e57a8362990b24fc4d347918f221b0a09bc0050b25048609b812097332e644cf4c838d3e361a3c8c7c111211e3e6638cc90f221e3a4f8c9f117a1320665d8c7881df03bc07546d9933e08f436c4c7f98460f9263ecd8f173636422ecc6b70bb12ee65dc89f498f7040c56d494b96aa34845948ac11295062e0c58bb098f333445e84c7785de164a63ac19f03420b0a639cae507ba2482638c4e100761d424f7c9ef03dd27660e989d903a931be2cf8bde980b1b2c5a947c18b3e1d222a0c7c10a81227e602889e98db32a465d4c27984e07c2635cd0b18d333445e88cf68c8f24e43234c679a162d22632c9391259318e60f83dc98c3167c5ef8bf2972b08cc5ca45178a2e1b0a62fc4a1143e0b4c2588a3b0dd6125a53ac9cd133600dc53a89c498bb1bc449c8a6a98b7363c4d48d9098b318c42db860692cf013c4b34c578aa614ba120c24106c504860d4812098ab0dac4004373846a0dcc5ca4c53858a2bae29a8aea98a322641f5889f189f0b9c64f4c4d943a152a625c367062d312623c8c4788ae216a622c893113d310e3728856988313743014c3f834a18a261ec84f0fbd30ee3fd87d298731bbc4454b59934e24fc5ac444b934e0bfc2254c378a561da445a4c3581120b22619c10710912e1e4268b8698630e2416984e50f951f3637887cc97cf2e745f3435986ee0d641a74bf996ea274a0fbc97f16ea07da5f3c6a917cd173e2e782c492bb1ba44ae4b8d8f322e325f3c05f0b3d20e6428883897a707ec0fb46478de21f3a1b7c6ef06dd18fe31f864705a52f1e0818a9a978b1ba44af4af9890e120441449e7908620920d3c1a7036a189a22ac9a705fe279a017c47908a900b6017802c95c7226444f478f8f1e0b4a46cc8d90a81015e279805692432f1c5fc892086572f1c5e28af9065510e65e38af9178a10e24a5cbf912950eae5fc83aa85c72f1457c82e294bf2fe452f489f978e227a1d2cbc515f22b8c1d2449195f22f142484925978e24922a3cbc70a8d063657c818c8a532f1c57c8bc515c614a244ccaf9178a2262446caf9178a2232247caf9178a123a295cbc7178a2be4571852a8d532be4354451795f22f1428b4ae795f22f1457343e395f22f141f1431f95f20c7a191caf90645167e5e2859e87df2f1457c83ee91ef2f1447b400b978a)))) (q (q (ReplayFast.packedGroup 6 0x267c1a3833b0d762f541d6831a8c5f0a1c16445ff885e0adc2ff8a5d0ab117fe19a8481133d16fe2c88cd30ca1149e4c3888706de149a017c2b7005d162646d85bb099d161646d8b6c8b07269c32b893f14a101962eb8065059114fe2eb85ca8837256433443d193be213438485350f8e1fca1cdc19117b10c862c48a210b050c46161864b17b10b8646d85b110ce133a017c5e3005d03c62eb80f116e90a360938b20847b1c2c037413592ee2fb2096c23d17a5046e09f8131025a04d44d389390f3210bc5968af9051a25841fd87fd09da0b84563858501e20b241b5811a81fb1034200861d05022dd407e833110fd07de093847b165a01bc1fd808d081a10040fb409d906a0272153c9ff0db2158a148c127144e2be44ff86d905030f5c1e889b0805f00bc16382a684fb156c421827c84ff1fd425084df0b7d09f62d2893684f7269c32b8b5a839f0a4413d41818bd621a4280411583020b22085c1cf160504264d387990c5d02b605680a11a9502ae46d84df09ba17fc162887f0a5e2a8a017c02f133502764b68935108900be4cf809d005e10bc08a409d933e00bc4d38799085e09fc4cf802f134e1e64217810900aa09345058bed06f602ac04e832104f609f4188830f0116036c24a82ef134e1bcc6a18799148a24e408587b884ff267402a824d14160dec05580d1013a0c8413d808b1a6d0456379882b1a8609e44d389770f3224e40938559022a197c33085010b4a25844c68af90e0d09e6394853e822b269c3cc89391022209c4b084b705ca026c328410b89be1282084cd4d085e350c085899f005e269c2ac83fb027a052c1cd81970cae19843e184b7090e256404d80a1190e09e40938079050209fc4ff8115083603e408484168f8700bc4d389390f3220a42f58960873710bc56783fb005e269c49c87991022248c4138d1510ca219c25b8487046e029c093809b014225c44ff8c870c962b5c00480f900f222142eb811316e909d64d88b75045a0752089c36714f5042e017899f16360c8c475833b193e10bc2ac83fb182a04f45c58d2b17c6042c60a8c9f16360c8c475833b085e156409e8b8b1a562f8c1fd8beb15a631fc572839b109e00bc4d3842f159e267c08982d7096d044e4d38bf1152635fc49c8d6d182a327c19188eb0676002c2ac813d171634ac5f188f90a06052c6a1897312da34b43cc87691a06372453c883f10ca219c05386c7036a31043d18aef19dd042e1a5809d06420d3c5f58ad318fe2b941cd89a707f6042c6778c15193e23ac19d800b0ab204f45c58d2b17c623e42818d4312e625b45f88d2d0f321da46818dc91ada09d459d8a9312721ee43df827f121a35fc3e1841b0b76105c33d87a2821304240894d4d885e35326a7c485049e002259dc10b134e1e6413a89390f7209fc41f841b10ca219c20b80a705ea2cea6a6c3fb0735310635d85bb1882314a0dacd8f1b222af4465887109be06d43034d4b824e0eea69bcd37061d1e4e3c9874e9a931e544fc4d4786ca0d526a2c70b08692a166bf850d15091c7638e89b29a8723741fd47d58a9612843ea4c5388ea314a328c14f0ca1350646e83f69a7f0b74390878d14a5193632686e281f703ec1ea82409a7b267c1268d349347067c4d14d3b81c60e12360cd9f0d81046e2eb811a8b7f16fc30249cf939e363a01fc4e1007d06860d08072960b157c2ae8b0494170adc505427784ee0a4613e8290983f0de41a74a458fbe1412017c2b7005e0c2c1848c8680cb01fc032402f805e267c0ca842a8f47367c2ac8921027a1e8c63141e9910207a43e747a397f62e2c695431b9a562f845698bfb183d059e52287a30636169429f411391b6059c20b8235012e044c0e841678462059c0e84bb7827a2eda69cc237016534de13e83109a6b267c24081270d3134ce2508d318b6e21fa5e0c6bb17821aaa697c195133d2cfe5ee8b3f18c51b3e20886ce86e710341b94d2b8d92017c5dc4d298966215a619c14b033e048c6194cad8e161f9a055c0a101560b724e5c99d01ba272a46fc8df07f5047608e83c913fd14b60fe852c991f179c2ac4c87885e2b3c3288558988726740a7814b191e0b0a017c02f13352bee1bd834a930b05fc0c485b704ae21fa328c14b058514b608685ca80a7014c4c2402f933e0adc217802f14ba1562017c02f11b6194415b87990de610bc2ac83fb027a0b1c57d8195132610d454780ad01f2026c22d8cad0a592bee46d8939105625dc57d86610cbe16943a88c4309ba1242017c2b7085e00bc52e8558805f065432882b7085e29bc017847f07f610141ff8c8712ee156c4218721126d321e4ce824d06f601546434651856e10bc3288a5d0ab11946328899e96771b1c3714651832a0adc1a5884f0f3210bc2408127151e2cec537845b11b628a42b682c70ca2264c5528b3901f2026c13b8cad882e09fc20d4651824e1bcc4ac8b131176227445c8b7f0972153c050808d0006175c03a41b58ca216fc0da81b90dc632b268fc6570d76345268ecb630b43261c2d0486990d21c0a528c82714a2204268dc99d01ba2d7268ac6ab14421ac2604cc0907c9344e1138880998b2b946624d0d909e01ba682c3ad1a09342601d8365016930664d38977183110a621489a49a0f266c5858be499ab33542284d058d922ee2680c6f10ea11d6e378875a99ff) (q (ReplayFast.packedGroup 6 0x26745678559190e31d452e8c97133d06ae01782b3085e1e5441580ab0ab6210c4128559190e1c9c6978a5d05ca0b1417086dd133d011e46d86f1015610bc02389a712721e6404e81ab06f6282c5f687df191e15b40da895710522dc4432850109ba14120d5c047133e165c6818c9f182a269c0558beb16360c8c475833b001623ec28181ab133a267c0848d7f1b921da46968d6d085e323c68f8d9f159e15642b68bd502962e2c5f083951a5633bc5698bfb18fe318c5728ca712421a4c6608d8f1b22241c1ec83db0a8e29044a58cab18061d2458582e2813b1afc04e41ab805e0ad44d3879905c2236c2178acf0ab2321c0a582e515de280c1b4881318ba2abc1374047885e011c5058a5d0ab1011e217804714ba1562023c047133e06544ce80ab0356065436f41ab885606045c64047885e267c6a78993032a1204093804714162fb44e98a5d110a0d9c1fe80f916e9011e4cf81950dbe011c01785e30156267414882e11226247c43280a712e208a40d58a5d18210a464cf8195085e10ac52e8558808f236c37880ab085e011c49c84cf0f32289c2de85bb133e353c21a8993032a120407f828707b62214148845b046a2a3c388859b00c9011e01782b3133e236c378842f1266353c59a8993032a2204513845b13b610ac2de8a5d06162624023888517360a041168ab28b3729740234591972e1fec2ee44d38d7616ec304431b8b6e22e4335416782ce33a2173c79512861fe460d427f90c2333a120c6f11632066e16582cd0e5d02ae055899a826b0eb4695410b846e042a055c4d3134e28cc0558a9282272cc42cd8b2e8157134c4d382b7085e156409e819b07f617fc64787b512ee28cc4b9896d015626741bd8bed110a0d9c09a8903036a0ffc4cf899d06f601542178112836b0d9440986f10ff21fd40da86b9170a1e4c4628d30836b1fe4378827e826b0adc4ce8bed06ca22141bd842f0ab20fec64789a70f6a04d41b3899d06f6015421783ff0226267a09ac591099e24e437886b90b6e1e4a089cd4f049a090462183c5013e352a055c4d3134e0adc2178559027a2e2c0558365026a2c6c1918d2b068e0cec5f189771b3e066c1fd8acf02960e543b4898b0226219c43280a71b921ed46478c1519de35b4486899f15a6002c47c8c7f082a2fac6a786c7080210341738d030bfe34b44b9896d18822fec6318b5f1222151c4938b4d069e2e2c1918d2b18822fec631859717aa35fc3b48d03109e29e40da893d14be365c6c38b2916aa34946878bbb0d2632a460182d70e922de423d8b0b06351e8e6c88c5b10e206c213fc98504fd0c6e07a82e28227134c4d380ab1316066c5198977022502ae26989a7056e10bc0cd85ff12ee1f1c055899f108902ae26989a7056e2b3c0cd842f0ab2052c3e388650bfe04f464782e1188237244bb896d12e628cc5c583950f86243448186f117aa267c2cb8c9f182a0d1c19d800b17c223e42818d6d0d8e35fc3b48cef1a061ed46968beb17ee303463f8ae501561a144c287070f261f4c4278b8f036a0eb43d140ab993e30542178559027a2e2c1a3833b17aa2f8400588f90a061bc41708d6d191e1b1c6bf8d9f09fe0c6c6c78d910156232c463867d0a0921160938d4f085e0adc1fd840507fe2b3c2ac813d191e0e5c1c6886710ca352c5908c41013e11ec643864b00c2221413a47f38c6a181a3c9c7df177e1b8c25084df0f251f1e26989a7085e0adc0cd83fb0f6a25dc5198113134e28cc3894113856e2b3c21789a70f6a24e4378883f144e12dc596809f050e267c6438d4f024e192c0318061110a0ef409680750502175c11a81128f87134c4d382b7033610bc2ff8c8f12ee28cc4b9896d0aa6155c3458961056e269c3da8591085e269c3da82b707f61c4e4d38939071a20fc5968713133d16462178559027a269c26789390de216dc41f8707096e0b5c5df419b9336066a14ac93f0a95095e23d83bc8337134c4d38977075a23ac19d800b056e10bc2ac813d171634ac5f188f9182a0fec2ff8c8f0696213c505899d1a061e64519802f1526164464382e5142a280c677836506d2327c62e86470a0602143e186c703360e344cf81271a960ef43858b2d00de023442e419b934e204c3fa87f912da25cc4d9899d0f860d943788c9f06d228cc5498d7f17161da46cf89771a5a37246b6826f04ae25840da819b0e9e0a5418d860484af1bc44d38813127228cc4b9896d107e095c59b868517651f0e49c897312da155c345896104ad09be37889391a0209bc26e8961166d182e5c2860a8e0f1fe413f45bf98ea324a269c42f09a60adc2ac897714ba267c01785be89a70adc26983090616321a269c4d3141626722ffc8dd07f5134e4cd84d30bfe0adc2178c8f0f8e0adc2ff842f0ab229741a5884f09a6241448d890f123200bc3428707056e10bc2ac8a5d0696213c53c87c305ae09823e1c2b7085e156452e834b109e282c1fd88dd159e321c63a8073011a161c3e147c78d9613fa0d5c99f056e10d4159870b190e1f9c0d5808d1a691f0e3788d1c8e0f0adc217855914ba2b3c1598c8718ea01cc046806f1a8a267a269c68b0d4217fc482891b121e24644b9896d056e10bc1fd855911ba04f452e84d31406213c53c82578f721bc43fc87f704fe16dc12b888a8b0b25342c24669856e014c252431b97d6) (ReplayFast.packedGroup 6 0x1b3e46e83f28d8f10742118af48d271b9c42b468191de2f2a12ac2550f9d02d641780b481ef03dc164467f9342195c4aa40b5933600e406f80b48c3b121c631426f905624e446d8c1b18ba09ba27ac84109e9182e11b8aa903a10aee2af855d0575131e2dd8b60857712cc16284c70dc1020604089c4836b0aec0da45b38cae0b144b085b31479169e4cd8231006e1cba2c1c6c50d9a1b8a253c6e3094d15fe2138ab48a53172451e45278e4224da25cc7210cfd121e1d688eb174a2ee4448441b8bc62a32202c36113910fde2f8855887eb0f0c3f543ed978e258a1e8c89b1afd0f0e10982190fa50e1e41b836119d10dd64d284270f890da620183f486c72abc4ae42d197d62b9a15ac2c312c62ea2153c99d163a2a8435442578aa61aba11ec9a5084e0fe2106cc9f19fd07de28785e303ee2e1450b41f78bc6143c30541f586d2266a068c08d0afe03420f2c9a712b22e820efc6f50e39060e5ea899f17d6165c29441779336020c1188176823b1cac58f40d99616266c4ce8b1d1542123a055c195133d019e54289d71b29015626f8ad0807b236c680402f856e07d44d3802f015600f43cc8582807b07d44d3802f007a02ac217899b00aa07d401780ab134e036432b89c080ab267402a8b0106f61e6413d8b2d023a2674033836301be125407bc5f9050e0efa06cc99b005e1aec0fa89a7007a02ac217899f024e1e6413d8487096e047459c8b210e160a2406c81f5134e00bc05586571442255206cc99d00aa093424a89cb01a603642fc8175109e0234045800309ae19442508d410bc60e1a031c9a712720792017c5e300c602ac0fa89a7005e2674580837b00aa0344046818312b21e6438487eb03ee269c3cc88690eea1db44d780f708362dcc528418383be267a0c0c72118e504b6234848c80c707d403189a712b207d403189a70f3206040fa802f015604b4031416d8bd60b12096c9a70f3229441e885eb08350456296806480c7266c21783fb133e02ac0fa89a7025a198432f811504fa0d2c01e88dd03ea269c3cc8127015610bc4228062825b00bc05586cb0d5d045601e8109133e049c6a7842f109e0dd41068197054e2cb423d81151a961c2c168828700de023409689b1151610fc0c185d708da05b41fb420d805e02ac36586ae822b0f0c1e383c90ac62dd44bf822d041a0452084c405046a0fb2017c0ab03ea00bc4cf810903bf26741bd8055049a019c069803d085e353c093823d0512310c0ef87c4847b352c16e805d0bf1077e1ff8405133626740258af50bf2095a031c933071a2be41de402f941a156c2ab81f5134e0ad432f87a7005e06040fa89a70a02000432880631336267c03c8197007a353c093812d097208d44cf8127085e22141fd8527054d00be0fa89a7056a00bc4cd85570a020004328865f0f4e065c2ad803d00e602340c0899b133e10bc0ef8d4f045a08d41a5899f024e213c1ba82a70ac62cb411e83ba8a4f11ec54544b9933e049c6a7899b085e1eec25c820106b62a2c1fd44b98f7629ec0ff85d70bf20a1c1dd42b5807a02ac0fa85570aa6106c4d38799085e0fec4b0871283cb258440841df824e353c0a7899b085e0ad4328864b00f201cc3dd81df03ca1c3c53d835b06ce0a9a20dc9a70966106a206c1070b950a463ca89e684f31c2c25f41f5885e07d42b341f78e1212e20fac03d14ba117c6978a8f133d06ae2518afa8237049c4cf40fd8362149a078c6ef17f9011e6c8886d0f4500f60d580ab133e266c01e80f1008d03ee280881081e310bc4d389390f3226744b381090d26093402a837b1a9e272c02580d1011603ec4ce837b049a015414382890592310c07840fb81f610341fd40f182320b0a029c99b046232da01ec1ab134e24e43cc80ab133e353c4cd804700a60d9430e884301fa10bc34980f1133606ac4d389390f3202ac4cf842f191e011c36780530d26237c6a783650c3a210c07e802f06ea0d140fa82b507f6321c206840105ca01e40398b75007a214c1488ac90c06197c478868109da26fa078c3fb081a10046a382790e160a1c1448c8705ca01e403185a7016e03c403a811b03ed169e2d3827c84f310bc05589a712721e640848279028a050c13e461d9336011c1b2834f085e02ac0d589a712721e6408482d70bd609e20fac42f134e24e43cc899f00a61a4c6a78127046e08b411a86ad06d60fec200861d16ea11ec0fa4693934e065c3258827051212da07ec1ab134e24e43cc80ab133e042409380470aae156c2a9888512c2353c5ac881115f2065c28086d90dd2269c4b08811032e267c57c8127085e237c59080fd07f519a62a38926835706ac4cd44798b62218c44042b3933e065423c8668835706ac4ce804712ce166c1594669840207ca2eec8e71709166e0098017190d0ace1b284a3139106ae023859b056602ac415855b108606ac3948824856700bc15986690026321a2cdc04706ca0c343ca834c808f011c4cd443588f62bd207dc99d00aa034c0718d4b05ba03ec5994291904e1abc1b58ad684f3267c4d38b79096e2be4413866112c105d609e817502e506d63f482c2808f011c41586f1015610bc0da89a712720b844cf855904f2267402a837b049a34fc1448c4284f3269c3ca842f04fa0b943308651051212dc41341b591b6011c41586f104f200bc21782b30356))) (q (q (ReplayFast.packedGroup 6 0xbfc4124c0d8f320b4c25084eb04261faa5b3c7990e120d94156834f069a213c2d684a111de0ab44ed875e937f33344df4b3d8106118c0cf8b06885b10b41858b3d0e4a0d2c4278639011a068259ec30b167a155c4ce80790bfa267a59ec79905ca2cf41858487133d2cf613f82e10589129615684a4885b1e644ac8b15011a0c2c0d043df885a0f7a581c8a316cd28de232845293931e941624923832a29ba336c5bd010a19b458147cd929a1f32424c9a5084e248a08bc55b12ee2722080c101022e21224aac15509fa2552511c2b7183d1ace3588a230d652116204813d0f89043608685d716791c0e2cb8c028b7324ec42f884505a628dc2dc426390c22574131870295f72bec3bb4bfd8e42336a5fdc2bd04ce0a125fbc24b19d12fc63c58cae97cf0f0c3f64b9f81062e7a449c7b5134d10c62318452870331e45e88c1711250ae61c0843107bd0aae17082c4853f0ae415782ab053e18cc5c286d697b325643894bd791b6284a563cac70c0d0eae4d2813d13bd0d7e03e8962862f35b46b983aa846711c4119835f062d2f4e15683fc8ef71cd43a0877a97831c9415b8aca976f236c18d4bb38292050c46d84dd13cd080e101899e84f7269c3cc827a883f269c0ca842a86d3107c1b4460f933e120430742a586ca0a945f649658cc225925c0c0dd17012ec65ce805f16d92ebe5698c7e940707d450142db89e60b6c2684ba992fa1b725d0c41d084626c25cccbe70e912e4e38488ef17252c563848b14972f0a1c1e381ee92230d841a64907920e244460b8cbe95ef2bdc4ce46a7875a1a9a5c4c195133d2dce5cc8c6296e3258c1a54b6d974a2ee21a9c145029a055432f835296c310a45734a1d88e614b2246c7d7106e2872222cb2d0f6a11145b8407580ea309a140c9b1050212325adc99b0b1a214a593c085164d2cee21484270bc6189a523c367148d04be14681ef077204a459d412d825e2dd40964b59847e308a59dc42916a52cde4d086cb0af12cce3ca87d6961f2fdc60648c9918a23244d9464999661cdc6404643975e2ec432186491365145e5ea85970a2d2c0604680ee95f706bc3c04af1934a10945784af9934a0adc1144af1856e15622a1c9a70902150a2e2ccb9134d10862e284208f5b0b142d287ac95d716ec306458b8b162672326c4bd0c992a5e46d887e87ab1aec54b43cf96660f3c1ea8af48d7b09146654253933a1b2c2ad86bc84930924129867295cf179c2ac4acf8b76279a566c11f07792b1e516860085071ddc141877e856329ac3eb880b05a500d60a382b100692b164d282ad0c5113e62de810f09f125ae17f896a9577137401e4ab5851619f2314c9a5080e0fea271c63509c618a2547c16f02c62a2426f8604950b139431a84988d0321343848a5b0fce12c429a8aaf0d0129a64b08c208f5b1eb434941e589660792531c9a70f32018a016c2bf005902061b0808082770afc09d44c78476344a1bac7250add05e646e837480d7236c263404d82f2012406f8037009a01aa21fc19d0589028e051843e820b041416147a1934e1e840314a5f8de213aa528c78b14c529264158d00948b269415b8b88947721342834a1d8fa202140594a17811a07c24f7caaf14d11f0e3e182d293d702140418939176a13ac26a478393de1a6226cc4d913411cb6277857089b3157c4f584d912ee1eac2af8abb0e5a1c24420873f031e23bc3c14a0d856e10124f5c149028617ba0e7c09b039e0a3a4f3c9b50c05279625885b1155e1d6a4f1cb2d0996267a4efc9a5084e0fe22cac7d7078616524edca5d0add101617f840493af13c447784ba9393211c29349c1855a248a040c99b092a0204164462b9926269a22ec5e3071218ac22e44eb82c605fc25087990fa1088e2cb899e8433088c10c8320865f0b14275832e85b3213c16c84d087470e8c5d7833b068e2e2c4f58bb085f31e3417c430f8f3a0c3a20bc8dd082d0e1e1b283868a53051429441c38386269a4dfc79519a126be3cd8c2e931b0dec427870909a1121e0ca8af087c70f8c24342b58ca20ad230ec3e30c3916fe2df89a692ff05ac66e4971990e26924aac1531a511d76675899c8cf31d7433c4825908220922bfc57f13491a4e43086928c171aec305459b8b3626924a5cd1f134106063ca81809287311c4d349359a12266a491cbb71349113622689a688df11bc4d0492194762692481cce3134923c650e89a691cf06a456d4543934e150c42c483b934e20ec52488108a9315244d340d186d6034204ec8e101390c86190899c90d334544d047a58f4a21a2460c193192d224665289a6910f1e6c575437f83ea0dfa3e3c7c71a2d21c61568cbc90db1384059465d8cba268242ec9a50ab227941fd4857832e1194485880c908b217c49d8990887b10f43b48d20908719442b7482995120e3a07dc0fb134d16b64ac87f086a7170c2d68a3c83df0efc4f183ba80f70adc1a9406d80f601b40f74825909e0d423f4c48119e91f1e3fe8d188f8716dc562464f8df61342077c99d09d6155c32740eb818602f2074c0eb01de03a42fc47a381ba23021a9c36106a516362c080e50b191e4e56682c28eeb178c5b2476d97ae267a394c9a112ee195c5878bc08e3b25844d347138cae24ec41f470f934a052c1f846f5934a101c4c046e184c20b0a26acb3709aa222236cc5b10939) (ReplayFast.packedGroup 6 0x305c3d1407385be269442f89a700de02344ed856f13020d340a588dd03ea0cd41d982c104c21b8463a807313350b0637982c109ba1412182c305075d1d8e31a8c3f15a1144e3e48a8888631c5456940b187a602c469d43af89020654218406f9132144c42f89a7075e0c2445488a700de213c1a543af934a217c4d38899075e144c1fd88dd10ba156457389a1115222ac4538863114a29344598b4f11620b7c037883d08ea212c3f584a10ff218c41358b65170a1d8c42a48b190be269c3788c75134a217c4d383af0a260fec46e855915ce22a445588a7114a267c24088b1089e16dc1cb893316d522ce6868a5d069522c62e286df02961fac5a784a08a27269437882bf056e0af4392885f134e22a445388a5149a31d44cf85190a2624cc36f87eb11b634ca44cc8a70f2a2c52444c6a70f8114e626e85388bbf1bc44158758888321045fe43af90be269c2ef83af066a110459a899e8bbf269421389a10bc6217c4d38cc9075e0c341d888a91156229c52687eb0ff61fdc5448b6703322bb425085b70406177a43dcbe90f8105d6213817490f32fcc604460d965a1204306436386c60b12157c2af177227d44f68cc690d70dfc5d848459716017c68247cb80be31ba259c8f709651486389871511f22b4c290418d86fe06323d4ccd717751e9666b8bce88a3335c22847a391322f423bccb5f120d1dde5af8cc08ed72b94483474b95ca33021f2cc0b07c91d266058c6287470e8c5f0472787462f8a005c3a300150cee19d8be08e2b0cec5f147138676002a171c2e30e291b2617187488b3b0b8c5ef43ad875a1b22191c3ad11d50abe19186c88543237421483fa825b05fc2ce4111822204b213ec97704f90a76150829d055e13ec3908a528deb2ea44d341e583ca269a36cc15513dd0f8e61689a0865f029c19743dd87c60f7235ec721135d1ad62f186c50d721ad210bc217134104060a581008d4321144d2436986d2269234ac7a313351a4e4a488d68cf327044d2460d8e26269a28cc16312fd10863cd851885b710a416d435390ce0d4a0e7c8630841028605081ce84ff1e5c13f4121934e04845d445cd89ca162a2e4c5db0d79171e3a6874b0c0517062f18a8915d516e639387a90d2516b63908ab88b43122c2a5459d951216d4306454f80a62e2a29cc6bb159d0b564d282ad075a23ac19d8c150a9e0eb4475833b182a14e416a8be306722b4c63f454f97620b545f1833915a631fa29ccd2b10922e2a259c8f90965148663f833889672ebc19c443f855a0d3a216c99f17d6165c47d437f864623aa16cc99f17d6165c58742d580162f8c47c42bb8e1216b214fc429084e188a10ac5ed0429085e2f68718842b1b2c4eb41b996621674597407d860201f20d9c83710a506664778b4e820b04144cd411d832a14b2082c8ef085a26940d981051866267c4b189db090d041608e88dd020a178c0cc83890d061dd20ccc5e3134a06cc08e840711ba1c240dc8799020a256414f884f1036212c64c87a5013a06643928aaf0ed61f7c0f381eb13d21fb43fd87070d061f2a0ccc09d11c612843f581eb058a06643a984b117ce085c10a8931034613ea14fc7e714b607ac5578c4d13e5068e362829e833b178c38487fb0fee0674544897f0f12235442a88bf094106763fb858316cd0506427881b0a5104763cc81410e4a04740ce83fa828306e43cc89590282269438481b90f3225641b082ff057626940ce82ad023a068a15dc82507f61f9c15b81eb0eee1a4c21f41418282068e42f81b90e1226944ac89bf12ba14a442787e703d6304208ec1b9134a06cc3848959023a14a437a89bb109e16b452d87f716ce1a4434a8b8c833b06e43848b05033a1c940d18aaf16de079c0f58647187a14820cec1b90e122c144ac869302820d8417f8c99104a0b643f3819d03d60b120a0c69311b6217c3788939095614e415d88db0de212ac34987bd153a2f9c0a042bb8fa6297c2d084a0828316845094105837226940d9842d08121e6415d82d5109e12cc0a08c990a521e941f9892107f20afc1bf8447076204121bfc37f0a710b5638489590f321f9c0f582bb037206cc4d2842d155e0b5229cc03d153a191a294c365055a0d3a259c725069615ac1f942d589660adc2e082d510b912ce38487e703d623bc2048777096a06742e384b3058a22c42948878828305042b58b708a53052400089b912aa1c941f942bb83722c7c37282ba896b2bec51241b992b221ac32f81b302aa053447785290b9222c443d41b38a9e247436c854f12361a2c3508709134a10b44ac88db181a1f9c52d81eb03661c944b182b717e21a4c1628199033a12d43c58785096216e459e853883671c244ac854f123630343f381eb14b616b446d89770d161a54350897312da241442f842d06de2a041b2834d172223bc608895d0dd2092c4448ac3116617340d986790372304c56845cd89d21de44b885cc9503098c3788aaf058a092c0cc8a809823029c162899d034606741528776981b236c2a78977123624144d2884f19322fc41a781f506ca098c37887bf153a14125f8c90510be0dbc38489590e4a0ab415b86f1049630344778bf085ab15ac16a4b6791de1d7c1c482d28a9f236c4d28959171a198432f86910d3626fc49c879910be1c2418d8b670de22abc1c384ab11122afc250854f17ce)) (q (ReplayFast.packedGroup 6 0x18ee0178365055a18ec46d85bb0d76267c21385e3097e180c0af870b0e8a1ce43bf463b908218ea41ec2ad10910d7e5968cad03dd05461b0899f029e052c1ca815106be0d320a8c9a70f560542026c13d049a01323e6cc4906bd136e39184c50962136a3aac7fb0a4633cc3e6879d140519260948b3883531c94390834c81ff329c3248cf6814b06a407f40a3814a028a37ec8dd07f1136e26d875482eb01240ba458f95be04f4213828d0f8a103c1e743718dfa1e141b8442d801610b21c1c9cf107a0e0c2c74831993e32cc39b8cc4897320ac25c481196160a9a3d9cd8f1b2229f41ed8136835f25bc0d740818042007c00c808113351e3e4e7883d1365096e12d86728c3f32cc39b8ae28c3732cc67088308a9b32a465d89f089531cdc57142039802080c5ff417b82c605ac3c7416191b605820afc15f134a04f435d85bb11b627ba0b9c4a114b1058610584cf07960a320a8c9a5134e24ec32b897702a220442548867163d057e1d589a702be1ec43d9861e82bf057c35d85bb0bc6186c5bd415f89e20eac431899b133a13cc4cf824d0a9a2694093842702ea05cc0bd899b134a2b7c59c87c508f6103c0b0815f19e1218e4d3885f17b120c639b8cc28c3f187c27785b28e9f269421386a08d272154462886287571a4c1d589a5137a15b2349c6bb0b76236c4f741af90621a4a0d2c1af034a1d3a2c7cd8f1b22273c55e88cb0b1d1c0e35387c10e0505ce213813d02e5040e0818bf294bf20ac599499191ba277a1d5c3ab0b76236c35d89ee916730cc33cc30b12c6276a1d5ca5f0de2269421383ab10ba19e435088dd0e4a22cc4cf8481129a109c36f8cf314d201bc4c84a698de2253425f828d0e162a8c4e184a105a612c424b48b3835e22ca52fc2ff075e267a52cc51f0f361f4a529c4a3090d13f64d3885f09fa2f62526c2b70a6d167e2cf898694870e0467b4519974a1462512c8d50c0927d632b89a6935f2fac4d7899e820716745568c6e81ff040c07f49ef8c362bf2217c2b7085d27b663c87a4852b1e6414a47a999c21ea23becca70ef9275e2768c52935f31bc4d749c198de167a43ccbdd10f11df63bb877c9133258c2b3470d8e1a2692351ca95134915062a08d9f0d4515364ce808901ba153202dc71f113100ae015805b01a526fe3658af68e1f2e7443586a90e1d24b63cc892c8ec318d43b04791933e2fac2cb879085630ac428746658cc619944ad47a999862ac43d449b58b2e2cfa4d7cbf3130f165c2a2497f97aa15e24a4cb03158111f64a4899e88ef11f423b89b080ab236c5b28a8900aa0b4a4bec425172d07ce1b581f292e31aec085495f94d2269a36dc6db017606cc2708d0080cb008400f8019046e1aec032899a885f2694217885c8b37269415b859a8e97329c3a54955934e31d422a4949933626745508b0b163a305402f8b8b17d61b0a490ca8905a6137c563453b8fe2266c427884118f614ec3eb49078ad60fca20dc6bb083523f638f889891d707d41a748e3801e25f407f46d199521b4246bc90f122a21a2459c1a50ea922c64d0865713a922ae0b18b8f08d522a623b845708a5229e1f88427134922962138ba691331b9c4af476d933e30d43b6486391860b4a2e4c99d09e2172457b484b855a312a41ecd8f119636423e8c2b7084a0fea3e4c44306951e8e02f8cc70f811df666187a9182e32ea025c99d06f6012a3b1c6cb0bc630c23acc6cb13411cf654583fa8e1f017c63746f5934a258c2b746e193360d842ea40cd8ede1d9c3ac40b1819a02c21d6c3ad177227d44f686a68c77213c1a7460f85a6261c61c45798b3e15143a485398b2e21ea28ccbb9155a0aba271c7c1155a1b221d9c47314850c5e21281ee858314cc650420b91b62962102c6850c1107b64a687d0833b2694213870e831f1fe431d88fc80df01bc4d0407391b614e2037c9a500e60adc392806f011a217c4d388a5159626740c7830d05fe1bc40f681e1133e271c4998d3d0fa21f3c41a819c83db2694039885f134e063c17f86f1057e128c185830d114a22a415b87250a320af40378861149a263c2f784ef0e5a1df43ee899f12660f0c3eb8c5f0e7a1cfc62c89b90206239a0c7c073134a0af415f885f0dea267a039c06f031e082c0f0807310be269c0f682ff133e24cc4ca41ed90be269c4cf84810669063e03989a5115222944c7818f084a32220c7c85d131e063c42f89a7133e120419a418f934a217c4d388df15ce01cc45488ab114e22943d789db09c6063c4208072831f296c5b18c59031e09aa039c1ed134221844da898f05be217c4d3899f00de023445588a500e6081418484a312fa183c1b584ef0c4508164cf885f134e120419a41ed80de0c5c42f89a7133e120419a885f134e267c037820b03c226944548a4d05fe24cc0f6856b10ba1b3c1f984090de21f4c58b87dd11ce0b6c4cd8a99094507b660a806f10be269c4cf8535163a0dfc4d289db173a21ac2188c7f0a420bfc3b48d0319de14c410581eb040a2fac4d08d2d011a367c6e588ab114e22945c585e300be331c0ca88910b2e31bc6b68bf30a8a1de42a38927169a0b043b1857906d6183c0f684a30ab2237c0148b6501a2213c5b143178a6a2672160cd6d163a1aec5ea899b161603645508ca9074a1ddc3d48d0f1a4a2d545948317158234846858cf718f2) (ReplayFast.packedGroup 6 0x18cc31b85128243048429d47d1973a0faa0bec97f02fa0c7a3bfc6f11272289a107c9a70efe20b20bdcc5b18fa05ec107889e82eb00740ba47cd884a217227ecbc700fa258a230c46109f91ede4d3895910be24e43cc85488f53052c2ac4783873622623bfca4f104d1cf649c87b68e7305445f947138ed22d222d0c4810dbe16822cfc05f0b3d1c365f98b728db314346b646d3991a0e42359c56b154d1a7e4b986d28af32d1c63544cd91b6141426686e713cd05d600c8174897b12f437144db97aa267c5f5859709b6300a1abc37706ad0c7e5ea8b8b075a2f7418f8bd500be15e2326c97706f6293231dc99f17d6165c306888e86af0d5c1aa453d8a6614f230fc50f144a26ca068c0d116cd18365ce860c8a731044156890687cb302429c83e48c1b2e2c02f88888c031c040a945f7890e0c2c4d28bc7081215ac4b183f28a9b153467b44bb91de12ec4e445c192c224b2111cbd500be1f041118c0287df35d41f745b5933e017c2cf44a9996612a22cecc291339163e1d589450ba635fa1fecba107f915563088a648a8f0bfc243453b86462ec2295c72715a5018642680608a37020c53d418d933a2c74550818c895712ac1d644ed8c7a187a249c6d50925136e02f87c089270ad424944bf8fee146a25bc8a1085d0cb619689b089572ab45b6449385520f82090c2af155a048221dc7070b6a19345bd43939ae60e4a21accb30e6e245a07fcc9f01fd0cae2958d23065510be690843a882722f46ca43f18d3e25021f7c69f1b110eae594894087272ca46c443919a22349a1c3cd0f12550e166878d2686bf1c4c47d432791ee23ea189c71311f1002e00588f8861f23dc47c42fb9b92253a17ccdc911b10b8e6e5894e856b372c2aa42a99b96236214ec08510090a664bb89a685071cf44d2417f82fe22aa086c01b0219092635d85c0831f1fd40c7423d90862692096c01315dd04ae0c4812c822304ac0884233937e2672039c14300e508663e889a484130aa414e420793b626920a9c1530db1077e0a883ee839b1acc4d041c78f06267a080c19f020106360a882e282c3103c119415f8f52186a0a8c3ad0b3904fe1af83bc80db01b4533413b859a2732026c04d134904860c68bb881d31b8c24640d78a8e24a2045c1f506ca2aea030ca51143d0136026899d0116018421780e880c3022c217808b0ada01843cc804d133a2134045883d027a109c37e86f1110e25344cf8725178a1d3c06b888709da04844eb40d781ae1c2c0f78b79096e29e44e1860d09b6258206bc99d110e1bc409e84270dfa253406b824b0bd62582090c96118550186026899d0116109c4cf89a7097e264c2b6870b027a269c1ba884d084e1bf4378894d057e0af44e381210dbe270c16084b102be0182074c70911de057c05240d7933a213403084b10a66086426b40d5938e25aa052c84d09a1022e026899d133e1aec2dd8bb3129a221c017884d0116263c384820b06c617a40af889509a1022e44386bb0b762ecc06a8427110e253435d85bb1766264c045839107960e341058961014a10ca045c427097e1c2c017884d0de2221c4a686bb0b762ecc46d888112c2057c268808b14ba276c386839281171ce4045842a81ab269c4b08160814b297411e408b938e2d82038cb7b03623362030c84d0efd01360a8856d02be267c0a880a5134e195c549804d01aa04ec15e8127109e213406b808b13550136026870b133e054405289a70cae2a4c06a82bd024e04ec038833d138a01844d54071856e054405289a70cae2a4c392877f0f160a0c4cf8427027a1bf43e2874f15be1e64378894d0f9a33cc26289c3051a2cb423d8c1904f614ec5a1897312da03a4371404d933e054405289a70cae2a4c06a813d084e1f142078403107a1bf415b82bd0e4a1d3c0268adf0f321bc44a6824d03de2de425b89c308f6306413d838712e625b4038813f06ee2d0c05889c5010a0c9c03087d3061e1ff4189838505f60be2038c40f0f3201c42fb8a09000e08bc12c86e30412081c5cd88e503be20cc63840e9800e17da06ac13d084e1f14207840315be10d42c740a5814a15b40a840a582a2267c09d824d056e03a41d580a512c6128c045887d0ae2213c426882501520352074c725038e054409e8179084e267c4c9804d15be1bc44a685bb09560e4c4d48abb152e20dc20980e914e9071e4818151856a269c2dd86bb1766267c32b8a9302c2258428f842711b625340e382b5134e109c2dd86bb1766236c378894d055a262c1f88c8f05c226140a881b102e62a7a0e3c249134e16ec35d8bb3133e195c549816112c20b9415f82bd06220af415f899f134e195c3cc85bb0d762ecc46d86f1129a0934170887f153e0b9428f864b1312124c3398c9d038e073456b8299150609ec300850512e618cc55a4249991e15645bd81b102a209240b941618f3216ec4a6860d02c10ad646d86f10c76057c4cf88c50b0a218c1cd88e306160c2415a88ef09c226343ef850491c716142408922918b18ec2dd86bb1766267c1c985e313b61ce2431c585133e0e6c66f473991b61aec2dd81b11766065439c4393929a109c4c98481024e236c3788725138e0afc15e84ab0dbe1ce417f84a319e6238c5518393162d1ce62dd894d084e264c24088db0de210ac2298161072225844e187e902e518ee31d898b0b09))))) (q (q (q (ReplayFast.packedGroup 6 0x6bc4cf85f7035e267c448818f133e120406a89a10836016c3cc893f187612c40e6424997160d1c5d8805f173a305435389ae839b1aec2f1841b07aa01cc2dd84df16f605cc14a85550b65035606a8b6e835f06bc6b6876917d6340c39b8cb3031e34b44d0804d173a30541248cef16160c8c29d852b0a4231fc48b8669169a0a440d7824919de35b43b4818f1a061e6467981cd13de212a0e6c1cd1616268432b804d0a762e7460a805f0bc61aec2c489af123221a415341cd839a16146bf41cd993e063c696873719660c8c60a89a1009a14ec29089170cd22d345ce852b18fe186c5158b55180e163c53f8c691a162d2453b86c10d4a0f842a081cd1b250a461488c9f089220c45158b550a1e0eac17183e1055201046038d7f13fa26145b9450f933e2e2436f8cf3039911266b68cb30c3628ac5aa8a7f18d2342c5a483930b1e0b8c4d983e0852314e442541cd9b22363c46681cc835f25343788d6d0ed2267c68187371966063c69689a1009a2e7460a8b8b08360f54039805f0b0a16ec46d834709be35fc4408bb10d4e14ac29089af18fe245c0c28b4d035e33bc0b9861b12c228ac5aa8c070b1e0b8c1f082a900822af467981950dbd09264cf82ff075d06be17f83ae831f267c4d289a1031e143c2ce894d0de220ac0d786530caa1694518899d0ab61e5414889750d3a112459986650fea2914124466793421b2c2f187168b3b063c4d0899d0d96156c4ea450f9342063c4ce804d0d96156c423872110060604240850f19fa1a742b583490b39143e4d0855b0d962752124cb7b0a1e202c28941cd91b6092426f8abc831f26842f188050f2a20ac4f0818f0cce1e5441589e10cde0732402c2ff075d168621282b70b42350c4d548039342178c20d88031342178c35d84490399200e3ca88048fff057c60b8cc28f47102c4f346d593da313c1c0461f9a2e34642d187ff100626ac26f88e10c3d129e5ce87a2831f21544d086cd0d8a28bc15b84050f2a06bc17386f1129a2ef4253818f11a2291426942b5856a29dc36a485593421b3436281af129a253c272848119e9139637887950e4221041738bbd09f6129c3fa818f11d2234442a88c919b5069e4ce84e5034e162a15cc25105711b5636a89ca847319fc4a5823893b71df453f8a2b18d22d5468589da941f2e2c5ce86a693e3339c6818d0a93b72d244ed45398a7226924f7cb91134a0ab418587b093cf24f467389e693b71a5c64183f113b508be6c78d9107b208ba4f3cc0713b70b8c4ed49e38d4a15041f049db8082272e15483e084730dac4e5422f9b1e36441ed8495126a08e411789829283203c6278c688e671ccc4a047ab905616b63d58b1f0b5906b625087e30359275e1608aa2939f213c420852891f7213c4f94061987601821e4c3c915991cce41986428d4729fc39b8669106228ac47d450b807e016402b44c7933a213427889a50a161b3c35184d10e021bec378875d117a301426380a68443088454386728aab1ccc309855493930e946354401934a100420e83fa8eb31384568459d933a142c3ac859c938f29844a049c38ff61232317cb9b023f27fc18b811f0c5d14f64ce83830a7a2af2481c08510d90e4667788a307222d544978b69120520162dd88db10561bc43f987d4816b31f405a88048f472e2c3d149258c6a24924c3cbeb133e24ac4c349bf8a762802446c99d163a2a8444649b3855226c602086c10ba635fc53b475b89be1d6a4d5c4df0c6a283c3f949a9998e21ea07bcb4101ed25fe29d8b9d0d5225fa4c9c4df0491263602f87a4879b29041e680f4930b2c744358b9d054e25fe02f8c6092d726744238cec8cb7196c16247f389be1fca4a7c94d10561bc46a448bf917e21524a0ca7314e218fa135c8ef04d61a02495c86b173a2e2c02f8cc718c124a63b48cb0924f2c6c5c58cc700be1f02483ca8909be14220c2ccb319c2227a051c185014523ee5aa8c69120d0db6641894505f623ec1b649079a162d2434b89039906251417d83e111f70be447cc0410d821b6453b44139b261b6420948f796aa2396603804080170e8c00548e38e4e002a46cc5190e4d21ee4e0898710f61d22462c76914550d7e5f5899f0b2e0d7a45ec99d109a1722455c8411725227e39b8842913332cc63688988c8b1914169480f8da2290a3a3c7690e8d1536321880f0c7d0e26659854c84d709ac50c83888c831284320818e91331cdc4f648958e6e1f2a444c73718d1040e090810290fb29dc36046d59b261b52437c9c107c90f765ea817c874b0f741688ca9074904b6006812c89570c8c255853a8a3321ac1bf85188d83366436046d59b321b5215acd97056901066cb86c0807f010401f48639aea360a3bbcca90eed0b8e6cf82e285f7367c17d46a59b3e1a921c3ccd5070d1146228838690873354493483d99aa24a23a3c451125105460a887468f4b31bc3a3438187021e923e6c38119f11f2e63c8cf88d5708dc35545b598a212a22cfc7cb0b3d05f63e585b4821b1f2c0be402380460432271c7cd134905264ac89e28263138c5cc411182620442039c14900e51f2e09087ca905b105421a4493896610d2033cd7f1aea360c6cc8067092520166c88c2510de29aa0b6c05b02d91ec64d2841113720fca387c9a70f6221942a4465b8cb616aa386c70f0e191cae3958bc48a27) (q (ReplayFast.packedGroup 6 0x81c2f18b9d00be11f43bb87ff145602ac232845f1ada02d411b81bb008e2fac5ff87a3074a15e205ac55d0abe263c6bf8cef0ab626745a580b50f46342c1c48241145102ae055844e86ab0ab44d085e3104205fc2ad899d06e60d94596840106aa0d5c01989cd01c6257458f85b10b52267c094819515be2fe21abc21713410d564d0855b133a0d5419a837706fa1cac4cf8b1f032a2dd42d88b770b5109565968cf5133d083e06f8b0c82ff05fc156881d1046083c4d0855d0abe0d041ab8823103a083c4d0855d0abe0d042ad899d02fe0d94156840104aa0b14175899f032a2cd456f85c5196a23821abc40104bf26842ad899d06ca267c0ca8b3515be1b7465a89cd0066085a12ac823103a083c4d0855d0abe156c0c78341102e206c374825f14b61f9c4cf839f126623c412a417f903a208c0bf820e868324e42e04253928a104a0bfc2531342207441088171036073c4cf8195166a23c42158465067e05fc4ca803d11b612e448182370ee9094e4d0855d103a20841a0834904a6267a1a0c9a10aba207441082db040e094c4cf42db839e26840828c9f1716156c6838b0b163a0d1c0c78bd5067626745508151031a201460a831f0e961da439b83130a061de468188431afe157440e8821173a017c23e86d1070228ac4cf8beb032a12042cb825319ea0fac2218cef04de225445181d113e2320c34b8945082610e46598a29009625f41ce853e84a70ebc243826e842f208425182eb12ba2c7a0e8ccef0ed212da0e7c0bd1341068632f8216817b0d0405e899d0d96156c129879f148a25ac29a817d09e2211c365855b034213c42f685ef116e13d20d0c26916a6207c45b822b100105f6214885c817b04e405e8465166a267a075c147006203ac54c40bd933604e44d38253011a05f42fa80bd0ad606844dc40bd8f3e04e44d3817d10ba10744cd8795102a207c3788ab7046222f41f986cf081e02f407080e308ee0cd419f82ff1206256a05ec4e1017a1b6c651417d948a266c09c81cf1a06269c6bf8795031e1bc458c882b0ed20d045ce8bd5074608c460a8aa104a61e7c659884103021cdc35e87210ab6157c58e8b0b0cca014c42e82a702fa327c56984930852107453f8c7f0eae1d2c0c28c5b13da28ac0e887e105b60d5c1758841134e266c3cf82db0b5a128c4fd833486af16b4162800112aa31d4677883918d212620e8c99b0272269c3ca879f0f72306c37789c505fe0d5c4d68af301c211da0e7c1d110561bc43ca82530b722914455884111de1c2435e8721189a1eb43c085ef039e1e1416984a104261f620e8c99f133604e44d387950de208c40cb882b0f3e10ac2a1833f0ad6256c48188bc827307444bb84d8826704e40998b5883a31e9c221844705fe266c0c7823104a624e437885f3164e236c0f081d1160e2eb425182df12c11e9e3d383af133d1e9e4bb879504a61e9c32f872b0f551e9e49c8c1b0fba1f8c4bb87a7125a219c58f85268ec72c2c354425384a6269c4bb84d88767043c1d945ad828e2a62129c99b133e08c43cf82530f5e0cfc2b582ff105624cc4ca89031179094e129899b133e06543cf880b0b5a1bbc454882e8bbb17743b1482f964e2714363885c8b5b266c1b0882f12ee1e543cf8c5d10ba10a4522805b08820d4c2d6480b832a10aa3cfc79f133a0d244cd899f07db23041f647a790ca31923cfc349022e269c4de842b133d1bbe2078b948683267c1a08195134e25dc26c4341933608c409e856d0e4a0ab41a4834108562c9c4368991149113664d3805b0e42210449b87ab0d7a157c32f8a6289231e7c4bb84d90921190e03b87fd0f72214a31fc99d163a2a84090454d85c217ac3d3421f88ca118c4ca821f183509c631f82711016190a138c63f0a9909b6138826d10fd12e646d84b884bb097437145f58bea269c008801709460cd4240899e8beb25dc4d042b18a261bbc2fa82b091c300cc4e646db810a1b6a469c9f7065d19ae3cc873c87a335fc1e8806f0cd5234625084e118b123265ce8b8b198e2f5442a805f0f22203a461c9df0dea237458b89988a1f267c2408b390a1d22f657483f28933342c6b687a2834b18d40d2849890f31bc446d8b6b08f216dc16284750a3a1bfa0b3c8db16d611e42db8166835306a441b850490df1ae402a43e597aa2e2c1a3805f16da0f9435389c087cb2f541d18b8b00be2b4c35383e490d3270440240d190821c2458a8a5b01a102c61e9837701612026214855888ff1d4c27089cc87bf0df423f83de879b267c2cb8beb17aa0dfc19d82d9101104fe5c584a70d92109c1e6813e90c71cdc661404d809a266a42ac2af173a017c4d44809855e21e2403cb8b09511a4e47488d30d2520165ea805f07c9200e49c88db0de22fda38bcbd506fe0cec4358ad3173a2e2c02f8cc710dd1a963a78b8a8cab32cc32a46a3846e29ea022c2bf029e01122c2c3ad140231845ea85850d4d1a760178b9c8cdf16145ea466581be00dc1188add139a07d455b4655993e245c351463d822606e45f788c9118618f231fc807101218fa329c07f01ba214a2d2c36110a516764ce8aa117ca2c741ee861d0b0b01345ce455589be1352209c8630d82104c4f1404d809a26822a0c1bf13a510ce22f8432856b301c15a450f8bae285a148c64f117907360b788db132506be26f83d481ab) (ReplayFast.packedGroup 6 0x22a43f48a37050a1e6421386f111b6217407c8639057601bc58980ad1136225c1e184d5096a137c0d440f9890226843f487991302178c0ca8127084e0a3407c841708320e840b889130fce053c1f3801b0a1d05c64d0809d0de21e643bf824b118e232c0a784d70fce1fd44ab8b850e0d053e0ca83c3162200642874013829e004c156817f0479004e0c187e90f320654213848100262664619814b0b7a1bf426789390de2244c42f817111862844146870b119e2a8c25083f48307266c4d08183001a0b9403c830b0bfa294c4ce82e102d9060e32886f4829f0dd402d8723029e052c3288a5305ca0aaa0bfc99b001a004c252409b832a120404d8a6f0736297418586f48137120467a8127084e120404d89a1133612443798427162622ec1e080a1058e212c52e8bd282e312045bc88a511762c4a056c06f176d026e5bc80ad013609dc14741538e02054a000cb1b02a20dfc4ce8cb3090230544d08beb06be10c463f882d000210a45b0885d171605c45ce899b0ec213c4365805f11de331c3128b0b135e35fc67081170e6e17ac69681830c520b840bf4183993e29fc4f68747030614341e488fd026e1b0c10687cb12522d5434b893d031a2f542cb8547115a33bc681832b186e320c209418d93421b2c33f83e3123217a4053418393422674365876105c205fe4d08799170e016c48a890f014e20020b8c0010f3226844ce84290ab224e442e8b61022e027452e834b109e06540a5814f060a2674240862109e205c447488f311de0bdc69a8b79011a1c2c25f87ef0642097402a4001933a2684000817f0ade053c0a58a52800326744d0843700020b940b6417f8bc630120a8c86b055e15b45c54001934226740a8879913421bc449c8481130208f446e80010bd610dc42680a70a020b14297817f0de22c4c55f889d09ce13420bfcb790e16029429a84e70fce1fbc48984d482a3178c60240ab80de0c6a02bc9a700ae0cd4240899e80db236c258875b0dfd015e4d38349040d011e4ce8bcd178500f64d3899f032a150442d4025933e00942ad89a0804b267402b8025134200f40368d031ada30540e78b8b068e2c74157871515422c2c0a88c7f0626105418f87790b2e2f5434d86890d22157c1088821015628340258a0719de1da40178669173a017c23e87770ffe28ac0c6817f0ed2340c5c5827f12ba35fc0238beb13921e8a0bfc2c504560e3c31a8631094205fa055c9a10abe0094055805b0a0102ae012899d134230540e78b8b068e2c74157871515422c2c0a88c7f007a0c7c6598ce1062610543bc806d1a0602ac39b8c9f14fe27b41c3855f04221a2440b84cd09be13840cb8182831b1cac28041838e6e1da451584551ada1bc4410881719de31a4685841f067e27345368c5b0f4635fc4998166815700944ce89a1182a073c5c58347163a0abc38a8aa11616054463f803d063e32cc670805700da340c6b68313082a1de40cb82ad06ca083c0558d7f090233d4677876912661ffc3348a2b02fe1ff45338c7d0de2060c48f842b040e1e8c5ce8d0b08fa0e220c1c2ad0abe009440e8821102e257428081e904be107446f417f80ae120467a8933103a306a07ec7f70d1902ae012881b102e20740cb80570e12039c055816f031212841b840e794b6120c2c840ab80da26744d081cf004a08442af898f00ae0ab434d86890d2220845b38967042e260442b88dd04fe154407e406d804a268402b855f1342016424084ca80b323f42804057804a26844d3855f0e56140201fc501134d00f60c789f4804b267c02b81cf102e02ac0128821032a05fc596818d007e113401e84e10de2268446d881d166a10ac499821f067e295c55b85e31a72015202bc18d104626842af87a0807f207441087e904dd00960e78b8b068e2c2c1d68715031a165c68180ab193e05fc596881d104604244d0855b0abe267458e8aa102a2305463f825500da09544d0855b133a0424055817f165a073c0c78923099605241a4833f068a2b7c01283cf051a0b6a012c30b0612117c4e680d3004a128c188803f016a01642eb897d00ad01b64d381e51afe2fac56f87390a8a1d2c0c1806d173a178c23e86d1070209044be8b41084a0dec16480d300fe08e45ae80e700a20dac35882370ca6303c523871b0c9501b6146824d024e01b42fc424180be09020c1cb8b16162c741a383ad0e2a26745508151182a31fc3a58d7f062623fc3b58d0301ba0f3c146811f173a32cc3e3805f08fa1cdc53f8c45108622643e68a2b1a1610f434b836d085e060c4af42559342156c0bf8b2d14da0d5412a892286ab02ac64f81cf17162c2c4d0855b163a0d1c1d68715133a2a840a88c1518fe012c6598bc914da1cdc02f8d070abe063468181e51afe26bc53f89ed0481095619f834500562732120cc9f17160d1c58583ad0e2a0c4c2ad8b1d133a2a840a888ff182a31fc3b58cb31792341c4d78a7f08a2157c411881704821e44337847c8483327c67f87cd1a160e1421e869706da07441b080830b4a273411b84e1099906461b0851a831b15744d040b583221032055c0ab1342157c2ae881d1046018a055c365031e26842ad899d041e073c5c58d0716162c741a38bd506762a840a8818d100a3054259831f0ef2340c2af855d055a05fc596881d04aa33bc3b4866906aa244c4c783351afe))) (q (q (ReplayFast.packedGroup 6 0x26c6968c15133632cc2408d0301aa1da44fe8bd51afe2b4c2498c7f0cd2028402f82e11616117c537811d17d617dc015892712562e2c00087491806170c30d8389026e28ac68589f10b6a2d2434b88a119060162050c007133a13c44d086cb0bd626744d0884d00b600c60538b7d058900ae15f8725133a13c44d086cb09460bac426805b014e2df4469400781362684009899b0142001c5a180e306ee0d6c1858529069e0afc061896300b60bac05389cd01a600ac285400793361fa456f80070062042407c403180262e744cd809b0fd2028406a8bd507461da468189a1020a35fc02f8cef1a5a30546b68b0b15a6124c63f8669169a00c44cd800715be0ab41b9840116e900c664f883100b60b845158031014e2d545c5859d01b2301c1c48cff1a1622840e88059916a094a003c0bf014226842f187e90f3206544cd848108be29bc18580d5016a172c1988963021e03144d08481032a29bc1858b910026266c22f80d5016a0b0c16f80590b96043c19888fd01421fa43cc80ad09020654537830b1722266c22f80d5016a0b0c16f89630fd21e6404d89a112e625b4482890f0bfe001c1e28b2b0fda1f4c2ba81eb04260e641f48560815b02b44d085e3011a07cc35884c90252274a056c0ad0fda240448989d3025228f40f387d2818b03144b9896d120a243c3458609036218dc31986310dc61fb42ca83c311f61f7a062c7e90026266c06a819508be172c08789a1090229bc1858b91016a0b0c16f8059066223f40508799015a03143cc89a11202244c4e98129147a079c3e940c58fda07ac1a040bf933603546818d6d013634b43f48cef0ed2004c5ce8bd5074630545858ad3092619a45a68c7f134202840828d7f00be165c4cd805b05c200c40538b8b163a167406c861b071228ac6858b5516922fac0b840ad9342178c3fd87f7151202b43418b7a815b1fdc3fd89a10bc620a409489d28143236c2408195018a29bc185899b021223f422f809b0fd202b406a891d15be02fc19881fb04020284071837706b614a41a7872512c6179417582c5084216dc258847e817f12040ca80c514de0c2c5c880131336042447e845f01361fa405689a10062247456f80bf03f6080405080e306ee0d6c294834f0e4a258c2f282eb139a0b1427084210ea62b1c31884b0817f23f422f8cef17160d1c02f81350e2a30544cd80d517aa2b4c24989190ed2340c3348c7f121e268448e890512da25cc2f18799032a34b45ce8cb3016a0b0c16f80bf193e20c439b87f314562d54353869710f629fc6348d0b1692053c42680d9041a228445a83ef04a635fc24e82c50842183c45c820a829f178c4e98129147a10844f981890c620814414400789020654537830b08be2b7c084841d014209d400380850fa6235437140f989020654537830b08be07ec10080a189022a2c2b18ba1158a0fec1fc8963024a021c1e080a1075102fe2f183650a52273c05f86350c6e18c425e89f3171e1f4a062c7e9015a266c06a809b1232243c4828adf0f32065407c80c506e6212c200835908862e0c09940c58fd21e6405689051232243c07c891d0bca0b8437888db06c622041258421018a004c4cd809b01aa2684018890f0bc61e640ca848103ea1f7c1a6884f088627cc198816f000618d427485d700aa15c4342838f16761922062c66b0aaa141205fcac70c12138434289cd071e031405f81f88267236c26740f98e4a0ab44018a350bca0b8446d8a1106c6092c25087ed03c21f4a018c99b01aa00c2061cbc7057e128c1f640318136266c378893904622f1c56f8799032a120406183770062114c45483ed08b621741a6841d17421b1c41b8b75047e096455b81d902ae05741f940c38f3206540a78443061615ac4b183f3069e1f7c201840f06b62adc4ec40318686128c19b80310b5a030c4e640ad8026266c55087e90f3233bc2cb809b1a5a30544d08b9d1966017c2f187e517aa0e8c05681290bca027407c88010d6a1c643668b1d17d60b64585897f173231fc24985451806338430d8c6d07121d1c4948b550d2e1da4099884f1a06342c5a481711afe0aec47781990fee1fe4371851303061282099c013133602b44d085e30fd2179407c871900b61da45ce87e517aa0e8c60a82d9163a124c63f8cef0b2e2c2c5f58aa112fe151430d8cb319c22e646018c6d0e8e0e24494809b1a5a2d5434b86ab024a1e640ca8529041a228c5a4814f0886340c45088b507de04cc04681e30662075414e82c504a612746bf41339336026c0568125029e0c2c4b1834f06b60d9c25189a10bc6179407c880106d61c6456f8c5502660acc0148ba10ab1060e27d88d5117d05c66418aa11a5a305412988b511420834254884b13de2e2a0a7c8c116e103e64d0805b0a0102b624081951342178c4e9820103f62b7c3cc899b0bca027402d850110021aac35a836b0d9a127c0e3808d015a0d9c1ad8b7505ea1b8c40940ad815a0ddc05f8853139a070414e8453058a2e441a182eb05c20b0c0848a8b004e0ff2056c5e51342016c28085e30f32026c4cd8529069e258c1758bc7058a108414e8a830de2236c62c87251422284a04dc9a1133600944bb81808027004c420899b134200944bb85268027266c0098b911096004c00a801717222dc4427801114a60654240871108b6026c15e82610e16) (ReplayFast.packedGroup 6 0x217c4d340c590ce269a05ec93b134d02a64b689a6812725cc4d340919466269a047c65f134d01a6000842a80cf26744d3899f09021b7436f8beb1966049c1468b23084e1c2c19482c105260244033824f1a6a01a404740679afe301c2cb8b8b16360abc500854514fe269c36f87691a062d1c63480ad056a019c6c88c25116a0f6c00c88a10a1e05ec585813e80cb0d1c19d82d8806b0d9405e89a701aa26842f180c500b200d43ce884a806b03144d3845f11b611543788d6d08ae2f544d085e300b205fc01a89cf1a061194156836500ca1cd43a68741106a141c385870101521fec28e89fb176a216418480d9046e180c2d882c505be13bc252877b1522024c40440d98e821cd4156879305d60b14277819b15220fea054c5070df6236c62c86f100aa336c11b86b9085223cc47483fb0dc60b345da872e80cb268446d86f10bc60d9407e8a6b0f9e2adc5448055046e01940f3886d18b22794303406581fa269c4d085e30de229ac02a8a89156e1f5c1b98d7f139e305405488f300ca08dc1568365033602dc36383fa80cb267403284f1014a267c213827881531afc35c87f50ff234b43b48cef17160d1c19d8b0b108a2b4c2498669169a31fc02f89a7170a1e3c27d88e9127a1a4c27484d105c61f841f082a90082301c5aa8a2b0c36167443d86cb141e02a42c340bd934e268405e82ad0a720d3202cc465134e268401284550f2a20ac0c0821f01fa25bc4ba886f09c900d64d389cf018a11944d085e311de1c242b884e900b2273c2b884f3055a268405e80350c32129202cc0d90e421e0422a87450e761d0c52f805881b3273c396857109d21194438884b061a117c378826311b62dac43c84790b6e1d042e740c5889e269c240899e818731a405640bf864610c416c853b067601345ea40af934a00bc36585e309e217ac25d400180022692056cd030ed2319a000c001133d02a64b3819d094902862b689a312c5026e46d84df0a0901964ce86cb0b91016662c84a080570c2c460401396ea1eea004c135173a3054353887a800f063c4cd4001832a1e6400080091342178c46d802f00b21b2c04d8007002625643fd8a790ee215f2003c059000e0bb400489a10002178c02c809b11b624e43cc899b0056162426785bd0fd207fc5fa8ab30b9608dc2218055140603f2003c48119ea2684000800911b6178c49c879913361094240809d0de20b840038a27049618bc00184a113d6204c33587d31066019458888cb118e087410d81a30cfa13dc4288b8e8137219c003406589020efc385857d0d46235a003c9a1000e2194053405993420004017800911b60adc2f189390f32266c015899d080a0dec1528bed0f9207d4409809d0de203f462e805900ca01bc3e18ce50b060692032c99b005600044ce8799056e10140048bed03ea3174378881312721efc1bd87c90096268446d85e30902047c588887f0b6e19b45228a8f094101664d08065148a0152015c9a1133600944bb8180802724e40788a850f8500264d0899b001200944bb8180801300040048013056e26844cd84050bc6282c5f6844703ea00ac20d85a0805700ac1ff8001056e109400480131336350c5f683671416111c1bd87c9110a26842f1879909020ae45c18b750fe602d40d5805100b20024000899b14160adc1bd87c9110a120415c8bed06ce00ac1ff8b75016a06ac02882df088e172c1c589a1080a00bc2f18013084a350c5c187f303ea1e6404280a913d2034c04d87fb165612845448283047e036c04689650142268448589091202241438c85ab0af6029c57f87e681432b5432f85ab0b86001c2bb862c813726843e986771216242448089050dca1c642be80a70e16126a02cc1d5046e02bc30480d30c62235c5c3402b80020adc514401393420adc09c84090d66282a004c001148a267400089a113360adc21284810bc600240c7865712961aec6a18a8d12e625b4482891b121e2cdc4d581050aae325461d843b05a615f438586f9154a04a40c64009934200240828d7f00021fa46778c15005e2674585845f133606542968425172e29040098d2d0b2e340c3b48b1b17160abc1bf871517aa2b4c63f84b310aa1de43348b9d00be0b443bb87ff14562d5434b8953193e23246858b491906094c45a88a117d60faa004c9a1133a1b2c004890b120a1aba004c02b00021fa44d0802f133612040ca8a6f133a178c22f86cb09fe1ed40048481032a29bc4d0899d0bc6001c3da8601134226742f5850080131abc4b9890504320024378402b80020adc212899b08be065429689a1133a1fa40178737090229bc0098d2d16161da467785971a06305404d845f032a26844ce86cb0bc613fc00387b5045201644ac87b5133a00ac32f826a805728d44ce86cb150a256422f802b04d5016602c810b020e128c0138d38813735fc5cb8a4116362e2c157837f0e2a2f545698c7f096621543bc8669173a017c1688777198628ac5aa869712a6327c4648d0b1692320c12988b511422fac1f5405980b2021455b8bb509d620cc3fb87f90bb901664ac88ed0d3d00ae2d5849d0cda11aa004c3ff06b607d411b8109156e29ac3eb81d502161fdc3fc87f516ea0e2c2ee81dd0011004e4d0899b004a25dc33381a10cc209f2003c919123e1c62000c013173a001c58d88d9133a1fa46778597032a)) (q (ReplayFast.packedGroup 6 0x80e05c8cef0e6e305464f804d173a092c4718503040635fc4cd86550a8a2c2c4c2425f93421eda127c9a10f6d092e0268b9d095509266818654825726145b986548173266c05c82310106035405e8361134227d42f186bb11b616ec0e6812b133602e41188083134a0d84397816902b60fcc27e899e8257267427886cb00a61b84436884d02d2056c095822107e61c945eb42339a161c4a0fcc9a5055a1ec2018c0311339067e4f688c481bf1da442140c791322312021c78911d2010a060c1cf1a5902e64cf80b903f21cdc6598c15009a2e745c5834700be2db44d085e30d7603042908917086231fc4fa824919c20a0c04981f30d8a266c14c8b37133a0b6c681889f154234b458e80b917d617942868461161635fc12f824f046502e64d0804d0d76030439b8cb3182a2e745c5834700be2db42908917086231fc5f585e50836266c6b683d5035e2c2c27086a7135e338406a89f50506020c59b8299133a2c74550825f06c202e42d1846101be35fc62d819e818303544d0824b0aa6288427885570bc6266c426836113ea1aec05e805b07aa236c04185bb09a607442708a830c2602e426886fb00aa08840db81bd018e0304236424b934a266c012824a84bf1b0c4cf424b849626844cd8361009a26746818d2d15422c745ce8b8b068e017c5b688e30e2a1a9c3d28c1518fe20b420d8cb307aa06bc039808308c22c2c2708a830b4635fc30e80b919c2227c06f8c5b049e06f45ff8c0317d62232127c9a50e6e266c659889918da23145aa8697127a085c0208c831692342c3e589cf0419092e4d0899b009a26746818aa1163a2e745c5834700be2db447187150d4e1e9460a8c7f105a106c65981af1616168c30e899f17d6338444f86c30467340c6968cb3113231b44628b550d2e266c68183611a5a26842f1841b0e6e02f41ea81af00e6236c04184d308c213842d186370c6635fc05c80df01ca316c49e82170082320c5a48d0b0f960834441809d0de212843a6874513f20bcc09c89f283fb101c15683fa83630eac171419f9a5a1cdc44c883d169a24f410b8041180e2d5468188c4831f2e2c353414b933e2fac4da41239402048a04bc08303fa025c0118ac9074d048e447805f0f8104361d88d7e820b2e2c1a38bb100be2e7435389c10c7503ce082811d104d03b636585e3109a286c214899b046616342ed80ed01e6143c2ec81290592001441440ab846e2cda032cb4d0245015e49e810c802b015c00a88b3049d015e0ca899e802b00540ca899e802b015c0328015001a004411e40658402267a02bc14b0ade005646d85d31ada1c246818065193e1cdc00a80571a5a30540268bd50e4a26f415b8cb3033e092c175818f058a33bc3cd86f10ed22844191833b061e140c48b8669169a02fc63f883114562d541d582170082301c0558999094216f41b881b08497258c4cf802b178226720d8c3d105a614c43f5419f8e4a21844ae4123927a067a086c8e5042d01964d0899f032a00bc01a401593360be44ce80570e4606c417f87691a0633bc16f84a3009a097c00a8d6d0e6e2f5417c8b1d06fe0cec187899b133a2a8402b8d2d182a166c659824b193e140c48b8669169a048c4cb8b8b00ca341c5858c7f021a08720d8ca0b01160d44427872c802b1c8c16f805709ba236c0d8801506121bc413f41b1836230cc251427f9336212c13f875112c607d41a642f98bd6268217ac9ed14fe00bc659419f91ee085a0c7c2ff08c6067c0c742e38082085a170c66513350b6e546861e814302844d241cd82c60732124c04d0491094e026853a81ab269406a899a842f094c10b82fa85a320ac4754187830e05bc0c4884f13e50b36157898c835b1f6c0d642c7809a136a15dc67913490ae64ee89a4841f083c4cd42b59272269a159c5a51335043608682608563122c6424035806a266a015c02b13350aae15f85ac855316244d3429d809a261a081c10312fd01ae03589a6852b19fc4d342939296269a147c46f134d0a160ca800117990a0e3f289a684ff00044bd427d92820e2213cc7b3133509de186889284eb26744268c77064109be5ea886884c716dc4678a9684c32e7435483dc84a7094c1f0425f833e128a12ec30d112509664278819069d095621483fa84a70be400082a8806b000401a424f800218aa125c001006901660008058815f02bc4d34241934e198462b423f934e18d40fa893905621ee211cc54d134d015e0008056808f000402341338266269a01ec001007908ae0008432843f00043d1421d8002112210dc00113b5085e00082e282db05b44d342138e7a269a108c64d134d081e3cc89a6840b0a544d34201800217120fcc0010895016e02d89a683e722c44d341eb92ca269a0f4c353134d079e22289a6822f045c4d341e5800217120f1c799134d07863cc89a683bb1e644d341d18b66269a0e1c799134d027604e89a6836300042df41ab85c2269a0d4c0011285069600081c28347000444841a198ba269a0cecbbf134d066e0008b3483332eac4d3418f800220320c6cb13134d060e0008b3482ff17844d3417b953e269a0b8c813134d0576000833482af10dc4d3414f8982269a09fc4d7134d04e627b89a6826f13fc4d3411d92a2269a087c865134d041e48689a6820b24c44d340f98f32269a078c957134d036e33089a681b3) (ReplayFast.packedGroup 6 0x3c15d89a1133a1b2c278884d0b0202342ed814f0ed2340c13b818308ca06546bf8cef13361cdc019807503e2202409480270ec2189407684a102b5059e0f28125178e285c5c581ff038206ec0df82af184a26240a584a70ef2300c33487770ffe28ac10f8d0b101e0e2464f842515b2143a0adc7b9139900ce60a8beb16360dfc19d899f0b2e2c3c63f835f082a1de433481a31ada266c0ff81c1037630940198c9f0efa28ac10f8d0b18d2203c53f8c0319662914253403386ca00cc0594155800e0adc21285ff09022684522841b1356275425882d30942065c37d86eb092e0804592414f85fe0ebc4cf413b9a5a226441e8b4d127a085c0208c0716aa340c515411b965a046c1de413997160eb2095c16f0fe6015411b8ac88013017c00441178ed2324206fcd0301bd044e5c5834700be2db206bc76901ad041e19f815c82030b2c09d40e999de030a06ac19500b2266a027c84f109a01264ce824d032a0054024825107bd012668d819b0902109c0938b2108b62ce41e780d30092013c1648101040102e66598a7f1ada226405c874716aa2d346038945042e1b0453b8737188a225405640b99a0628aa039c7210de2059a021cc150a060b5464f4007934a2684021899d00e6001c08b4073820e01cc38f87231a5a010c08980d50172321402689a1133a1b2c2788d03109a220c3ae8c53014a30ec37d80e9048a19143134113820e01cc02180b901aa220c38f87350e62321402689a1133a1b2c27881990fae147c2f78aaf048a3014313823b035a1522083c0730e4a05f460a804d173a010c58d886b00e6035405c852b18fe0dfc29087691a0623bc6bf87251a5a33bc39b8071053a23d4203865480e701cc06a805a80e702e406a8c85110630ec021899d109a01cc696804d13421b2c278875d04d2041c20882ad04a9041e4ce84f1141226844438d0311a603a605c8cef0ed21cdc60a804d173a2c6c43588e3193e140c4d089f5133a2c2c36584f1109a1d741478c85110630ec4fe8d7f17d614ac63f865501d227545988b2f0372044c2b28599027207a451c407381aa268435d85e300e6130c20d8043133a02e464284f1109a220c61d84c480e7010c4ce89a10bd616bc039841b0e02213423a8a3b058212c2039c9a10d96029c1f1404381aa220c4d085e3133601cc0aa8043004a001c39489a6808702e402181070a4601344d086bb0bc601cc2d78b7b15121bac26180d5029e056460a8b8b068e2ec402f8b9d0e4e063c3d28c7f013a321420d8d2d0c82152c0ad85c70e4a04ac0c3819c82b7266c696804d1342010c20d80b90d76178c03985af09861744083852316f62a2406a814f1afe12c45858c15173a2e2c1a38bb111c6017c393818f0f4a31fc19c8c85154233bc39b854b0df6171c51d8b1d0c3a340c32a40739342010c03981070a3e2abc4d080430a46035435d85e3058a056c338810682b72dec54486f702fd041e06a8043020d05664d080930d9a0a52083c0b9190a1f4c4d0841b035e1282038cc85134227d435d85e3055201cc37881e311b616ec38e851f03da19cc136822500e1010e06a804280c329fc6348d0b169224bc641821b128a1b6443e82168087220c0268b9d04a6305412780430a5631fa021cbeb00c2104406082ad07e6179c4cd81cf0a520d6405c87691a06266c1b2803b154233bc0218b551456186c58580e9163a03244e640439afe0fcc05c8cef1a061cdc65982d5122e1da4334837d133624bc117893d042e01046038d6d0de2321461d884f13360d9401d89a113ea056c04980431342321461d89f5020e1aec0e685bb041605640c5852504b5010e5d1818710ea21cc35d81cd02b2010c54489f3126a1b1433a8a0482b71bc464289a113ea20ec13d865d10ea21cc078804281d33054026870c808732144d0809d02b2010c0744061817232140c48061031202e46428c3b0e46056c4d081cc82b713745eb406180c205cc0e689a080c306244cd80b91342321461d804d173a018438f8aaf0bde056c392842910b9056e10181ab081233ec0ac815b03161d7c3658b0b054d080e0268b9d04a61c9c60a820318fe017c3d242038312268412f89f5018204ac5d1871c83170b4c25086eb091904ae05c8cef0e6e305464f804d173a094c47185030ed2321461d8d7f01e2047409589af1a061952095c733106a271a030c18901721da412f8d7f193e03044cd8cef182a1cdc0268b9d00c2286c5f5842d0a06062c4268b1d1a060dfc4358431161631fc095418b8172321461d89a1098a0732030c1890172321461d84b11336097c6bf80c1182a01345ce806114ca2c74274886b11b212842a587d303ea2c2c04282a7138a03740c587a518fe305464f804d173a238c28180b90ed233bc39b89af049106264d0818917d630541258c7f0ed2097c06085e30526340c1014189982a092c63f89a10ed2097c64289f50182024c054827f17d60a0c05c8c3b0312013454489a10d76178c39284f10d96213444385eb166e18b450485690aea091c2e186d7058a1b8c28a42839a06080a125c04d173a092c295427f97d602e467787371966305464f804d173a092c4718503122e1da441880d702d6321461d825f1afe030413f89a10ed2097c060804d081223d44dd82451a06080a13fcd6d157a2d3449e82170082301c5aa8d031455)))) (q (q (ReplayFast.packedGroup 6 0x68c0a7802b1ada066c23281951afe340c57c8044808f05bc0b1816b0d9624842f189250b7a10a456d89630ab1011660a8b9d07462b4c63f89a10d96267c36f876919de00d42498831109a13c43348a2b05ee2d345aa8abd00ad01064cf848102ba066c0ca89a11336073c1a482290bc6016201ec99f032a2be401a402b933626744cf819b08ca053c0ca86df001e268437888db00562f1c47381190b7a07140e584950bc61fcc0d980bb11a21f5a015c99f11b6266c4ce819b08ca065436f800f13420804016802b05de0b2403f8a670c8608dc1188774805726744cf8195002a0804016848102ba0c2c4b18c1500422f545ce83a3163a2b4c63f899b1542068c6b6819b08ca053c36f8d7f0ed233bc6818af9196600d4249883110121cdc64f86691456102c0158163088234b410e8b0b04c100ae3788bd5173a0e8c5698c7f0ed233bc2508c5b177a2c2c69682610435008657c8006802b053c3b48cef1a06267c60a89a1007a32cc00380150e122f545ce8195074600d464f89fd133a2b4c63f8831145600ac69687951612210439084f30a0e178c0108785029208ac1a280d080571da46778d03182a2f5400a8b9d0016140c39b89170cd22c744cd899d1542267c5aa8697005602b46348a7f16160982015c5d307e2085c020802b072500f615b82288067327c368860d180500ae0d18d6c8053178c35d8054801f26842f1899f001e0002010c6f111b620ac3ca89a1029e210438488ef00e61c8410482e701ce251c03685df0f0e1172007c0210346007463e8737090233d43b48cef1ada06546818c1500662e7401e800f084a04346598007006a2f5464f83a305b231fc4188a2b0099003e0ca8033007a0494100802b12c62e745f58737090233d43b48cef0336116c56f85971336340c60a89a107ee156442e800f00522e2c58e805f068e331c43588d912561e944d7852118121de43348047076a019c1bd8044809b30542168503122e19a4205893d043e085c685804118d2301c53f8b5502960304089404780be00840d1801d18fa1cdc24087690336116c6b68195133630546bf80471966001c6708bd50f22016409d40478042007456f837b00a2047c1e780d2808b011c17482dc807b01340198b9d085a06945ea83a305b2305463f8415133e12040ca89d303f600f40cd845b15be2d1c0a7876900d20c2c6818cef133601140078b1d10d6052c3bc866900ce012c2eb828716fe02c41ad83d280cf1da4681899f0336068c6b68195133600d44188a2b0816019c69680c100b1019e4cf8195182a001c01a8bd5193e052c10e404d933e12040ca89d303f6066c0dd81c11336116c0d486c715c22e82022c5e715ce239c4b14033933e12040ca86b700d20c241858015084e049c126803d16721db40228988801f00044cf848102ba003c0938a5d057600f454d400f973a10b4000899f0ed212045f58c1503460574015800f06920ab415b8bc112c634b464f8cb3000e35fc5e383e50a061dac5e48bd517161a9c08282230171003e4cf818308ca068c0ca86df13421b2c68188db009a30545ce814f133e068c0ca81831342000436584f100662e2c1d6852b18fe2d1c6b6876919de003c5ce8b8b075a14ac63f83470a42017c3bc8a0f135d003e33480670002268436584f1133e060c232814f032a1b7c22d8adf1336120457c800f020e01bc0948125180a08043b78767004e177c4e68401196901be4ff89d3079e07040dd885280cf001c01a883117aa327c515814b01aa102c696821c8067267c240815d032a266c2b5885d18920a7c10081290556033c0658698801f2fb415288370f7203f43fd86f1151203343134001933e12045f5814f19de30544d0899d16361b2c1bf835f001e156c6968b0b00662f542cb81a30306057405f8d6d08ca09dc18583091a0631fc3b48415134a000450382b7148a08f45148b8b020a2e7446e805f0e061de43bb86690ffe2d345158b55009a35fc6038945042e0104360827914ee0e940614001934a2c6c1bf835f133a26840078033017e305463f8415109a053c3b48d03133e12040ae83090616060c0d18d6d08b60a140ca8bd50ab634b4677899b006a10d44188c9f0cd228ac39b89fd169a2d546bf8c07128a01bc050800100cd01be659886b02960182026c84d11de1c24037836f058230c2019c007133a2684007855b133e053c426803311de1dbc3b98767134a291415b841b054228a44d5804d05ae0c5c4a68755071a16ec1324033933a2684007855b0aa6155c4cf848100662692026c99b0a520b445ed82c114a900ce4d086cb009a13c43118129048a2134003814f056e00cc0268215115e11d43404033954a1c2c16b82d117b60b042588bcb155e2914514822711ba1fcc5388920801f267427889a10d96267c240800f134a23bc00a8623115e26844ce824502ba09dc0d38b86801f26944ce899f001e21344ce84f113421b2c2ed8007056e10942ff804d0902053c0aa8a4505be106c4d589d507c626dc25882d30942065c38f87010dca1e5c24b87f10562326c3ea829b052e1f4c41a88330cc607da007cd7f16360dfc1af899d09e22684365899f09022fac0a78cef182a2f542cb81950346060c0ae833b161e35b418583091a0631fc3b4884d082a176c2c0816717aa305458d82bf02a2052c4cf848102ba) (q (ReplayFast.packedGroup 6 0x5644d5843b007a008c1e2847b01ee044403f8077066606cc0a44023933e266c0848b75151603d41b0808300461a1a009c99b133e054401789a1056e02bc2f180290d9602e4084842512fa004c08a807f059203dc2fc82ef165a0c5c385857d094224941cb825481eb02e43e98085073a076a01ec99f13360fec2cb847308d2069467780f50079054615b82b8815f268401780b902fe178c01480af029a09aa017c9a5005e26820a7c99b133e00940418361072a0b0c4b4808d033d00de4cd803700fe31f201bc99f1336028405c8231006e266c05080b904621ff432180d30b4e31f201bca6718fa309401b89c281e303c401486cb01760464034815c8233122408c407b9336009403d830105fa053a09cc705095d02ee05d8256823b340c44f40f1804a267c4cd81ad1ada269415b815117da0a9408e8cef106e034c64f815501e21ff46bf8a67184a00bc5ce81390342269209ccb8b00e20f9409c8bd50e4e238c569800911fe06e20d6c0251336267c4d282b7035a02e405085e304322fb4271839d072e20dc37880f101fa2adc4b88054835b06b44d241b5934a0adc2f18425018602e42ff82d109c626ac20d854a829f266c0e181b4820726fc604403d90ba2e2c0ef8c0903a206e2014cbeb133e266c58589a5007a165c4ce8aa1163a040c0148545182900a60148b8b134a109415b885c805306a44cf80251336072c0aa8597163a0dfc585863f0e2a2c3c4ce8aa1134a00f40818c0919de0dec15b8425029e00a40e787ff022e1da418984150ef2340c3348b550d2e35fc01680ad005e017c5ce8517101e0a9464f41d18a8a3052014c0a119e6217416880fd0051073e4cd80250e96327c1b2843e83972694012899d06f60adc29b41c596aa00b20dcc7790371070e5e3899e8383057c03241bf8ffe01920ddc659133d06e63be80658352035c08b8064835b00944cd82b706c22fb20d5c99b0766267a075c025133600441b08963058603ac29b40138026267a0d4cd2d004b00944d041a78eee330a0d2c3971ad901ce4cd80730605068e21387c483430adc212885c833f0d444278b5a82df001c15b842510b903964cd878b09be05bc0b180830bc613a431a80550a1208dc07282b2802f266c21382ad12ce1ea41ae40119336004400b82bd15dd067629d86a50759060611b86ac80df340c06f819f00c90096012806f0301066e02f8bd5182a063c3c84025933600944d24199832e1aba0cac99b03aa0cc411b8bb2831b035407d418b8eee00bc44c40978dce025a0c4c8890eee1ffc369418793da1d1a0c1c001048105fe00084ac82f7000411f41798002070a079c00101e50566000815882e700041b640af800202ba038c00100e105c6000823882db000415a4133800204ca0b5c0010ca9059e000839082bb00040b6415b80021c3a0abc0010425055600087b682a30004108414f8002081a0a4c0010409016e000805a827f00040f94137800207aa095c0010c8e269a091c00103d1047e00081e6823b00040f0406b800201aa08cc00114c503ee00080fa8227000441d410f80021522086c00103b9041e00081d0813b000404e40638002018a082c001035503e6000828e81e300040d040ed80022a4a073c0010319036e000817a81b3000444940d580021c72069c00102e103460008156819f000409f403f800200fa066c001026d032e000811c818b000408740c380023212060c00101f102f600080f08177000406d40b98002220a058c00101b102a600080c4814300045ab4095800202f2049c001107d024600080a8811f0004049407580020242039c0011496269a037c001053101b6000882680d300040474067800227d202bcd7f00ad00d6622803480c31dac3a580de80b333bc3be811680a3340c462401f9afe007c1e48c7d1ada015a027cbd5133e2fac2cb8122809b20444cd4049933a14f41c185cc808f058c46d85e302de1fcc02a85bd0c15011610689488083327c00787d10f9900f634e82a6806b1f34119402d9906251447c8216805732cc64f873714fe067a010c02f10d500561c9858f1362085a007cc9f0da21f34017820c80032694000899f000e065401a8737193e053c3b48cef17aa340c00a85e7182a266c0cd81a300d235b452e856b173a2e2c02c83e50016017c1a38d2d067210d45d886a70cd221ec5a6821c8003267c240800104ba0572000c015001e179c000400f933e003c01580210006175c00a848102ba15ac15b842511be066c23281950bce266c1bd81630de20b4455b812a80570adc4cf8481084a00540ae856b11be066c23285e7001e266c1778b6518b208dc270802b092a273405d81f50de22ada015c0150bce0002010c4a1004200542f380008043266c4cf8481033611943dc8cf5056e306c5f64015804215bc00a899f090200840ae83090616068c0cd8465032a1b7c5bc870b051a266c39282ad057e0d0c4c4804f009205e43788b171422275a010caf9008234b40a787691a06008400a8b9d00560f94677803d193e2f5402f8c1517160d1c5d886a710f61df45158b550016140c3b586691afe32cc39b80608057266c022899f005612040ca800f178e080401682ab0196033c04a4045933e236c4d0802b0d9612040ae830b033611940ca8045008e2f1c4b189a10452131a022c02117aa01046968015133e) (ReplayFast.packedGroup 6 0x2c2c28b40198052004c6778737034e0062014c02f173a03c458d88d900be146401387a500262694001826f02de01c2013c99b01e22c6c000801b003a29040178b9d0ec500664cf899b000635b40098cef02aa35fc05c8001009600640328c25030604140ae4013933e266c000804b004e004c4d0807501560d840418a7a804f267c4cd8001009626842ab855301aa010a011c9a5056e109442e4013933e266c4d0800100961b2c05d811900d20572000c0130002000c03889a5056e109442e4021800601c44d282b7084a2172009c99b182a2f540178b9d0746269400080031342055405c801315a631fc2598d7f005221342788cef0d9635b4078814b0ef2008c0108bd5000231f462d899f133606a44d2802f173a26840788b1b15561d8c03f8d03182a0e8c001801315a631fc2598769140e165c6778d6d14e621ec58587790cd22d345f587910eee218c08b8b55002a03a436883a50a9e327a010c1bf0e961ddc0108c9f03361f8c02d8365007603bc01881230fee09d2011c9a1017200a427880f1109a0284365810f02b602a4018814302b900864cd80a1005e2e743a58777193e066c378823100761232009c9a1004203c458d4001804a266c4d085e3134a008c1b082b717da04b403a8027002600a4365800304b200f404a813f0d7601ac2dd81cd11b6155c2a986e70dda036c02080010cb6269a020c10705a60bac11082c30c2226b4269403d8006004c01e85bd026500f6012899f1336004c4d089a5056e00a450a83250106178c365803d05be042c0668553008500f6012899b133e26941b082b700462684013803d084a221450a82591446020c2f18c8b0c960bac09285ff008200944cd899f06c2269415b802313420494212834f00e601d4009846501262cb40bf82d7076d01064cd899f084a2684014802f0d96042c0dd85cb0132033411a85d7014e001414383d3008204e41dd4043800604141b1403d804a266c4cf89a5056e22141b08a23010604b44dc8161046226b42ea836916ea192c0b281d88047268401486cb017604644d080290046155c02d803e8047266c4cf89a10026008c021803d0052020c36588010302066403382df007e025c02840679336267c4d080130046010c01e80290d96060404180670bf60142033c9a1007a00a43658181004e13c40a740519336268401483610d96214c43680f100a2162c51f80050b26236c62c4051934213c40144043804a267c4cd803d1342004c4d28027056e00a43658bc700f6010c2ab816d0226016c01f4043900226b40cb82c30eca1a3c427808d09e2160201ec5e31341009e01280111349008e03380950225004e012899b133e0d844d28a23016210944d08029018a02a405382b70d9600444428af115ce033411b8aa90d7602cc013864b1916021c2fd8ab313a206ec16481fb08e20f4c14383168007269400181971342178c01480130e32154c08c4013933e06a4012899b000600bc5ce89a101e22c6c28c88e311b20adc0578c150ed210946bf821903fa159c2718c9f031e140c02f87a518fe1dac1c683170512192c013803d0e96004c4cf899b005e0adc05c89a10052000c05784e312fa30540788b1b043210942b38b8b00be2e741c683170512192c013802313362e741b08083016606dc0cd4023961617fc04780910142008c41b80431336178c269841b02f5010e07e8459091d004e08e80130da21b540288b550d2e00b4056827d19de0c74488403d8a3226ba011c02505ae0d3a001c99b005e2e744d080f1163630540018231031e017c01e80251336267c0178b9d134203c458d80030462017c60a80290d960adc2f18237019a2c2c2a98557171608b421280770046019c06180f902b208642ff888500860de45458beb062a16ec37886c30c7a035444540778006004a020c5330ae62a243168b7b0c0a090c60e403d8a3226ba011cb9d0335004e4cf899b004a30540178b9d134203c458d88d90462017c28c818f0f4a31fc47184150ef21da43bb811d00521b2c15b85e3046e03342a98557171608b405c81090b2e028406a810f165a02f4065801317aa019c07c81c9037a106c2dd81af11b6082c38388850572010c304828b01a60de4319867d069a0a0418c854a8027267c4cd81a9015e25f405080b9134200a401786cb0bc603342a9855701aa043c5968b4114822fac585805f01e22c6c60a84251afe2e741d286d500a22d5434b802d015a07f40204003933e165c001802513360adc442400380060de424287371336267c60a802f173a26840788b1b11b20adc057804315a631fc4be8b411482008a001c99f1336042421282b702a22dd403b899f133600bc5ce89a101e22c6c28c88e311b2004c02f80af12fa006c52087630f4a305463f8415000604240a88b75056e10942868d7f0186138c1fd89531616106c64f84a1007a064407a407780ee109415b83fb073901de0eb839707f5010e01285370369008e4cd81a9005e2e744d080f1163614641bf8c150a421d8c0278bd517d602bc21282b71afe138c1fd89531716066c64f805f0eee01843688b0b073a27b402083eb173e059a009c99f133605440178b9d134203c458d851911c6236415b80af0bc600a43658109084a25f42868d7f0026019c06180f90086138c1fd895316162e2c0c7841b11ba327c166805f0d76))) (q (q (ReplayFast.packedGroup 6 0x2094580404f8032004c00181a90002001c4d0801100ae2e7400583a305b22fac0aa819d140230244168d7f0ed2340c677866902be28ac5aa869702e602b407f838900a6066a010c99b000626840d480070032004c00081550e6e35fc3b48d0305860b7c0108b9d0022017c1d1800b05b22fac5858103033a20b402780a11342016c05c801101f602a4011404f933a2c740268aa10262013c60a8c0319c20614636889914562d5434b8173015a03a43e581ab100d015e00c801317d60674500805680cb2684050818c80af151460a4005933e004c00c8007000226840d4805b02aa0f1c6bf87690172340c5fd8267013e0bf40f78beb19de10a42138327173a00441d182d9000a05140a1872309de29943c6819d054628043fe8c0902ae20b43a0873f0cd220c41978a2b009a2d54027869701fe02b40b94005933e02844d0815517f60f1c04f81ef084e004421482fd00b6001405c803f023e03cc0368063077202f428e8129134202e404e85e3151214445a784fb0d261b8c33e815680ab2d5407480518d2e05ca025c155134101260098347067630545698c7e805b001c0098b8b068e0cec5d88ad3173a00b413740459336267c003899d163a2a8428b40438002000c63f882d03810106003801303563054018814a807b02c402b4031971604d2016cb8b0d4d009e0018001035231b41c4818916aa011400a401d8032000c0098001004a2e2c58e801d005233845f58327068e0cec16c882d133a1cdc3b4805f182a341c0138791027500a60098b8b055e052c60a40279342266c1b2820f0bc631f462d807f01ba18d44e680b70eb1008e4d086cb0176057200ec01306fe0cec5698c7f182900464cf8023006200445e3803c802300944cf80190006004c0d489a1004e1cdc5f58327193e0c8c19d82d911fe245c011803100fa004460a8c7f1792037c03a80ed1afe016c05c802d171617ac0728135029629fc4f680290c1a109c328801d1ada041403780a7058a14bc55e40319342267c000807501da016c016884d01721b2c27880a10eba17ac0178031015216c40688093041604a459683cb077a04bc214870b014900be4d0884d0bd6041401840238032000c00081a91342004c03a80ed1afe009c01687691a061cdc5f58327193e0c8c19d82d911fe245c6778041004600bc418816b163630540a58b0b033a04846b6827900c901064d080010352004c00c899b19de01d40768d7f0ed2340c5f58327004e327c191833b05b223fc39b8b8b00be1614604816b0a8a3052017c0191342000c00081a90026267c677807501da35fc3b48d03004e1bc439b8c9f17d60c9c60a8503122e02fc011883102d6052c2558b9d024e1d3c1268d6d02ea00dc032402d934200644cf8013000206a40138737193e2fac1938075133a2c741bf833b05b223fc0168023182a340c3b480ed1afe2f1c017814b007a33bc0b5403d9336267c118808300fa03aa017c99b161618fa016c0190026001c001899b004e1cdc5f58327193e2c741bf833b05b223fc48b899d15422e2c1e682af1616341c5e486c9009e29fc4f687470053268400181a9003201d4681811701da2d546bf8697005a00d46018c14804f305401380bf18fd009e00081a9004a267c003899b0026006400189a1055a009c677812d010630545f58327067210d41b280750a520c1c12c80111a060c9418c876901da35fc0fc8b8b00be04d40a58ce1023a00a4003802513360044156812d03f2066c5ce8651114d00a66368899118a2d5434b802d005202b46b688950212101c47a898b03fa10045ce8423007a2a841ac8b75016a0b0c0178b1d161616d201ec9a10032004c0008b9d0bc6017c60a899d163613c4122864f161613b2014c025133e266c1b282590106301c0d88d8f1b220f6c1ec803d06b20df453380290c2900f64d08d8f1b2223342f1808f0122267427886cb07060124190868b0a660152017c99b06ca03245a84029845a08d44c14027803200040098003004e30545f58327067210d45c581350296057c4cd8001000e00644d08013035200a458584f101ae30545c5813502960d945f58075011e024408b80ed16aa35fc34b802d015a0e240cd8c03173a262c6b680651b1e364413c8383119a1b2458d820f18b6058c3c589068053000400989a10352035c60a805f171604d40a58075022e03b45aa8d7f0d2e00b405683891a0e1e42013c019133e00940d480010006004c4d0899b182a2fac1938339086a0ab4050808f012208c437884110076009c0a5815f01ae00a46bf8bc710920fcc5ce8147005e267c012899b00020ab420883f3028e2f1c1b284f1007a014c0a08467069a021406c812b02fa1dea01ec025133600ec1b2803d0a5203244e6403d9336268400086cb09e20ab420883f30be221244e788f5052100be060835d022e12345aa82710d2e00b40568389009a1e42014c9a102a9009e15688490a75008e63f8c148043109c328801d8f06267a00dc99b133e04f45e3856d0346258c1f6833d02d225e200cc597133d004e5ea80078002001a001ccb300032684013802f173a03c458d851900be000400180130041000e5ea887b182900060178b9d01e22c6c28c88e311b2017c01387a5005210543bc80191336267c5f580130006008c0388b8b01e22c6c000801b003a290402f802f173a) (ReplayFast.packedGroup 5 0x1cdc64f8c1506460cec1898503122e35b44ce8b1d0c7e2a840bc8ad318fe2f2400c8d0301be1da45a6801f021e008400d831e8043000c4d081a9133e266c3b48d0315be00146b68a7f05ea28ac5aa8015007a03a46c78d910cf631f41b0869507ae299c11682350659007e00989a1133e06a4213824d182a2cb459c81c70296022417a82c914562d5400f401982aa2682007c127133d00364d08011001a028400989a1000606a40088005020a327c60a832306760c4c28186f10e6e35b40bc82e11a0602fc5c5803102aa008c63f814b1afe341c5e4806114fe0bd41638b4d022e00d40e2400d933a1b2c004c9a1000a04140b885eb017603540a982c4800b001421386a100262e2c60a805f00121e4468389a100221b2c05d811900d2008a004c001002606a44d087691a06001460a80110062052c5c5834706762b4c63f818b14562d54249818502aa35fc01080ad1316003a002c0071342000c05081a9133600640098001000a05546bf87691a062e7400883a300162fac16c8737001a0ab420385e31616067402b8a01181220b4670802b030a06ac0048b8b182a066c0cb805f18da031c0898b550152008401180ad133a2c743e58aa1095100ae00c8013000606a44d08001173a002c1d1801105b22fac0aa819d1402302441680571afe1da46818cef02be19a45158b55004202b41c48011173a004c4d08c150172017c3c8804d004617ac0a6806900c500860d4892f02e5003600980030352268439b8b9d07460b6400581551afe1da46818c9f11fe245c00680070002004c00c80030352268439b8b9d00160e8c16c8c9f11fe245c5f581551afe340c0d5805f005a2f2402b8c150336037c0158033006a2d54028400d99de19a429d8c1518fe052c53f805900a9002600980030352267c003899b13420284000800b074602e416c8c1518fe20b402d873702aa35fc3b4808308e606ac0208a1d008e09cc0cd8ce1030a236c63680c716aa1a5c0b980350012175c60782c9032a074c198823705da00fc07d84f916f62d943588873168a185c62f400993360d9401c82cf00ba2732002c99f0006266c00c8013000206a44d0873702aa35fc3b48d03000a0bac1cd8bc7173a2e2c60a801100be1a9c1d180490012124c0118b0b0f2233840c28beb133a2c746368899154212a451587cb16aa02b40284005933e02844d0899b000a05541e380b9021200841728079001a0a342138b2d08f612140f7810f015221dc43a80d50e9e2abc5d98237145a17ac26e808b10a6181c4ce80e101c62bd454580a2801b267c4cd89a1032601e4172800d00b602e40088065009e0d841ca807d0d1e)) (q (ReplayFast.packedGroup 4 0x61c01080270ed233bc000808118f9001e0038011009635fc0028d6d0039001e0048011163a001c014802f17d62e74005803115a600ec02f8b8b000a35b464f87371616000c02289ed030e00cc01087cb0da6007c0208014804700245ce803105b2305463f802f0012305429d8012802300140828011004500965c0899a80030094000813a8027004c0a54041835202b2003c0070e2d00fe05082e08017004c005403d8002004c249403b800220b2001c00314fd00e6009859f133d00d6009879080670004106403180260e8a017c00319c100b60018bc880570284246402183522d3200fc1a916a9006e550899a803300ec4cd40178462266a007c365133500364d0899d0d9613c4002805b005d00264d081550022268400686cb001100364cd8013000e0034156857f17160d1c19d8313000a109c6bf8c151ada267458e8aa115a6003c012899d002e0032007ccef001e266c4ce82ad1b1e36441ed83d9092a04041fd400f80862c2c18f400d934202843788005001a05c400780b101ce226c087400f814226844cf800d084e00140b881050de2003c596811b16f2098c38589a10de221340ae8535019e04dc3de809b0941003e4d080a1001a17ac0028171021e031401f801100d900364cd8003035226840508013000e003c0068b0b000a) (ReplayFast.packedGroup 2 0x26940048011163a2e74018800d000e305401e8ad318fe1bc400d80051ada012c02f8d7f000600240258d7f00be004458e886b173a00c40068007182a00f43788017000a35b4007810d00321da40128023002600fc0bb804d006e00ac01a87fb05e20002001cc9f0e6e00b4585804d02f200e401f8003006a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x42000a0a0000040a0001000000004000084084000000420000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x42000a0a0000040a0001000000004000084084000000420000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x42000a0a0000040a0001000000004000084084000000420000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 58, 86, 91, 98, 103, 122, 156, 173, 175, 182, 205, 207, 213, 215, 229, 234] 0x42000a0a0000040a0001000000004000084084000000420000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j17.mp hpred)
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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

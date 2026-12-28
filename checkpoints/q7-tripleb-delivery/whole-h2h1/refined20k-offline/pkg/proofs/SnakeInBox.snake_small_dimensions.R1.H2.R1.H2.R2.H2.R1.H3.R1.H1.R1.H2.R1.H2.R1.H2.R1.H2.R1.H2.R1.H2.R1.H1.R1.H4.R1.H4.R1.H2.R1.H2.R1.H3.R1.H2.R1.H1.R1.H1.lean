import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722dc4c839)) (.fork (leaf 0x1a214426811) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21a432849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xba1540e815)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac31843) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61dc39833) (leaf 0x1368bc))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1da2b45288d) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xc21742681d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1e638c69873)) (.fork (leaf 0x19a2b44688b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1da1b43284d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xea1942a845)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635469893)) (.fork (leaf 0xd219c23827) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x85)) (.fork (leaf 0x1ba2844e895) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ea1d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xba56d236)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd259d338))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1da394668ad)) (.fork (leaf 0x14624c41803) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1d61bc35863) (leaf 0x105e04406))) (.fork (.fork (leaf 0x10210418821) (leaf 0xee19c1b827)) (.fork (leaf 0x1822844e821) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ca1b432825) (leaf 0x12a824))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x10ea1b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21d439865) (leaf 0x138840))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xb255d2b8)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca354628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x10d18f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x116a2b)) (.fork (leaf 0x1021c43786d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722c454889) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ea3646a895)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x11620c05803)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d239464869)) (.fork (leaf 0x1021e43b839) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc357f23c)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5583b)) (.fork (leaf 0xb215429815) (leaf 0xce595242))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23b4758ad)) (.fork (leaf 0x2022043e879) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646b859)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844f89d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b63346588b)) (.fork (leaf 0x1ca1b432863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1aa2744c895) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1e61cc29833) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0b015a2a85208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1161bf)) (.fork (leaf 0x1be17c2781f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e2444788b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be36c6b89f)) (.fork (leaf 0xde1ac2782f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xda1ac32863)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e635c69853)) (.fork (leaf 0x1ce19c31827) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x73066)) (.fork (leaf 0x1ba2744681d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23a473869)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbf57723a)) (leaf 0x17e2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1b21842c855) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x10d1ef)) (.fork (leaf 0x11e23445883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1b435865) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1c62cc51883) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de33c4784f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12b826))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023fc60881)) (.fork (leaf 0x1422644b889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de39c63867)) (.fork (leaf 0xea1cc2a835) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb6565234)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd619431823) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1141f5)) (.fork (leaf 0x14224446889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d6394718a3)) (.fork (leaf 0xea1cc31833) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1b235c698c7)) (.fork (leaf 0xf21a433865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2844f81f) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc6d8623e)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f22e45a899)) (.fork (leaf 0x10c153) (leaf 0x121812))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021fc3b86f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21a432829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d633c668cb)) (.fork (leaf 0xd219431845) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2744a893) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da39471865)) (.fork (leaf 0x1e61ec39853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xfa1742a81d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15a2744680d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21bc2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2b452825) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b635c69893)) (.fork (leaf 0xee19c31847) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x5602c)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1d239c728a9)) (.fork (leaf 0xf21dc33837) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xbd5732e4)) (leaf 0x1ea2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(bitC h 40 0 5 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15224444809) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d61ec3584b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xde1ac1782b)) (.fork (leaf 0x14e29451883) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e32c6384f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfa1d439855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb4561234)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1131c5)) (.fork (leaf 0xce19431823) (leaf 0x12781e))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x11518f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ce394718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ea3746a855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x12222408809)) (.fork (leaf 0x17e2844f88f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc4d82302)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1aa15429815) (leaf 0x122894))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x20220438841) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23646b859)) (.fork (leaf 0x1d61b43584b) (leaf 0x131832))) (.fork (.fork (leaf 0x10ca17) (leaf 0x15a29416825)) (.fork (leaf 0x1422744c821) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d636c678cb)) (.fork (leaf 0xda1a432825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16e27c4c897) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3b472865)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ee3cc738e3)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842f821) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x10c147) (leaf 0x2023e440879)) (.fork (leaf 0x1622a453889) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xee19c23827) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c64869)) (.fork (leaf 0x104177) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc157b2f4)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1b21e42c855) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023c4778b1)) (.fork (leaf 0x13a2444688b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21b43284d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xca12422843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1bc34867) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x2023c470881)) (.fork (leaf 0x1b22844c889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1d432855) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb8569236)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xd619c31843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16625449883) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x17a2b45582d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xe21a433849) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021f43d86d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc8589310)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822e45a899)) (.fork (leaf 0xe615429813) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d21c434865) (leaf 0x1308b0))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xea1541a815)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d236464889)) (.fork (leaf 0xda1a432863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16a2644a893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x11762726c))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1be36c678cb)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xba1542681d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3746a89d)) (.fork (leaf 0xe21bc3584f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xca15424845) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1a433827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x87)) (.fork (leaf 0x1422744681d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf21dc39867) (leaf 0x125643484))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xbc5712e0)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x123816))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e23bc758cf)) (.fork (leaf 0x18628c41803) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61bc3584b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7a0ec1682b)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ca1d432825) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21d439835) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xb355f2bc)) (leaf 0x10e1b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xe619c32863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x11218f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021c437831) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba3544e895)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba35462855)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x14620c11803)) (.fork (leaf 0x17e2844f897) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1021e434839) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc3d802fe)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2ec5583b)) (.fork (leaf 0xba15429815) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2022043c861) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c64859)) (.fork (leaf 0xf61b43584b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7a0d416825)) (.fork (leaf 0x1822844e899) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca19431825) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x112a23)) (.fork (leaf 0x16e2644b893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d239462865)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1378be))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023045f8a1)) (.fork (leaf 0x1021842f85d) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19e27c4888f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x134838))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xee1cc33863)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e636c69893)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc05792f0)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1b21642a849) (leaf 0x124818))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x114a27)) (.fork (leaf 0x19623c45883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23746d89d)) (.fork (leaf 0xda1ac3282d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xf61cc1d833)) (.fork (leaf 0x15a2a4528a3) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023e470881)) (.fork (leaf 0x1422644a889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21d432835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x11b806)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe619431823) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16228448889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61dc39863) (leaf 0x114621440))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17a2c4568ab) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ee37c6b897)) (.fork (leaf 0xd219c32829) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3ac6586b)) (.fork (leaf 0x102a03) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc758730c)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2f45d83b)) (.fork (leaf 0xb215429845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21a432849) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c4e891) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d6334658c3)) (.fork (leaf 0x1ca1a432863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3a472865)) (.fork (leaf 0x1e61cc31853) (leaf 0x118629450))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x10d1bf)) (.fork (leaf 0xc217c2781f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xde1ac3382f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x20238440861)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e635c698c3)) (.fork (leaf 0xce18c23827) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x5b036)) (.fork (leaf 0x1ba2f44e895) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfe1dc39837) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11d80a)) (leaf 0x1ea2d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 42 [41, 44, 34] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822f45a89d)) (.fork (leaf 0xc21642a849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15226444809) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1622b41882d)) (.fork (leaf 0x15629c51883) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de33c6384f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x111197) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ee3bc73867)) (.fork (leaf 0xea1cc32855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb5563234)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe61ac32863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14224447889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61d439853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da394568a5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x15222414809)) (.fork (leaf 0x14227c4781f) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3ac658ab)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x11f88e)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1aa1742a815) (leaf 0xd159b244))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3ac5686d)) (.fork (leaf 0x14622c41803) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xf61bc35863) (leaf 0x105603262))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c22844e891) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d633c6588b)) (.fork (leaf 0xea1a432825) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da39452865)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb155b2b4)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842e821) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22a453889) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ce1dc33827) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1e23a472869)) (.fork (leaf 0x1021e43b869) (leaf 0x13c848))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11e88c)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc21742a84d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2744688b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1b43284d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba15426845)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1a433827) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x20238460881)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1d42a835) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xb956b236)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a232463889)) (.fork (leaf 0xe619c31823) (leaf 0x128820))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16625c49883) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d639c71863)) (.fork (leaf 0x1e61dc39863) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de39c678c7)) (.fork (leaf 0x1622b45288d) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21a433849) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xde13c1780f)) (.fork (leaf 0x17e27c4781f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1021f43685d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x120890)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f22e45b839)) (.fork (leaf 0xe615429843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3d877) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21a432829) (leaf 0x130830))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b234464889)) (.fork (leaf 0xe61ac31823) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13a2644a893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf61cc31853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1da2b44682d) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfa1742a84d) (leaf 0x12589a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2744888d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1b42682d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xca13424845) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b635469853)) (.fork (leaf 0x1ce1a433847) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ea1d432835) (leaf 0x125643274))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbbd702de)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23bc758e7)) (.fork (leaf 0x18624c41803) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1d61ec3786b) (leaf 0x106605262))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844e821) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ca1d432845) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x110a1f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c718a7)) (.fork (leaf 0xf21d439855) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb2d5e2ba)) (leaf 0x3603c0600b115c2a048030))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619c32863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x11018f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021c437851) (leaf 0x11161b268))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d22c454889) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ea3646a855)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4b88f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1d239454869)) (.fork (leaf 0x1021e434859) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 0 6 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1aa1642a853) (leaf 0xced96242))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2022043c871) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1d61b435863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4e821) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d63346588b)) (.fork (leaf 0x1ca1d432863) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3a472865)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13783e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1da3ac728e3)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023045f8b1)) (.fork (leaf 0x10aa13) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19e2444788b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6b85f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xea1cc32863)) (.fork (leaf 0x1ce2dc53827) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1bc33827) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x79072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1dc33837) (leaf 0x128649276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbfd782ee)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xf21642a849) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1121ef)) (.fork (leaf 0x15623c45883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1c23746d8d5)) (.fork (leaf 0xda1ac3284d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xee1cc1b833)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023f470881)) (.fork (leaf 0x1b22644b889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1de39c53867)) (.fork (leaf 0xf21d432855) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb6d66234)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe619431843) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16224446889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61d439863) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1d62ec5588b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be3646b8c7)) (.fork (leaf 0xd219c32849) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xba1340e80d)) (.fork (leaf 0x1be2844f81f) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de3ac658ab)) (.fork (leaf 0xf61cc3583b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc758723e)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1722d44c839)) (.fork (leaf 0xba1642a853) (leaf 0x121892))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021fc3b85f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21e434865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4e899) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b6334658c3)) (.fork (leaf 0xd219431825) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1aa2744a893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1e61ec39833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xfa1742681d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2744680d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c237c6b89f)) (.fork (leaf 0xde1ac3384f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xea1cc2a853)) (.fork (leaf 0x16e2a4538a3) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b635c69853)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x5702e)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1d239c72869)) (.fork (leaf 0xfe1dc39867) (leaf 0x126e46274))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xbdd742e6)) (leaf 0x1ea2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19224444809) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16629451883) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be33c6384f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x2023fc778bf)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfa1d439835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb4d62234)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1c619c32863) (leaf 0x12789e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61dc3a873) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762b45588b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3544a855)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1322240c809)) (.fork (leaf 0x1be2844f88f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da3ac718ab)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x11f80e)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xba1642a815) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x12622c41803) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d61b43582b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xea1941a825)) (.fork (leaf 0x1822844e891) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ca1b434865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da39462865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xb0d5a2b2)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021842e851) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f44087d)) (.fork (leaf 0x1722a453889) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239c54869)) (.fork (leaf 0x10a177) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11e80c)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1b21642a819) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023c4768b1)) (.fork (leaf 0x15a2444688b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b42682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x20230440841)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae35469893)) (.fork (leaf 0xee1a433847) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023c460881)) (.fork (leaf 0x1b22e44c889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfa1d432835) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb8d6a236)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x10d1c7)) (.fork (leaf 0xe619c31843) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1a625449883) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d639c718a3)) (.fork (leaf 0xee1cc31853) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1be35c678c7)) (.fork (leaf 0x15a2ac4682d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xe21a433829) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021f43d83d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x120810)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722d454839)) (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21a432849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b633c668cb)) (.fork (leaf 0xea1a432863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e63ac71863)) (.fork (leaf 0xf61cc29833) (leaf 0x11762744c))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xca15426845) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x4f01e)) (.fork (leaf 0x1ba2f45089d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d239c728c9)) (.fork (leaf 0xf21dc39837) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xbcd722e2)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x123896))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13224444809) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d61ec35863) (leaf 0x107607262))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x7e0ec1782b)) (.fork (leaf 0x10e1a1) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1da3344684d)) (.fork (leaf 0x1ca19422825) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfa1d439865) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11a804)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x10e1c5)) (.fork (leaf 0xce19431843) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x11318f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021c434831) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd212422809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762b4558a3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ea3746a895)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x18620c21803)) (.fork (leaf 0x1be2844f897) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1021e42c839) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1762cc5583b)) (.fork (leaf 0x1aa1742a853) (leaf 0x122814))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2022043c841) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23646b899)) (.fork (leaf 0x1d61ec3686b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xda19416825)) (.fork (leaf 0x1c22844e899) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d633c658c3)) (.fork (leaf 0xea1b434865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ae2644b893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1de3ac738e3)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1021842f859) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19e27c4788b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xde19c2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x101147) (leaf 0x2023c440871)) (.fork (leaf 0x1111a7) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a473869)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc0d7a2f2)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa2f45689d)) (.fork (leaf 0xf21642a819) (leaf 0x124898))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1161ef)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xda1ac2682d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae354698c3)) (.fork (leaf 0xee1bc34867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023e460881)) (.fork (leaf 0x1b22644a889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21d42a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb7d68236)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ce35c63847)) (.fork (leaf 0xe61ac33863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23dc738d7)) (.fork (leaf 0x12e25449883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61dc39853) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1622b45588d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d21a433865) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xda1341680d)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d638c658ab)) (.fork (leaf 0x104a07) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc7d8830e)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2ec5983b)) (.fork (leaf 0xea1642a853) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2022043f879) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646b899)) (.fork (leaf 0x1d21a432829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822844f89d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d636c668cb)) (.fork (leaf 0xda19431825) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16a2744c895) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1e61cc31833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1be36c6b8d3)) (leaf 0x2f0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1141bf)) (.fork (leaf 0xfe17c2781f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x10f18d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd219c32863)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c31847) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x6b056)) (.fork (leaf 0x1ba2744a81d) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23a4738a9)) (.fork (leaf 0xee1cc33837) (leaf 0x13b846))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x11d88a)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 42 [41, 44, 58] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822f45689d)) (.fork (leaf 0xc21642a819) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x19226444809) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xe21b43584d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x720dc1a833)) (.fork (leaf 0x1c629c51883) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19e31c4784f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13225c4a889) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1de39c638a7)) (.fork (leaf 0xea1cc32835) (leaf 0x139842))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb5d64234)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd619431843) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16224447889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1d62b45588b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21a433865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x19222424809)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc658523e)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x18622c41803) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x10e1d9)) (.fork (leaf 0xde1ac3182b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xde19c17827)) (.fork (leaf 0x14227448821) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e27c4b893) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea39452865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb1d5c2b6)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842c821) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb212423809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622a452889) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235462855)) (.fork (leaf 0x1ce19c23827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1f23a472869)) (.fork (leaf 0x1021e43b859) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc2d7e23c)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1822fc5b89f)) (.fork (leaf 0xc21742a81d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19a2744688b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba36c6689d)) (.fork (leaf 0xda1942682d) (leaf 0x133836))) (.fork (.fork (leaf 0xca15422843) (leaf 0xda19426845)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x12c828))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x5)) (.fork (leaf 0x1422744a88d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xea1942a835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb9d6c236)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b232463889)) (.fork (leaf 0x1c61cc33863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a62cc49883) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x13683c))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1da2c45682d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21a433829) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1be27c4781f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021f42e83d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc9d8c240)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb3c59882ca832b2b24412876d15921e240ca878688bb1db4503445b8b62087c2cc4459959615441f944579e0213dc78144559e9617047a6444b9eb6097c7ae44418f8e1f140f1443f87de290a209c8cf082510763e187c103c5106e3b68a06883325dc4da8a7f159d105e11882ca882723340f141f783ee2b2a191c3230619069e0d381e8882323543e18680881f234c0f1440d8f7e2b4a04fc09f159a1aa4567440b86160b52204c59715a5028e5668acf0d52028a203c37506e2077a1ffc4ab096602d427981e4878b0de41e243fd847a1cec3b4873287f7086416a43f985aa2cd416743f591fe2dfc47e43f383e22b2a1f7c97f1302078a1f6ca7f15a50fae4a3894f15bd0f462e88a9315990f3e483890b03d10f161bb81de87872b342e783c1813a09da1dec10f022207921dbca7f159d0e7604e8acd15062b3a1ccc4050806077a18fc8b5063d0e5e2288395916a24aa1c9c3df07ca07921c8cf7d1f190c261848dba87170c246dc4389861236da1c1c3091b690e061848db284cb0994665436d84ca33221b5c265198d0da61328cc486cf09946614293852632f21b2c29319750d8e1498cb886c30a4c65b435f852632d215bc2b7193d0d7615b8c9c86b70adc64d4357856e32621aac2b7192d0d4e0058c8e85830b0461f4339858230f219ac2c118750cc61608c3884f309e460f4295852a303a197c29518190aa61548c0084db0aa45ff426797e2099c1368be2865b099c5ef432b95822192194cac50cbd0c9e562865a864b2b04326432395860d52051cac30145010e55f80428643231c18fc94d12490c760828ac68637373c6e8830d90ee2b3a184cdaf000236c2183c1ed159505ae561816702d50bfe02d8aca85e3260c4c281e285df2b243c7878d114e19241d342e5838e1e3a030c3a900c20ec216ecc17012a306215bcc93047a3252149ccb11966059e5658167159a1d4a141cca11632328a13acccd199e09a60d08aca84cb32fc1208cc084c731fc63e8b1118a9002e0058c7918d5002e16e82e50582310415d8c33056e308c14a8c150526099413482750506098c0058f8b1f122e92005c00b1765098e1318bc085070a0c5e5427584ea2f62134c26917d109961328bf885270a4c60342e59886314a16ec2c1057609e46328c6718aa310c6278c3f1862307c60b8b031831099e1338bcd03d62f3a133c26717a10b0661a823f186d0aee13c82b7184109e615d82c104f209b41338bf317ea2fb45f08be317ba2f440b98bce85830aa460142bb852a304215bc2b705520a4c60242b7852a304a154cbfb00062ff214acc090466302a149c26504f22fda132c26904ca2f9a134c27504d22f5a13ac28304ea2f22141c28305263e247c38ba28527002c5d8428384c62efa13cc26504da2f92132c26904ca2f52134c27504d22f1a13ac27504f23e1c7c28ba084f3002c5d7427584c62ef2136c26504ce2f4a132c26904ca2f12134c26904da3e147c18b9e84db002c5d6426984c62eea133c2651786099c1348f811efe2e6a134c00b1751099e1318bb684cb09941338f831f022e72133c00b175509965dc826395862ed2005cabf174d00260048b5d001509860048b5b0015097e0048b59001509760048b570015093e0048b4d0015001e0048b3b001500160028aef000d09060028aed000d08fe0028aeb000d000e0028ae9000d00060008ae7000508f60008ae5000508ce0008ae3000507ae0008ae1000507a65628ac115b507965618abf15b1078e5608ac515ad077e55f8ac315a907760058abb0011070e0058ab7001106e6555800a836f2a9400541af953a002a0d6ca9b001506ae54c800a8353258c00541a7910a001a0d2c881000d066e42a800a832f1d8c00341958ebe001a0c8c759000d060635a800682ff1acc003417d8d62001a0bdc66f000d05e6336800682ef19ac00341758c66000a0b9c631000505c6003862f000905be003862d000905a6003862b0009057600386290009055e0038627000904fe0018625000104ee0018623000104e60018621000104de001861f000104d6001861d000104ce001861b000104c60048619001504be3048008825b1794004412b8bbe0022094c5dd0011049e2b38008821b117c00440ff86da001207ec36b000903ee1b4800481ef0d9400240f586c60012079c361000903c61af800481d70d7400240e986b60012073c32f00010396196800081c70cac00040e18652000206ec32700010366190800881ab0c7400440cf8636002205dc181000902e60bf8004816f05f400240b582f60012059c179000902c60bb8004815f05d400240ad82e60012055c171000902a60b78004814b04e400040a1826e000204cc1350001023605d8004810f02e4002407f816e001203ec0b5000901ee059800480f302c40024077815e001203ac0ad000901c6055800480df02a4002406d80f60002035c077000101a603a800080cf01c4002406580de0012031c06d00090186035800480bf01a4002403780ce001201ac065000900ae031800480530184002402780be0012012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x3cbc2c88f248717121c79c43898712134c75b4389849e3b121c1c38309a63ad21c1c24f1d850dae1b584d31d610dae1278ebe86d30da41b5831b1bb50dae2cc8de886d337b46fb436386c60da418d8dd886d316646f343639bda37d21b0c36106c60c6c6eb43638b3237921b0cded1be50d5e1ab8361063637521b0c5991bc50d5e6f68df086130c241ab85d51b3d0d5e2d18dac86630e2c19885d51b390cc62d18daa865f0e2419785d51b350cbe2d18da8865b0e0c19685d51b310cb62d18da685bb0b741b582a919520d8a16ec27519a909b6136836906c20d5c653426d84ea334a0f8c33103e20b74197826d065a1692228ce9b088e3a72199c451158d018600083b100c21554199451b8a362b32297c233013a14ba2adc2df029e095a09eca1b140502fe11e8469028a04f2040c233017e0274040454b94ba16da2a3c2870292152c2a345218ab62b4a289cacd02b21482281c9c3138a144c281462f847a06640b0813c882308cc208459d8622212a0eac2e107f5042e56380630056042a0e9cac903a62c540ea459795a6167459a8596820b041408440bd847e02f22cdc59b15a5164e2c98ad28c5b1674569462b8fca2b32314c7e71599189e3f18acc8c4b001c42b46238f1e2b22310c00110b1180612f8a9e84c30984300461f91f22b3a30ec901159d186e00083328c3308f409e461784821d9230ac233010115a60f5802c83e707cc565436f800a0dba0c1c2410305097612e856883df07bc56541d983b22b22309c1d3159101ce0018072839f073c56441d783ae2b22308c23d0e6509ee13d8acc84fb09f4566427f84fe2b32307c787159118361308aa68c1723f4567460991ee2b3a303ca4915a518165218ad28c07292c5694595948e2b4a27eca4515a5040e0818ac68203040456344f98b2a2b4a1fac3f5159d0d6e119868080130024306433589f213f456e42a986b60cd46438263191231ac6378c5918860aa219ac3350c060cd462182a918b6311419881f105ba0cbc13685a5065a2f6c57a8bdc8c07315462c8c43055117fe73884c91ce507460e88ac886fb24ec493437b86f60df40ef42079596056410381ee8bfb2b2c0ac81fb03ed11c623881de820f041c56345fb80ca07922d2c5a517dd115622a8f508bf311547a74335866a31d216ec2dd183507c60f88c288beb288c50345e99e5628ac79645e7829a02ec12b43e79c420f9c71145e59aaa1fdc6ab45e39ce2243473945e19aaa1fec6ab45df813a2b1a2eec93f124d176e00281e48bab36541888d928ba7358c6b28d551aae352459b8d408ba30ec457983ac8143028404c83068b930d1c21041f583ea2b2a2ddc31115962b1c2ab805b060d16de5308347095516d61a385bf095516ae484890515bd169e1a385ad09550fc63b4876f03c50c461888ac686a708ec11c81de85771dc43b981e2856f11b429984aa852707ac31b4283918222f40f142799c420fc4711426592522e2c492400b8506169c1328293052a32bc15b800b188609e4625835304c63172005c35304c60aec6308c77001632422d3c27519b10a0e6768ceb0b4e336c1418cdc8b4f0a54655836506da0d7613a8cd6852b0d742d3833518ee0a5415d8c628b4f323419a8c7318d50cd614a8c5f18860aa61338c46852b099c13c8c4c84cf0cd42d385ab052a0aa42d282668b570b7460e45a783e230aa2d2cacb17da01745f545a39b42001c6d145999bba00146ef44d39d5a134c75545919e42150479143399eda09847b742c19eea00247bb42bb84f2314416081f1057630ba13cc3390b220b7413c459183e230b22c0c2890122095213bc277159915f656581ff009e0fca152cd55054a355a2b9cad3083a103c52141f1984a027c61341ed98fa31fc38f871903d102ae56581ed015607c22b8c23f03c915be50c8a008a0b1a3c3e744019e02141478143f788020fdc0f2428185022b322b5c06f00ea094a2b3c59915a515965698a7f12ee290a2b1c96f12e2078a2b0c789159115661d88061096612ac07e85588ab7296c4b38a4a8ab302d40f2455581d607922a6c8751201152e58282568a8f0a1c0a482588a6b0ef40f2803901d914be10e808089e713cc27a81e4818b031406381de8a530f641ee8afb158d14961c983aa8a470b3416b8b39103105fe567890102fe23da290c28704fd146e13b827d015a145e14481e48a271c6c38e8ade8a0727244e289c3138e07a438a871715bd13fe78089cb1e0513ee4ff897c89ef094c57f825689d70c2c0c383f889d31c843918ade89cf1e6c3d08ade89cb2b2c231855108b20f4c0f680eb01560792207c8d5081d138e469892689c3235449344d392a62b3a266c8c7159d132648d891503d1130e2df842089832c740f944b7939a274c56f44a791f62b3a252c97b12f2078a251cd091a3d127e6aa828d1aad04260848ac6893b113456e449b8d06104224cc50b15b9125e56581f7163e0fca249c9b916fa26f2247cac70616042a244ca7f07de26e2243cf3504ba3cda0d3cac7060a042a0bfc17f034d1216181841689073c0478189d913b607a2240c10b158d04165638b070209027e04f8ac688ff391472b424f9d72093c75d44619eae118223cc5af0b2d11de563830b020911ae5a5859a88cf1fac56644638aa20f5a225c44b1ec111862258f5e88bf27144e18ade859f) (ReplayFast.packedGroup 6 0x7523ccc1d100be075a3cac199033a077a3c9c49f1ac51e465068a1315bd1e3e564803d05e6073a3c6c0310dc51e2e6aa82a31aad1e2604985bf083d1e1e56987bf150618123c2cacf15061a74253478386060b4a3bfc30501860b423bec1f1067233c41aa47779276249a3bac96d0c050f861f083e315b91dae4a689308ecb0e4c1a683dc8e5716fc395476387ce38ba3b0cd030e361e6c564475f87ce38aa3aec5e91df61cb4356866b0cbe1d56225866908c21d523adca1b0e051d4e2a8855f0ce32854504400b867219c43ad8cef0eb21d4c005475b85ba002a3acc71b19b51d5e763897d1d910ce66508151194507c63ab81f10c920ce23abcac9067201040f847559ed60b023a9c2a905290136026802f0ad11d360cf81a11401052e0fd814a8e972a044bb8a4c87fb078c252875107f91d264b68a4c8e872d8c36c404b805e012c2b44739833e0c2c167473795960164565855702ca06741834735869e186a399c0330ad11cc607f843b03c916862d0859e87d30fa40f2472f8b9e167a396cf0b1e1a115c7758ef48e57024c38947299a060844682426d9aaa1ffc6ab42678a7a16e4130426384ce098c136438d871a0e3c0e847279c561c8e7008e148e3b340c3cb8d048e37340c1018d048e333b7c77a471786ba0db238acd2b1a651c4e0a78250845f35544008d56845b08b411781de8e23088411181de8e1f391c72746fb809e07ba278c4f10df51c2e3f7870a8e1b1c34563420f841e0972386c30b02011c2e3fa8ade8e1339a473f47079b7a0d246df435186a2186a20bc305082d1c165088a1915bd1c0e1f88a008e033be478546ff886a079237ec6af0cbe112c334835d08c20db237dc4ef15b91be63f981e88def34cc6a446f58d120d6a379c2cb164a0b42378cad3044a1bbe2d884f88ddb1a4c41886d68dd724d44a0845e8dd314dc01e83a884f709ec58e827c88e316b423846e78286058430c46e58286061430c46e387562cfc1d746d3903e1db440c446788ce2dbc31445c1938e27240f441d3959207fc01d81d289832b2c26083f288e3170427e446f88de11c2366ca8115991b2e0a7853f068e16d45a784a88d8f0cec30d414b8296075a362c5b10116108222dc45b15a51b0e01986b48d830cfc30d46bf867a077c0a28475046a1af60af86188d7711f423d81de839f2b2429f814f039e2c8c0e846b983f607fc0f246b78126108235ac3470a7e0ea2359c4750d6316b42cf46958062068c2b4466f9db63bda333cedb1de10dae7668ea106d5198e73b8e8a8cb70cb473346579c96399a32ace4b1cc119467138e3c86370c6c708464d9bfa38422d1cdfd1c2d16662d185988c97356c6b746459ab635d2320c35f1a8918fe6978d448c6f34bc6a5435586aa347a02bc05719f518d66708cfa8c67015c67a463199c233d22fbc5d51e0a196c77745d589a6196c77944d389a6175432b8ece89a7134c76e45d58baa0dac32a8ea28bab0e043288e8c87030d5c3268e7886af0cb43258e62865b0cb43228e4c865b0cb43208e3e865b0cb431f8e28865b0c6c2ea8e1286370c6c19683570702371218dc31b1bfd0cb62db832d0c6e361a2dbc5a50c6a35c22d2c3670c6635721b3c35f0c62351a1afc35f0b6e34c21afc3550b4a34821aac27506ce342a13ac05706be33da02bc35504ea338a016c00f001a07ac02b84070059126e11986950935176651a88688b2328d433344879546198a229caa110cd0c665508726814f0c64053404788a6011a1c8c5f70bb1099e133866e84db099c637826d0b2232121aac26706aa0e446384455890e1152332c66508a919ae243866a8d5f199433546ad9dfe3c42355cefd1e211aa677f8f0e8d4f3bf478746a59daa3ba2350ced51dcd1a7e74b83888d3739bc74246999cda3a12346ce6f1d051a1e7368e828d0b391472c46819c3a38ca33fce1f1c6519f670f8e348cf70da470443099af60c2233ccd7d061119de6a98d668ceb354c6b446739a4e34ea005c00b1a2d19c60058d148cdf31bc1aa42678cde099c624466f988a316a160cf6505810db67b182c086cb3d947b4435d9ec63da214ac29519fd0b7614a8cfc80170a540058d0085530b7467242958cde0d741b6836505520a54656466f85ba33a2336c2dd19cd0b067b382c088973d6422544559e921152335cf4708a917e67a285f88cd33d0c2fc44879e3e121a332cf1d090d155678d85548cbf3c642aa438b9e2e0e2a32ecf150715196e76c84d38cae3b2a1c4cea907110e0e7538382849f3a9412784d31d65093e1278ec08caf195432b8e9f09a63aba32bc24f1d79195674486519cea193672f864b9c92191671d86419c4a18fe70785d5863637ea1b4cdcb06d10d8e6e4836286c3371c1b045999b860d5a18dc3810baa16646e0831b1ba516662cc8de08bab37b46f743099b1e0c22198cd8b06610cbe6c4832e8b47361419643818c6e0e042d18d830baa365a2d1c5a31b4918de6b686359ab218ce6a186319a5a16de68e85a59a0e0d9e679835f84ea337a1aacc8304d909d62c8827506ce0d7c6528c8106a909d613a8cd08b2331b41c8cc4518ad07c65ee81f086732f6c0f842c187220b0419c8f7285830b047bd43918722164419c8f708b230b047bc4487890e3ccc2c88f28890f121c79e45558aaa3cc42c88f268aab121c79d438b8716))) (q (ReplayFast.packedGroup 6 0xf623dbc7b70f72078a489c55700b60f4a487c8510bce0792308c7510c2124363d6874a8a23157c2888a069213170c2d686068e072b4c4b68702920f360417b8d7e852b0a546788cf8920b3c043b38f02819f0944067825292070d1425449019592207c3de46ef95a60e6437748ff840207f456e48fd83ca145c048887710f2222405e48fb94122dc44ff45c986a61acc30c42838506172247cc25710a202dc1c948f7812a1b7a47ac041052523c617f830691a3234456748ed959e0f3c0f4886f0c39190e32186d891d7095c58282588e0722fc38148e98c7a1b7a473cd55053e355a213c427160a10a2471c06b042d23861668b0f05a5237604582168e07296c3524677942e1c0a300ca630c0119d633b86751aaa355c6a68d41166e34fa46dc8f111e6249246cc6b30b5a165a0c0c6d903021b5a41cc2e10f3b089416b46a595a613f45bc86028d43051c317469f8d3e1a921c4c3890d490d861c486a0865f0cbc1b042dd85ba344214ac2951a251a963ce86a486d31e74772436386c61c1c1b48e0a8feb0d8c70347a186c63812127c24f0f410e0e74a838285cb1924172455f8abe2b2a17bc2f710722b223bacad3044e1f4a35bc5bf0d6d052e0a58ac88dcf1dd45694695830a1b9a1bcc3790d291cd62e18a6e87fb04fc1fe447b88f61cd23b3c50f0fe9099e22182668e771ebc39d87670c210cae1a4832a8ec31d8468246358cda18d2208c6a30821041e563809b020d22a62a088a8916322c403b80870666217456548d794fe180a084cac702122c3c081485d958e0c2c42e48cf8a7a14e456e48c19506165245ec0c90c2922ee56985f309f122de7498382916725f44bb84f891630e54567405980b215a2457c54304c122b617182d915b922a627784b2914f1b040ef46478c8e19241d448a3959218f43de473f8e7e1842450c97715a5227e566830302be0a0244ec9c710de26e244dc4ad096605442a0860e8e5f08c4397489987fa078a359c47308ea077a358c6b10d6611cc0ef48979596016c2af83f30427084c1068adc87fb04e409a87a907f90e5649d8394912b032406581de91271a7c3504891887a2b7202ec05d1595223e0a18398911b24ec495488b958e041c57d8480911301bc03a8254910f39ec442c7a11d1e093a13dc02100322b3428b809b04f5220e68184e71a09220668182131a0921fe08d8ac690fb2b1c02d847690f709ec566487980fa023412a487780f201fc12a45878042006456683050a3515b636d8b5f0db90a9e4328927012221942b688770b0e0abc153887100ee2494199810690ef024404388708b0f161c2b6809104aa0234438c44712760d1c20f443b9ce210ec739486d98fe31f408d8ac690b701e442d486b94ce1832434ce211692388a331c66306d5219e492886591962b3a431cadd0a9208041f9486189fe3bd476b8ede90bb016c081485b80fe094a40ecacb033e207242cc77112f627fa0eccac903b22bdc0eb4857908e24923d5c7ab0d461bd2420c6890f56210242ac18f0326077a429c0fb03c92146128807b04ad213673887311ce5212e5668d3f0bca35246af48499e16197a0edc1ff03b50bc617886208a2f0a1c28b4847918a23240f14845918a249a420c8c90d460d6a401cd551aae17844018ade8e6b100c19d83710e6920fe01883a88ba735942e98d3f1a91148653f8520907b0ccc2668924906b032c2b448338c7a0a4a417c26d045e07a2416c93f0c8e1b62415c8bf0b9324ec49344999e023c0c200849887570eb459e83aa842f111c49d85c8842b085410b8adc8feb14340f289d90fe9209e223892a90471e74771481d8aa20c1a212cb3d084920461a28804901f04045858102901b027c304480b929a1822404c7bf100f2a0c526480588522c04211480182be09da272c05b08c5116656584e51596014c2a883d700ce11623fec8210d261b5a3fcc03d03a114961b985248fef051c12847f5800607a23f9c3470ab11fb643986208fd7297452647e980b62b1a3f3c93f124d139602d84e48dd3111437447e5828e12aa3e5c4450f9515364a6854c8fc721bc25347e186260c1a3edc96714fe29323eac31d00e204023e9ca810c091f2e1a3853307511f1e49f8928816709440598254822b0d041d841138226045456e47c581fe07923decac90e8e285c30747bb868612a23dacac9029e10fe019819303a109165698a81087d090e122824309551e962d7872e83e72b2c0ad81fb03e51bf62f486fc8ccb17a433245d588a21d5c0f887070672175234fc4510d3d0dae3ab845106d519762f4865c89a70ce43ab845103e21c1c2698ef6849f1144127466d867219b22ccc7070b310d8638383608b4b0ce40f885a51ae90d8e38383628cf71c1c33d42dd86720b72154c3390551015e0f8833900ad0a5619c8294865b07c43838339065a398218dc1f106721c1c18d4641867207c43204367867207c41b3435783e21c1c19c83568c6707c419c86328b6f0ce40f885b68f4707c419c85a51add0d5619c81f106a909d619c81f104e9098e19c81f104c50d7e19c81f106be352a339c00b0ce5196e19c870703e2196a357c5e90d5d11562f484548cd717a433545558bd2155232fc5e90cbd1a963ab86a48d431d5c350438388a20e0a1c4c4511d320e223d0c7571da11e763ab8ed28f37058c30c41d5860a) (q (ReplayFast.packedGroup 6 0x27c671689f08f531ea46af45f998fe048463e446188aa197422585f906ca11841604a7d92ee27fa53dc4b3162e12b24f3c0cb13cd29e618582d6934706144d14a7783fe01ca539cc7d13ef048c4fb47a98bca35022b8c7a90b31120e7808f030906143c286857094df03240658895028a1722536c167137929ae01d89b0846b061411a4a69862604023aac033075917de77c85f70d5a3b7c76b84ff0ea9299e1b48ef88653017419447a9945e192a1bcc7a906f112be2578b53095129966fc8e0d07ce1942530c9db0ecd296e70a8a3e94af0c141fd4a518e220b5a524c84b093e357a4c0cd770661214e0a7898080cf019c4294a479a1a27b21dac3b5075129165018b9313fd290e1ef81148f37050c3cd4a418a7e15a251fce2b13e10ed61da83a6947b08a411581de83ab030c0ea4a3b87be0dba3a2c64f1e05185e3a789c90e8a1fc430b4a39916e1d4212ac253162a095251bc143143928d62518d34946724e45014a31861a26fa517c4a30c7d28b632e8a2b8bf21182512ce031c29288671589f11c9d1d763ae89f0943b2b2416f818703b1283e14f8005105d28163da86b2909734d442547b595920b7c3da49f9800a07b24e7c8231e8227e221fc43f1591212e69f884b1a92273a4fecd73065d020e041861493f700ec1f283ac93f33be43aacf0b0cbe1d524fbc12515b911e64be897708f119c64b286708e4f1c9c4f849f587622bdc1d749f38b5e053c29f86b3095516de2db859893c725f44b289d18a7e277a3a8c6a710461c0638085d48c9f143428781e486f31d4439f405580aa03041bc4235846a268a243c4870c9d00b6018802c8fcb16bc3f249ab94d6299456f46518c9a1942407c80f158d26a63ea81e49343089410c87751599241e0a3861885f70bec16c82d28e4f38346fc83e70e4d24161a985928efb24ec36b476b8aaa1d521c0c4550bf20e023afc08703c91d767068e031c2a1d7a3abc8b50ed51c5e22f89be853f355414f8d568e0f08fc0f442a38546278c36d45a18b8e1682024c02f00910be616d82f905a50c6e18d86508dfb27444eb8ade85fb0bf456e466998fa21b44af81e48703112c230871686d73bac77a8904867319a4230424f93522684621824e83e326a462189a1120e0dac38381f106720e0474545f793561d722f4c9a118861df22eac9ab0df911464d08c431352241c2ea438b9352268462189070bd20ce43ab84510e0e07c42fb838a89a726a44d08c43120e134a328c9a90ca1169662189a10b491a164d4868488ff26a423f40579886015a196c9a918862684483832c8637310c4d0831a8c83310c4d0864086cf310c4d0836686af26a44d08c43120e0d5a319cc430c6516de62189a10b6d1e8e62189a10f450d5662189a106a909d6621827484c7310c13144a39342128a1afc9a118860d7a339c9a10ce5002e4d0800b1a4e34f232dc9a91342310c483865a889726ac2254461935611824f8c9a91c8127be4d08d2493db268469149eb9352390a2b4c14f0b5e12d2024c0490ad118b6569862d166613e237cc7f10df127a649d892693cf00cc01649e58136040a4f1c447075127860a2861893bf053c2d784aa82ab055430c476b92761daa3aac9ab0cd61d524eec49f1a7d2756564814903b202dc12b49d3800e2b724e7cd611a5618fa4e6ca170eda28023fcc541142e1fe4564429b85362b72322c645065d271e5a283a69387051c49e49c1942e281a05dc0ff01760792369c7a70da500a60148063092d26ce043806510a526c629f83a6935f053c49e49ad90d238324d5cacf1ea62a3c7aa49a99c6e219471c45d39a9e174a4d3c5ad15a6170c2388b990b290a8e36d8b610dbd0a7e151829f03c926960c68aca9347051435e49a19a32089c68d4793959a35046a687928acf2b4c2b38592932f12cc58d84ae93233bd44adce7b12b5262e01d83e50755149601d85249313208c77c483f888a20fa12cc54704b1261e3258598930b0d1c4c240418c92010456449858b5a12ca4c1c3470761096628b81e5012209624c0c5af04ad25fe56784a7171e187a310c1e3108e18824b1cc4312c524de69a8d49126d25d63d08e1892e70254128456796a6159a4b8c7af0f62078a14cc39305320f824b1c26318d525864dd8b7f1379257e01b806507590fde71083f71c4525761978d5f1ae5256e4428ede87f70b7c1fd47bb95920b7c0a7855b0f32075c42880b709e61eec0f24163828a12aa03ec42100fa10a205fc163017d093e483824f06721c1c0f883811d210cbe483832e8b33241c2cc4331920e0cc233cc9070cf10c2648383088637241c18d49598b5a11942594957945228224aac46f0a6614b24a9c93f124d16a62d48260900f231c403426b84e209ac1834951958e016c386494b829e0b7c388808b04a1252656988c70c09250e0a684f509611c566b185d30bca1c5249ec5bf04a124e62a0898912fa12aa1e8c3d10b9e26da3cfcd030f3e341249bc49f1abd24167838f0909fe3b5c33343e99e023c0c4ed890484f33884711827907d123b600281e88d3b2b34182827d015a09da1facacf079e23b434e83f4856f0adc29980b492670a1c12b40b5816a12ca497c2df10a1069e5638acd01360c140d3892d80fe09f22c3c09b0b0d248e04f862a92430a2c1428adc923f0684242491d8136222a48bc3dd15f6) (ReplayFast.packedGroup 6 0x2b4a592ca17007a2b2257ac55700b62bd44894b2180b62b1a033c07d00ce10a2460cad3118e1e1e4608b950f0d2c7e46888bf084d02060448080930714cc4c14b1d87260a5c12ac09104a92c6e566870b0f4e119a58cc8c915252c5e735869b11261a9c35783650672197c58acf0b1df2208c45b85a51d012c4e51488fa9623086416f85468a530ccc2948afd07b52c3e10c8199028e1af2266c333099a2492586c2250b6202ca085c0ab07e6042c0f24ac5958a129a488c91112322b7a535c3e514d5217e42f87ec84db2a9c1368986961721d45674b09865a198c0f88b078bc6391a1ffc1e506860ffa406c35f13f912064068480960b39f444247eb8f661faa15bc347056d15362a68ace960700dc0138102960307941c9834d122d2bb60488aed04a9149629b801900361492074c0e9100a03ec078891695ff01ec5764ad182b22b421cec39d0c292bee2ff866295f301f42ac4a8594ba1f6e46387da83172b2c0c585510efd0bb6176825686d73bac7708ef506d63c345424ae395c62b4a57bc55f05fe0f4c57acb4507a92bce5018af1972e2802577c1df080e01663ca8058884b10942114aed811a10944e047159a661e4c6a7871480df01bc084808700f2108a037c06f00ee108a36dc69312761b6a4e0c08d00f6108a325c269138110ae1a3842a83c3340c10481e10fa90d7e4b1866d19f2291c69a835f0c960cba1adc7b106b52bae50b8a0095d32b4c2d7846509f11e8e6a087a28dfb1bf47804a69958e027453446978d2e0d6a394c00d0732022c30a42099a063414565872904112b9e04f81008fa72b4c3df87d293db2b4c463856493bb2b1c02d830b107a0c724a4cad314fe25223bfc1ff00a61302180cac709e613c40278301023a0c72251c2e104321dfa197c9630cda33e45238631094627b46958367065e27743224ae581e60f52571c5cf081113d60a684f5095918460a686110951287e563831d143e0ef2089c5010a0e044a570c0af015212ba05ac0b50955287e50f84e48c2302e405781f887df0fbc308448982ce122256dc3d7143f03ac1e944ed869a13b2455c30d11560f4a150c311054121ae23f86868d17287c435456d8d1615b256cceeb09b52b5e18689b885172b3410f85c7051609f214bc3df07ca0a5a56ac15903c92b460c5829d8d7207e214bc29d052d2b16186852895870d340f24ab1958e279455848c195a61efc4604209841207921e0c31307812b0602983d6957f0ccc4954abd840a2b72290cad3117214820a9c14102a61722147c28f07c11a5603681008543059c183429d85420a740f2422984521a5255dc759148d056e0ad81f88c4f189c3158b7715992ae6186887507b12ade56685cf04ef059413b4ab587de1fb24a2cac70156251241cc5f3018620e248ecac7021e247227bc28709ed03a607480f5122d13de0a684f69073067c18588389567357c198450998fe31f40908508937725f44ff450990da14244774487937e2dbc4dd4329890e0ca2558c12103c92abe15d8a4488cf119c5664aad86fa22d45674aab9c5e1a12554c9870bca0a92553c2a50c8217944c341d795920b7c0eb4a33946627fa53cc23b01921bca0ebc14f03ad1d561ba875494b738341f38a5a94e70b7c38888e086cb0d94160460b8c162dec253490b90422062348c3530d210db61b685c091df29cc63f43839cf60e0a348c0c314f109b613681ec846f1fd470c4081846e0202274cc7f09d231f21b6c691121623ba1aec35d06d92a960c9847b06a529e6173818714f12a8e1318630953738bc46c4a8b9cb619523c1c1870f0529260c38a8a93df3b8477a8f0d0cbe11541b282c11456197422b8f06809301240ef49ed9a5634cc31b8a4888c339ac73f43c39e0e1182152cd2b06ce261c4ee87a2853308dc152429785320a5c1f042a5959a0c4c1e1429b9aaa355c152829a8f37063c3cd43cb87962b1a3a4ca830e910f2e1e5809d080d252e44a8ac68d43393c5518ede8b93005c00985c88cf30054006894a85e304dc09d82f088d311a411086a086c719e41b1430986120d8a33dc6790cf527ae184867a86cb112c1b2435d88960d72342c9eb0d09279e4f58e5491b327ac72942dd85ba27ba14ac29513dd0cc66bc83309137343c4f6484b94f6226a088c11115a51fa654d8ad28f532364569479b84361e6a1bcc94d06661fa41eb423588ea08d2060c96b06f100b6060802c8a23150428842e582a20b9232cc05d158a1962193c05d064d192e3d4884a8177023405d41938326279a088c5b10732165a039c11103fe013c03945998c961662551c8850cae39ea550c6b315351bf637e8f0280a30144090831c953f16bc27c461b8696186a4a2c3bd063914be045852e8107025c041486b928a21aa0c2c189030a077a3d1c7a30b311426284850703c91d163a28f0093cb2b1c43f89e480eb09dc03a827e946f28dc56449379abe19123d4c7a9126d169672d8e64865f16941974a9d8faa0e4a54dc5ad073218b2427c5af0d6613e22c8c591109d28e673f8a389533151c2d888fc952f03cc1ed4a95872607941a583da952725344924a8b85be089416947e3951a1be41e787e2832f065c4db47138b5e1c4a1e5c3c707960402380c6a70e012a26359862c93bf1acc4ef4a87894618da325c641093e192a1c0c65f0cba0e02542c65f08c1)))) (q (q (ReplayFast.packedGroup 6 0xb2416282bf00f622545678ac913c2059c0a28ad3118e166c29f806102c612d44b289cb12c226e4492855f05fe20da03dcac9008a2b4c16282bf05622b3c463807b13da2b243d989af0bba053c20a8b2d03b101ee5698acf118e186c4f689770fa61ecc56685dd0a7e192203cc86d0e3a27e41044061959227840b08aca808b0b2415f8045120213e41908ace808b01143e387e7171e2b3a022c7ab05620b245568267068e2b1c06480cb01860b1415f82b5088e2d040308045158e0ad415f82c505922ab406580c9088e2d044a0893500f21ecc4858441025e25dc3d9834700fa2194433857f159e253c53f8a4d14a601ec41d8acb15be14b451189fe80f72b3404d807a825f0e4c32381df07321b1c1dd83b9015501e656382b1056a0b141648aad0196111c5a084cd075d011623584f90732219c4b78333158e0504323882106660d1c563844107ca0e4c26c89650ca60ea42d384b302c6010409484bf00860a4c03c804500ba040c1c880a1013604bc2eb44d986661f8c5638acb0a5a016c57889ff0a82157c0a982a1106e0c1c05084d9162e26e20a0c90b0f4e2b340a085c70b9a11041c983e10136046442e8aca92df2c34483814704ae02b41c989f50762260c564854115ed24064328a93159d1fae43289268f57249c4948b8f159d082e1058adc811b1c1422e407b84fa01ec046841e8c8f003c5654441868e0ec44c18b46875f0d1c4bb83af0abe0bfc05583f307ae0e4c0338b0d07310ebe4ff852d159501865678447068e1fac03083af088e11042a0853315e111061a383a90c8e1f9411e8847068e2cdc0e389e1096a166c25e81e30f562b344d18aca875f2c34483814704ae02b41c983b11306150457b4115933e0452030c34703be0e64000861b09f2167c03e8977118e11043f18a4d00c20d1c35a89f50a7e071c1c984b50a96179a030c3af0c8e1fcc4808060875f25dc28882ff01560fcc1c981e500be0eba030c0610bce053425a47eb868e2b244fa853f0fd62b2429f8347047a05144f08163108e076425a88f90b3612f40f187ab159a268c56547eb83be0e6400084f900fa018422087f3150a275225ec96f02ce1fac23584bd162e2d522cdc7e314fe166a5a0caad068e2b1c06582c5057e0ac43b9876d15962b245a089f50a7e052c1c9807d08060e645378acf134605140b1816702c22b3425a8841151a272c25282bb16ab21cc4dc4b51888a00f435a45b3812a21c2296c5330aa214b221bc5b3086e107a5a7c0b1015207d2151c3b1088e2d3a05cc72b054502be05c80af03e92d3e1d680410ba21b6239acf3f0e691b364d186cc9683053c2df8347143a2cb647c89f494171db44bb8af7141614cc2af852c83b7157c05541558076076a0a0c14102a92c5e2d685a7068e272c25a4b1582a2169a356c34714d50dae356836a961b051c00b8a3d0b5e214257eceeb09bd031e3f18a7f0acd01e60438079023621c436c405995a61f8c546859b04622b32018c0c7006201620facacb03ea2bf40fb4af78eda2bc2573c44f02a52b8e55a83f115e12ad64bc8a088e0f1c74383820891ab2c3c36648d391a623541f88a0085d709a43b68acb06060b52130c2eb04c1025e4b680968c17182c56746158bfe000c37f42398472278227ec0931619025e52e84fc810b021404b861494a30b7c5284ab198fe2ac463e4a9f934a157c3944a91868a10d420f4a8f95a616b42328ae28ecb1d940f24a8b8f2a1212329c5410a662bc231dc63b0ca60a4a2eace4f1cd61a6c44986a7162a1752538ca2913fd163e113858e89a3134418349ef94fe235c5ba86048f2f0b8438882d48e831d043cb86228e6b393c58b45d9910a2a2c73e458f8b1e1812251c32b0e6a176453841d589462cac0ea45ab8b562444212428788ca0794279828692d321fc05e479d85be1e7207bc0f701fe12a2395c0410dbd0bce179872a90bf012c0ef433f8b7e0cfa27ac943167e13d2427ca9f15a51f8e5478ace845f127c1178acc8f4b16bc112855a8c932c445a042dd85ba340c14a82a919ba336c5968d048baf2b3454885d680872b243248042864b010419240dd81c603721f7c7e3159d0d7e10f87a486ab0d541af40598022016209ac13507dd20361aa880c8eff213c569413b82762ad23a4c8c70e911ca63bf8aca8c0f08ac39445c992d2217a0a9ca2915ed003e007815286d727bc1b54593801e1722235cad308d6164a27ecad30c0e2e4427e4a4b94962b4a040c405010122ae1888ae6906f0ccc455468b906e1a2a178c8d305e11bfe37f8e7085f308c417c48d791ae2b4a5a6c01d003208225a5c023003e08225a3c54115e1243e0a782df1342243a34bc14f168d1a0e3418696969321fc0f24b478a7e16d2122cad3083a09125a1c96711ad29ee12085fe940f157c5034801959a0c0c40043dd87b62bf41ee43b7876e18723b5c347098516767838f3f0ed50876045821d04a116462ce8591064d0a1e1a28a7a83070a1c0fd81829207193c48181e48dff39cc21d86fe8c3f027c30f4b4185be262c47e411595922094323860e81f70d0408a80fb084d1ade1a386b6967b21e429a4b3b8676108259ccacb061615f259bcac910621ef219fc09104a5037619f80dd00c12cc64bb8b12805707d4015830695e32bc45014b2f85422ca659181ee964f059c18347878f0e) (q (ReplayFast.packedGroup 6 0x1f0409a46458fa62b4a09dc13702750056008801485d3110c174421b843619122c7c97d0b1d003e0cc800e8427340c1098d048ab719d42ad430993020c222adc55b06112b0650d8a00955b098c3364933959a350424f893295532b3469f85e5126529ee087808f01d917461a185d08fa725dc3e946bf8d7e27ca525c5c30b5e292a01ac03503c929c651486708f470d9c3d14607927e01fa009c0130c0d296e04281e494a30bfc2af8acb03de2c8c1624a3d95960c440b38b2e943b08fc3a24481863a0ccc2404a158e860fca2c0c317089e1602507c4750fc91e8e55487a293e32b1c02d8a688de311141a384208beb28442fa45db90762c6a269c86d0bf2176c0f6445189a6114478443d58abe0f52307cad307321bc2108cacb0422183a37dcacb0aae05943f0831300b62ca2307cacb06261bea09dc13f082604ea01fc03f007a183a482c90515a524363d3881b121921a638d8aca80cb296c4348a3e806b00d403281048c9b28fc4f889ad0c99154e21681e48013113c2a980089417261c5a6879f141d1ade22286b68fc32b2c02d85570fc127e60ef803315dd005600a89f8845708ac51e89f9867a27ca465c94711951cc64fc80030e61130e04584c2940b0c2c52849f989922b3a3a1c433085a23fa116c373033e14b205fc22d017e077a36ec7430db91ffe064852e851b1ffc1468acc903b2b2c02d881c93df2ca418349e19c1a0f9c3404717868607921e9c30d0e2d03ae2af8a2905fe13041e98acb07ae03ac35c49d38abe0fca25ec445097926de0c3840a934325dc4d0455b8e2a26020fdcacb030e07ea099c1370266156a4d7c93f09c1202e0fd8aca8ec71d8c564462190e61882362ca7b0dfd0ad615a8e708b532b3c43a880a8a8714fc3b68ac885d30ba42f585430b5111f620286c4845311f4114467f95a613e44be846d14e119f633e867f135a3862318c9630c61268e0b286c68fc32b2c0b287e08adb33e452341b7927615b20d4c1b7035206ac56f44f78b7e13da4cfc8430e150a1e5428ace81eb26cc1de80f5083d008e0108023003a16b4143496f84621e0a397c4650e5d22e653f88b91499259e4dc8b97136d24e64a0807e926735346b149298bf2283a488c7e7171e1f1a1d4ca150751243641d88188e0f1e7c38345b79a56127c2db49098d7228da370c93b09a31a4c37044c7898e1342478c8bf111917062e084868837285c20d48d5917e24ec49548cb926a24aa461c373148911762af855108b907ee0ac81fb03e90ea6592854107511d8e01d81ff0c2519764f78ad2808b38343fa8e190cfa1d8c23f88d91cd21a6c44986a71cfe22dc4118ef91e16197c22a835d145619747838ef51dbe221473d80451cc922be34181e884b7024412d484f918e232c37848299ce239cc21889d31221161e2c38acc8f570d3c48946c78d8e2b2a3ccc8250eda20623b2c8410576242a39fc74f0dcb27244b289b88d9b24ec03f41619596016c56581610d8f155c18343a9938e0ea2323c5e30e1d16f62de88ae8c8b057c3724337866e186a320ce71086239ca317c167092518661c9855715821d92033c06713e91836444887710b91776011801f1592052435c8a1c8baf28740ff8ac88b3717342c0c55d0011156e15d80e68a9721e40488aff017913662af8ab883a7150450b81d28753150459283a8897b024c2d88b3a896b284c414894114aa183213cce0d04f21a02249c05d0abe0c1a235c9ff0abe0c1a022ce01008901fe4948b8f124d01c656581f50d7201c403f8280882b2854578440f908e2a4a1ddc641093e1912060c77101810ebe2af8ae287230d044fa437f964e1cfa04bc09715a50b162af88f0808b296c7274025808a0094569847308ea225456342bf80d6108215ac9111ce50ac61ef83e511f9009601280c9158d00965678045118e2b1c06586b3004a15920f3c14f0f31009640b804512fa032c23780e7099a00920e8c14d1265039e51489fe804b032416282b509f6157c17f8307014a225401280e307a50396564853f16a619e4502402581ce00940ef407b8abe23ea022cac700f6032402282c9058a0afc15a8373080e039456985ad09f2219c19980e515a616b427c8acf119611ac3f18347159607443b68ac90a7e27840a289a302c612d456684bd10820aea0e8cacb028e2bc42a085ad068e18643178a3312722c5c0b38ad702a5039611e83470f6613344bb8acb00b607442af8153060e028418684df02ce057c5668a81121226e40f387730eda103c56480e51219079e5788541131a12aa0e8c7b3047a282447d89ff0a822b243b981450d9a103c2a58a4c81cb14fc2a540bb929a219a03dcac7019201141dc83af05620afc16282c9008a0094563807b072216fc1a38ac90a7e1a5c4d7814f0ab612d43cc8967012207444e580bb070e0dfc58f8427124a03941998895120e2b2c0b388d50926079a1dcc373080e051c0a043af808a2b1c064840708d22b2a1c8cad3109e1bbc5868acf10ce241c4a6833306e62d140a3834702822b245208acb03cf2b2402d8a370d72079c572414195ee285c2a085b480f724ec41589271186213a030ca1b15ed01162df82c9058a0afc158804500c201ec5678ad3118e27b44bb87d30f662b344938a0b088e16042a08a170fe504be1c9844080f71f1c3f38b8f159d01861a38045158e) (ReplayFast.packedGroup 6 0x38341f3868108fe00bc2bd858d080a0e647a08e87080e1e5459b804d18aa01e44348975153639a40a08745125900be02c897d16d62b243b680e7104200945b78ed71e26031c7a0802e82831a6c44985d50e021c9c41188b71cfe39c473986c5122a05743cf81ed06a9022623a8473166e111404484d682632ccc212402f9c8e3834678800b18d62ab467c8b1b12c619d46fc87930cf60f9c340847f19b62a8c56484651dd611d423985ad1cb62b3c74381310d662bbc59b802f0082315403c886912ea2a6c734869b112605043628483147105060bc88bb0db2025410b4131958e1ffc56640c7959e231c566882115921db41188059018e25f4526802508ea11cc2d6805d02621e545778b370a4601043e6824b042e1b5a098cacd14d20ccc4924059959a016429f85a7030e2dac02e813080b32b245668231004a0c4402c840508061e5416b8b6b04920502098c2350b5a0c4440a802504620b5c0d883f30262101420189f88263157c45989fe821b08dc5b140d982f605dc5b686230a822c5206bc40702be11aa06ace71087239ca02ccac71d0e2dbc4108ac901aa0ab41338acf0b5a2b3431688c700ba0c445b5876d04621e0402c88b3149a16ec77580251e2614bc56682310b5a167c2e68acf0c5a231c45985a119e231ac66d8aa31592002c5568cf91636258c33a8df90f2619ec1a38e471dae0c4402e837106a2186c24080d901ae1bc206ccc550f9201e4434810d02fe3504566813101b223bc681835482ff2ca40bf80b512be2d24151452f8ffe1e5206acac716de2b341188311004a0b5c2978025159a08c418882d716de2b243b68025068e0dc41a88acd046216b42cf8acf0c5a231c45980590622017424080d504960b8c124876b165216d439788268a5f14bc587824b04922bbc3b583a10b6905fe28888cf089a0f5a086c17f1bf2396c5678045021a047436248d98e3a07b23e4c17b02ee1f2445d410d9bf2396c567817f008a39c4362810d119e257a0bfcacf1e023c0c24189db02fe0f944af872f8a220de22ddcacd0b5a268c397847b0b751e063b689010cfe2cc22ddcacd04621e540368ab689a3380446c417d959e05f41928ac71276045c1cb8b4282fb2b3c45a817c80f328d403c87d287df2b1c2dd84df15e905f65638acf0d260c44410805d1276009449884d1072e0c7457b89471156045c508878107de05f43e744d589aa13741834b6f959e27ba5b5c5f316d52db60bd81770ac12dae0cf8b40841739c473986c5087210c41054b69868e16b4194807d165d2d8651a8b60966724544bf4a03946a2a1a21ac435041122ee0bc88ba93df22d41be47c98f92188a4d5c1650aae27ba192c1730649236656288d88bab391c2ea490788e611d457747fd9452216208bc93b1042045c3fe44d182f205dc268477d807a01043be432582ee0c92474c47502c522ee0bb86de86530d1c2d68428864b0ca41924767830e0c44012879c89af0d1c2d6842087a3135c26f89ee863f027c386417d908620ec4d5413d92ca2b3c4a68b9712f625dc4be8b331176280c2a0831f00fe2494223884716d216b431682c7166622ec56788750fc604f44c28347016a01f42108af908520254483816707a2276c3b3873112fe05f435b88e8920f2ccc483847d080d2da634b8ac8817716b42cb80bb159d1a76118869c96cf1acc2594b6596a629aa013c027006e04122a1c5330a82150c50046e18b7e10aa13bcacd062609da01ac7d5006915c65668d41093e15c208bc1170dc12d8e1f38a9a96c335245afc49f12b92d766958b26925b2b1c566809b12592d6e2e585c515b9068e0d18aca96b325f44a443c187822b32402c429100a108c04a844710421b5a5abc86d04112d56199892496a7111c4934b47804a21f25a1c02510f928167008a0489a320842684b4188da14b2496c92d1115239670185a286d70da477c836a914b2394452832a9657155c59142d185aa2cac1684b3f8c5228f43154b3b954628ba12ac28904a9236654d88d9135b26b470a4b378062077a0f3cac905be079a2d9c0410e5616cc36e45d187be1742313c3df06860eb2150c6290542189a07ec6b903660d1407e84a88c6b18d444d8cf10c6127be4f78aca965f1d0c35c4b2d8fc6173c4df4b298b8e17341f04b27950e25744fe8b25893e12c2591cacb00b60c2c0554b1b948e1d6413145f786d217da586ca2f0eb218fa57fc5990ca12076565830b10390f3e56783cf12fd1e4e3f8879295cb18c451745a9959e23242d44ad7929a232449244b19a7e28ba256c4b1167e12b23e2c985016a1f12434cacd1a82127c6a48ab284c7098c44d8cf1154519ce3e98a3510d2336a2adc6730ab50c2631b87f10cea2aa4184496b8c6e1fc433a879306110dfe4b5837e80af2ab402b48d99c6223624f3ce3113cd1a1671886848feb38bc4f3467d8fea19f2562c7f51c351e863d0867c940b1e8470d43319ac20cc24fecd6113f90b7616e8d3692c70b7469c400b85ba002a14ac2951a6d1fc614a8d388c6f0a5400545e98bd218da31fc5e90c7d1f4e2f48d348c6b258c31a466d92c619b2131c2630c691d960c38a0487771e9c3b2435586aa0eea06ec0e101b90fbe3f883ee817f215405f452d86e614b2305c60b15891f065a18ad2847311d411c405994fe0162018c37500610d7e232835e826b))) (q (ReplayFast.packedGroup 6 0x1db45788a17080e1e540ed414b801e017418187b3118e25dc485879908e205d40d08025159208d41a385fd16ca052c11986f513f2101c192809f080611cc19b848f0ebe20120a5c0250ee2215c15d8333000229a44fc414196d20fca09ecd4916bd04be5638393079a0f241b883a70142077c04e8b0281b301e4214400f9026003a063cb2f0851022628281e880b328fc4f340478e822b22007c00f0c0e2b3a021cad30b5a2a22007c00f159e27b2017c4c512b1003e007802f16d62b3c15982c700fe111c58c8a93118a0aec3ab8901145202ec32984fb130a01640bb8329029603fc3b181e4801f00bc5b5800f159e2104021817b030e0c4402e8965018201fc49c8935008e11ac0b3807f126a24e45468187158e210c41d8311148a2bc42f585ef0abe288c3c883f30e16097c0fe820102fe2b7422683ee808f2594563884310760c440ba82bb04e60fbc20d40438086061c0078acf1082210c41d8b6b06222a340be804702ea1dc415d8659094a211c13988730c4224e433088cb07de114c19584b7090e18bc4dc4047805e003c563853f16d605f41a3819301122b3c06380470abe13ea023c02f0a7e2dac007817d068e2b1c0c980890bde17ac0c38acf0622017402383f2811316b42c181630731011e5b4844700fd010e0178ac90bde17ac163876d001e2b3c421883b16d60c4402e817d15ee01fc49c83470a822844223893515be097c023897d0b061194044847509f611ac0ed855f15c2010c03f844715ee15042d68347104200943b68ac702be09c43868333089a219c02c81db085201f427d8b450796042c44b83a705ca03da021cb4506ea0fcc0b583a702da017c021404782820162021c047008501363a18428801f01340078b6b159e28a405dca9316322314557404d959a00bc0268ac9046a003c5b58f13159e3a1c4f78a85030e3d041a380bb080e01fc223847c81770f9c7068df918d62ab46788cf916361e4c564871b19ba2a8c51a886912ea391c54d800b12c619d433d86811556396c734869b0b5a0d1c1888acd00ba17f46a089ab1dd608d429f898b16a21bfc62a8e7f116e0e242fb88851cf63994727872706aa0b242f585ef18fe31f43348733158e0c941cc8123024a20142198862809b003c4b28b6b1399003e566800f16d62b3c2d687fd120228a44108a9315ae0c844628847057604cc27d813d0175003e56789ef005e003c02685830d2d01360078ac70326005422f403191ee085a007cac7005e2b2415a8583080a0ee44108ac90eda00bc2c180d9064e198418c8acd046200941888577125a2b3c43288cb080a17bc2f582c70b5a0d1c02e81950d1e1a2400781eb006220d402684a50082092442581e501fe141c28085b313ee124a007c3990fd6003c223812e832b00bc566882115921db41188025062215dc496858301b2100c2028865058e16b41a38b6b159e06545878acc832b0e645778b37009a010439586d71096066c22380af0b2215640f281b90a8200140ca88af15c50ad656684dd06e20dd415a44dd805e2b24163876d16d62b3c188805d03b5124e0cd872488bf0ad456641db8b5a0d1c578807f0a82111c57c8177076213ec0ed8392856b1ffc3598b0f03bd092605585110169026652e8748805f2dac0178099159e21040bd805d0492117c40a82b488bf2b3c017809916d621040bd818700ba20545468a8512ca2b1c421883b06222914578846b0326288c509816700fe24d44cf817f098e11ec26e890488372a3422f8873137e0b6e4b3816714a10ad643288cb004a1fac4a08af1148a219c5468a0d0abe0ccc4cf88ab167d0a1e1a083a684e70ccc42b4249958e210c41d87d90fa21f7437d817f92ca01fc49c89350dd625844b38a2311b6180456f417b90422b243b688a30ac627320bbc3470b5a01f204cc0990622061c012879c813302644be802f16d62b244e64099959a00bc188805d02ee1014201817b102a061c4108231004a148c4fc86bd013206c40fb417b96d60c444108ac90eda08c43de80250f2a010457786bd01322594249841a82ef2b3401785b10c5a0a1a017c767005d05760dd89d2818f16b41a38059064a201403c844700fd01e629f85ad068e29ac03e87c4805f00bc5678843107617945b78ed716d63c4c6fc831100ba2b2466d876d004a05744be847308ea039c2fa8e0d09f628042af8a1900fe24d40638079080a219c3ca840706660de40558a9c80f33d042328acf158e01fc49a86fd056a3a1c1f38eeb08e633c46358aa31c8e396c0058aad19f22c6c4b18675062201740448c5500f2174c33d868108fe1a1c4498701104622dc73f8e69153625d41128ab30ace352469f8273060e1ffc3ca415d95922b3c5b5805d02822b245b58acf00b1050620280250b5a0c4403f886715ee111c19985410faa0ee43f940c795921db44038a530e0a280202cc5ad00fe2bdc10b8541049a169a017c05908ea01740178187018e10141cc8407004a1cca063c311005e2b3402e81870bfa01645b785ad068e08c401282e905ae0b6c063847308ea27e4567805d118e2b345348b54818f159c2e385cd10c610f41948a6b00fa154a017c05908ca3bac23a847312fa33c40058c6b155a33e458d89630cea37e43c9867b1a822b345b78e471dae2dac7898e5b159e0c445648cdb0eda0094551823101ce) (q (ReplayFast.packedGroup 6 0xf941d343cb868e11d43598407107d0f1e1e3841e80af098c3ac8056878f01dc24743c18d4e22dc4e743bb9236066a0cbc6870e12224c0cb43b99dae0c64396865f04660d741d4c45507171aac18f837f88ae3baa1b4c8870cbe3b7c39643579dbe0c621aace711ce61bfc21c843115790b9e18a8e6511260b9c19cc6a7116e0b744c483651e160ce21a4c893116e1a9c4c482dd1e160d7419cc65f0581093e1ab8e7d049d0cae3338f08864f0da4354432586d23bea18fc8230d510c664118efa862f39ac74043159cd21a62173ce691d010b9631b867485bb3cfc35742c19e7e0ce215acf410d5d0aa67a0866a84673d0419c400b87160b741548cf90c62226c69985d3130225d454d8e691cfe22dc4118ef91a9225747008e15147e393c7328e7b110a3b7c77a8f0d0aaa28ac00586750cf61e8423f868711261aac22a82c108963daa0b9c0c902e506f64318aca8317062c11940fd837a03f214cc7af06fd098631081e28473222443b854a83e70c542cd40998f5a02620eec69d159906962368b58832b2cac56541418bda05020c7c1910bd104e60c78238826b04e409a41918c6a1f4a0c6c19b101905f6199831c82c70894574405780ae291a04bc965141a288c504408788fe1a3201ec03d0c0e2b3a004c5cb062e0022039c333129a287a01fcacd02ca0a6201ec03f02c61db4564818d010e2b34563831310162b3c04b8081032a016c3b8877312ca111401e8847124a01fc199880f013e026c367839306b601cc15d81e500020d040ef83a902be29445044163807e259457581911591021e043803f159e09840c687710ee6211c0b182610ee61dc4043818d159e05ec42b8ac70666016c2ab8af503e60d341de8b4682c72594222884111960aec42b8ac7127201fc3108333129e016c3648349061600941d4841b063e28240ee817d034a157c0b14261810e1e9c01f8acf1042242c0c3890d05ce003c4218841127201fc36889350d9e0a4c2b18a01141a1fe43c8870b02a2298c3e74087807e2b244b289cc807f2b3c0438ad3007e2b1c02a83730dd20cec2f98690807f2b241b98747103e285c3b6803f0f95013e563804f0242123a0d2c5db1599050629885b908920982089c345022612ca09ec66d19f206943198141027907a60f48a9a851f0a3c1c9419b8e3a1e7c0cd429d8fea26b44f3428d98fe1c7c63e42738eda286457841db8b5e076c1ff426599e218c2124c04f092d08ce394855f13fd07a6559897483b716bc4a141b99aae0a346aa41a78032006c1fb409795a61ecc04b41a5957618d20cdc8ed0411065e45b8f410ea106560c4802c832300f4222834716a22d144d8417f951a1a8c2d4417d903620ec3f7862480eb01d414e417b908e2a4a0bacac919b61c7459d41739646296a0b6c64d1c9d05ae0c88196804f2b3c303802682c7080c26040dd846203720a5cd4116c22b320a0c7d30eb228d2097c23514d2077a044c6f90111045e40b89fe804f009c56987b313da2b3a06ec303004a0b5a043c7b3150901f60b383c0804f009c2f9819f1681010e56881e4804f01f4007816d00ba009c132828306662b1c0b98117004a11da013c02700862b3a03ecad30f6627b4567407992f225c2021c9011452003c0b6805d129a2a4c05d807f10ae231422381eb02ea0eec2d6834702ee0ca427d865314662b1c56680b515f21f14185812e804f003c0b6805d159e01e403e8acf0086009a03ecacd0f4e2a3442083bb0da6009409b884512f221cc4628621159224e44928935158e0ccc4a7865906160c7c3308467094e114c3f781a508360caa03cc93b116a249a021c30300ba08d4021840508060e642038185004a1cca021c3470b5a14fc11a800f1042017402182330f621a2446484070f32061c37a8b51004a07ec192809f0e6627e436b8805091e1acc3608447010e0372021c04312ca0d1c2d6814b001e05b402e807f088e1ab403e832900f205040ba818d0576211c2fe8621072607944cd80f1156a2d541ea4141828227fa03cc96500ba058c0bd8175031a0aec19985fd0c422b1c0f2899b01e2054c55a4043868e16b429f8235001e2084563804304661ec434484070f322d440c983250d661b5c2238af88087010c1a385ad001e05b402e807f088e1ab403e832900f225f40b584fb0283061c17485ef0abe0502021c5ad029618b42398235001e05b402e8ac702fa08cc0218407030a00cc41a417d8b5a052c316897d068e017403f84470d5a01f4194816b02c505ee02e885702ea058a0b6c7af0ee2242a0b5c175031a0aec32c85fd0c4219840f28453000a22920b1c5ad0c5a08c427d818705d207ec2b3855f03ca173450a4027959e003c02e8ac90da608943b6802515e201fc2a08a17088e16b40b58027080a160c2bb81a707721fca013c16b058e17bc2f58acf104201fc2238ac90eda2bc450b8329068e16b4210807d0a820094181805d158e009c239847509f6058c2af81db00d229a45a2810b089a0e9c21980f7112e0b92013c3470b5a01743f987c5168a0e9c02f8027078e0fca0b5cac90eda2bc450b85ad159e01fc2238541004a0c0c0a5805d02d6101420188670f2a0ccc23b87d502da2bc42a0830312fa241c06b846b006e290c56a416d87721fca0b5cac9068e16b4567807f088e089402e84f9084211cc23a808b02c7) (ReplayFast.packedGroup 6 0x179c2564013899a2bdc235810111561c140b38271035a18aa005cacb158e2b241168f1306163a1c4bb83e70b5e31543368d2b052a31ac66d82630e2a34cc540805b1dd6383476b8d6b0896156c4c08df90d0225d455584cd11f6054c5138a2319e20c34005858d08e611d444a82cf020209a43ca809f013a15bc034897f1a7e2b3c72d85ab1a92070c3b085e10659002e5658ac7099a016c005831b159e2b245658ac712ee002c3a685410332336c11688fb19e213340a9855f1ad6112c7438a81105616bc72d8631061a0f9c706866d1a560a5463582630ab61a0438a89811bf225d45558acb045a3c4c6998ac700b63bac76b8e47068e261454d80b500de03cc18a83930412079444983d7164e000c1b884070e4e2254534801301160e0404f8130865b2574274811b0e4e2c2472887f51cca0c5418b832d112622dc1b5431b83322b1c1858403112a1a543ca400b959e2b2c5638ac9061608944158347099a08b44bb88fb02a60c3454082c502ce259c72382d305c60b3c065805b0abe02ac6788a23144e112c6fc8d6b1d0e0f9c2d78d2b18d6336c1318d331dd6383476b8c55118e01fc49c88cb10060edc2bf83990b02396c58781470fca34fc25685391a92275c285850910522574441831b00150ede22388c7068e0c342d7806f042e0ca412384ad14c2276c39887848017002c39386a083532374495412b92ee16bc478892b088e0d1c23e8177065215644ff87950256233c5138351000e06a41db448b95ba15241bc446d81560e4c1eb422d88da08b2225c7e7118e2b3a215c67913bd0cfe6358ac718aa24dc19f832e819b34ac59387270fea15c453280cc88430a5417241699a7e2b343188e471c1a31ac5638d2b164e05a411b8b630eba1cd208dcc6b02362b1a1c0cd3f159a05a476b8d2b09f239447328317116e26243558d3f159a3b5c62a882f065a3b7c3968ef507023c1c195844b09050cb662a8887160a11c419641079dae3a1c72d8acf0d8a1a1c44984831bf23bac2d18a3f053a1c2445b8451131229947858e510841033e78084990916033a028c10700a207921dcceeb1dae0a7418a819711260ee21a4c315069210ac323870884db2874136411b82d213e2083cac70236041a27cc3e70ca10ee67758e710876178c38783b887c30b8c1f044dd823e2b7210ec21f03a2053c4288393068e08743aa89f288bf117c56444b78b7e1b2a249c3e7155505a66958c550c6228bc0b44477916a2a4a198cab3164a0cc2066ce5101991086732895b1dae3bac24184208893140c0db443f887e1c443dd433f851a24a2136cf0107d2122c144833e82d309b40b48448864b3b8419241158a660d1c08a44718bf20a34362446783da18fa1e2c3470a66283c23685bf00fe219c2238af908fa0f12230c6630655117e072869688a7240433f4451918e2a4a225c5f916111126695898712521e8a215ce5b062a399418b834888433bd418f859c849307fc1858248807300e420d8ace82c30c2c0b0441b95a6231c4bb865c87ff340c68288810412083418c43f78a76184a1e1c9891e16197c346888711263b7c1938ef507850fbe3598b0e8017114400543cb8186102a1e3c3ef0c690a46789865e851f0a4414741139bf2134408943a9833e0684578437b918e21945474369945e2d5c58641dd87262ca40ee436194362bca01cc039159e22d43bb4355959e05fc5148ae28673297c4bb87b7117105f618c8a3a81bf037c0be8924863310b42198adc821f18744bf8333021d0ade50b8a1b0a822be201cc039158e0c2c06186b7080610143ca82e107f1069676b831882b716b42154039959e00e445a89e882271c9c1aa40e78b5a1fca047c76d01ce18ec252408187963c04781850f00e70c544498e65062e22dc4c486ab07960ad4781836513b608cc30a8368807b1ae40ad81e480731e3c04087b3159e231c01e8073134e00e40d283730a661744563805b068e111405a87f3077a023c01283c6807300e40408acf0f66231c3b689770e9617d452c8a53121a0fac492403993da00945668303123a00e2039cacf0102231c01e87b3134e2b1c02d80610aa206940cf80250616050459182b70be220f44ee8925128a01cc28a8112856f2b3c3d981a50459043e04f895081d3396c17340cd8d1a11841b0833881032b4c01e80cd08da16b4563805b01d211142998347056e0dcc52187f3077a023c20f8077010103a656387c7066603a40878b4681d32b1c1858ad301d2101401e8acf158e016c06685510f8e0ea44a6833308da16b422c837b0142009428c8945068a12aa074cac7061600f45678ac700b603342a887c7075225341998ad308da16b4563802501d200744a243a9833e033218cc3190e5a197c11983a906c903a605581e5068a204407480ff0a3212ca1f7c7590ad90ee676b8e65062e22dc1dc89891dbe1aac44382b51ce60d7448d823307d221221eac23306c90d5672783ca8417082c001835487970c547328893062e0f02069c0a70145033656985ad158e11141a383d5011e043c20f807700b60206012848e80732b1c02d8313010201841a384450eda16b45788541079600e43f9841f168a0e9c06680d316aa0c7201cc347088a16b401c43d580c21db456986b7080a0f542a08af087ab00f422285ad07961fcc2d38147080d00e61e587c50072))))) (q (q (q (ReplayFast.packedGroup 6 0xdc447d82c502be01ea081c66d1a560a540058933084235ac4c0836313c23834566849f1a8231ac66d82631a6635244ae823709262b245658ac700b6038c1eb8adb15962b1c566831300b602ac07440fd959a0b7c29f814f04320d1c2df8b1104b212a41588a9680f701ec20340e98b7e0f946b58acd093e35046958c6b04c634cc6a4895d04320f9c5658ac70626016c62a839315620ac404d89e50b0e024431f82f705c60b6442e882d130e2ca44d98e03020e21c432140e3959200d44bb855f11f501164f08e0d093e34ac63582631a6635244ae8237092637e47008727053a0c5444986a704322b1c47582e3008a391c2f18709116e26241e18f0b1cca197c728845514ca0d944c382c10c7e171c47740459c1a08dc700829d13c2124c72780e90af2171c0228641115900d6565819f1596002c266855106e62b34563805b08c62b6c1f282190a662b1c18983470b7e184447e8035055e0324065895480f72254534400b9596002c03d80e3159e1efc4f640e3829e2b1c02d85af002a038c0698189030a08ac18582df04a203de034806b0201038e56788c716a9034e2d7853f029e2b1c01282df044a25440c9815504a201a404e40af81ee0d1421440a58ad6216c081407b95962b1c005814f0a7e061c16f815503260c2c02d80af15962b1c0058977029e14fc0c382df02aa016c2df882b068e12a4266807b004201bc468890e80f72b2c005814f0a7e061c16f8155158e25dc0c980c9013a16fc41583470952193c3a28e4700f63c4c74383e71ad61c6c5408c6b1dd6383476b866d1a560a540718acb158e002c03d8acf158e03244bb81870616034c20388fb14a2029434b40e399ba07640e782630d7203f469987150ab603cc07b89810d02054c1ee847f137a0e1c58f8cf10c0a1f5c0b440af936e16fc266822304421c443ea8407067a2a5405784a8813b0b7c0a785af044a1acc4f98851011b027438b407b8192053c29f818705be05540c9808d0a4e16fc15e809d0956214438b400b80f61efc00589ed159d01ee2668acb12ee16fc563830b1592016c071887d12a21f54095815b00f60dc447d815303561e540368069159e085c03f407b95962b1c185805b01c61f54095815b159201ec15582b912ee16fc47d855f07ae0e4c0a681a904ad01ee5658ac70616016c07187d50256056c564897700f611b20d5c30d0abe16fc54082c516460fcc0b3806312ce079432780f1159e231c0d5840700da01a43bb84248357051c05284ac835323e405681ee82b70dcc295845882572b2c07189510b7e2b1c18582cf033204ac203806d00d22b3c10b807e82572b245658ac70616038c167873919b635ac0058e87158e0c2c56783e71c1a19b4695829518d6098c2ad86810e2a26044bb8269158237e44ba8aab1e262b1c02d87d51a663bac76b8cf111f618c42af8adb07ae07841f28e5b164e1d1439387f50691038e0058acb12ee16fc563830b15922a0402d80c90196038c16182af057a1834095837308c611bc04e8392825704ac0d4840711f620ac0a38153058a24f412b830d02ce02941a3824312ce12b42a089d913ae298457888d309361dbc301892702b609120d4c0d3159d038e56380cb01922b2c2df8ac9011a06a40cc8795080e0cf456780c90f2a25dc46389270e9a23ec415844702a6038c07082b683532b244bb8acb158e0324065808d0256002c2df830b150206a420388fb105608f40a38153058a0c340b380a512ce12b42da89d913ae150457888d30ede180c493815b0ae506a65648acb158e0324065808d01a62b3a0adc94109460bc2098c55f08d904ae49f84e3135e1d6a069cac712ee16fc185805b118e01fc47d89250abe0de42368b23012221c44d98077021102360cf846f0a59004e1bc8adb0bf5002e5648acb001617cc04682c9058e2b3c3df88250eda2064421883b158e0c2c4bb8a8100b6231c40488cb0025023656784cd0016231c5658ac90b5e16142c585890be60f9c7068c550cda34ac14a8c6b19b6098c6b5855b0d023a1c38a8981158e0c2c4bb8f131a662a0402d8eeb1dae023408087d5013e034c155819904d202741b085f5072637e44ba8aab11f624942b7855f02a6289c4a383d719e20c344018407094e396c53480691a7e16ac6a481c30ec20cb2069cacb158e0c2c02d808d10fa1f540058ac90b5e16142c585890be625dc540840b11f6157c0a982c501560fcc236830d02ce018c4b381e50c9e0d0c07884ad0966091c1c2815a811b002c5658ac706162b242d785850b1616242f9897700b60abc16180c9013a23ec03f882b0abe054c223823907e60ca423680f106e2101c0f28323161e018c1ac80d30211002e56585af159208b4005808d0b1a11cc5678025158e0c2c02d88c702561e540d48333020201a410b89268257231c465897710121efc3cc884310761db40128ac706162a0402d8012811b2b24565800b159e1efc3cc884310762b1c012830b044a25dc2d78a8100b6231c4048131055a066404e808d16aa101c03f8101063601a410b408d8332067446388cb045a2b1c4bb876d0bea018401282250b5e0234199844f089a0e64095859e811b2b1c185805b0faa22ac1c983dd07ae0c342af897f03560232098c8c7119625dc56388090f7e1e64421883b045a1db4012830b1502016c009409d829a) (q (ReplayFast.packedGroup 6 0xbb2005c00b159d038e517833e81af00ec16f81ce81a73c0478184010e8a142c08e84dc819b34ac63582631a6635245638c55019a25744fe8005053e17e431f40838196035a022c0cb033a0b3a005cacb00162b4c02280d306660e541a380fd08be03cc0058ad3044a01140698333072a16bc04182b301d22b2c0058ad3008a034c3038ac70b5e0c2c07e845f01060b1c07140f380fe2bdc2238541020d03a6153823881c72b1c565805b00fe111c3b6834715ee11042a083bf0c220e4a041cacb001601140698333068e2b1c07982e31596002c56980d306660e5472383e71c1a181c6fc8c550cda34ac210829518d62b1c0418cdb04c61c5433d868108fe03f47898e5b089a113c7438eeb1dae0b6424c80e3087621b43c58197031e07a2071cac701a6113c22682d909320114565800b15a60ccc1ca8e4707ce38343038df918aa19b46958421052a31ac0418cdb04c61c5433d868108fe34cc07e8f131cb63a1c7758ed701c62b2c1ca808319b6117c41280250b5e33c4318892510ca213c239847501d234ac3ff808b1a7e10946a483ff066103a6577804101d2066c1ff8181088e0ca2071c97501c62a6c0cb8e7108e20ffc678832e81e72b4c112802506160e5416b8199033a0e643bf84c3088e01fa074cd2b0205011602288b501a60ccc446408185be26da022c00b15a6034c19980450f8e17ac5638e470106336c0404083868e16bc29f8193085502061f38e0d18aa19b469584211ad637e44f5868108fe2b2c0058ad301fa3c4c56380d31cb611342278e8718d63bac76b829504c61c544c0897515360c5404088931c9e1c9c041886d08e217e4067c7090e8a0f02041cd2b04c634cc13a818f164e2574440829a808b034c1998911008a22d444640459596002c56380d306660114569822506160b3c06480cb0efe219a022c3471c8e2b2c0058ad3158e0c2c5248cdb044a034c226844f0b5e06640ce83990c1e1dfc06480830116130c3ff84431a7e033c6958c6b04c634cc6a483e71c1a315433682951ad6156c340871513022b2c0058ad301fa3c4c5638e5b1d0e01142fc863f13fa038a069cacb00162b4c07980fd01a62b24074807f15ee24ec2238541068e041a074cacb00162b4c07980d315922b2c0058ad3158e016c079830b004a1f54074410788fa283c2034103950e0cc2069c18701a503a63b680fd0c0e16bc03f8af71276111c2a087f3068e11cc4dd847d0f2a04c2022c3e71c1a37e43368d2b08420a5463582630e2a19ec340847f0e8a002c775898112ea038c54d80e9008903f62f9822c81e7002c5698ac7159603cc0a7853f03260b7c0c384eb02aa032404e40f380162b4c1128acb158e0c2c2d7805b01e61f54052860d0192032c0a382af0d661bba079c3e71c1a31543368d2b052a35ac6358cdb04c6156c3408715130234cc5638e8700163bac76b80f3169a17e413a8b27046e124c07e83731e26396c4888df90e4e380414e80811ca2299467882a481fb0f9c7068c550cda34ac14a8d6b18d6336c131855b0d021c544c080f3169a34cc56385f904ea2c9c11b849307ca2b2c27280fd1e2638346b58c550cda34ac14a8c6b19b6098c38a89811a6609d459382371bf23804393829d1d0e002c7758ed71cb602047288a6519e20a92079c3e71c1a19b469582951ad631ac66d82630ab61a0438a898100162b4c7438eeb1dae1d1407985f31e2603f46fc89751556396c08180e90226391c45a877682073834336829518d6098c2ad86810e2a26046fc897515563c4c7438eeb0dfe1a1c44986a7056a0d94119865f1e16262445b87091536391c45a877681fb24fc03f40f38e8a0f9c706866d1a560a546b58c6b19b6098c2ad86810e2a26045658e8700162b4c775822d1e26396c4888df901c625d455580e9008a2a6c72388b51276249a074cd2b04c634cc5a58b2719e218c2071cdf91c1a08dc24987271c020ee206bc0c907de2252066c2631a6631546a4895d13fa06e423340459dae1d1437f8196806b089c10f85648017011401a8acb001625dc5668acf14fe231c525860704322b1c189805b068e03340a7853f05be061c5888679043a2d942548259056225240798817124a035c29440cd868e2b3c46388cb0c0e2b240668333124903363b68acd004a2b3c4bb8ac70626016c5a389f102021f5404f80cd01c60dc43ca80d681c71db44128acf118e29fc4bb83d707b6157c22e8511061a26fc1518609094e1c844a781af0e0903364bb8a7f118e292c5668219072605640e882ad08d5011602284cc80f72ae43044045959603340cc800b159a2b1c02d807b0b7e383462a866d1a560a5400589331ad6260456580cd030e2b2401a897703422b046fc8975159a127c6a08c6b19b6098c6998d4912ba3804393829d07ce10841b189e115563a1c10c8f13158e0c4c02d8eeb1dae038c1eb8adb07ca0f8c0748517003e053428981d10e8a2b3c72d8045055607cc1a4407b86e201ea066c4cd006a3a1c3368d2b052a002c49984211ad626041b189e1159a08644bb8f1307ce2b2c563831300b631ac7758e0d1dae040c0a7871b0a7e295c0c982df0192055435f80fd080e20ac10d815f1c8e09b416283470b7e2c4423f88fb095233741c6884d04c637e4699897504ca0332081c03512ee2b2c563800b159a0c4c02d8ac90206) (ReplayFast.packedGroup 6 0x5f203acacd060a155c02d8165010209dc0c380f900ea0d3457a40bf832602fa0c4cac9106206220d4cacb0fc206641828737099a2bd41a7889513e2077a0d3cacb0642089c4b684cd15ea0d3c0d28a171592063c0648080834b2b2c57a834f00b60c2c3a68161112a0694014c029063905d60ba8aca834b2b2c185874d032a00f20cbc63d0dd9015e02b8aca831f2b2c0c38161112a27e20c4c76f1145060e5658cf1030506165a5871d09a5040e5ae871b0205060e38d8ae482f72b4c0bd860483032b4c4b6860482ff0b6c243410195960c4c135810080e7056403940438626010a0bdcb950b2905d63ca87e080d701ac0f1416b829e0b7c12d416382961c8a0adc8cd0b9105364438b07011d044e0c382488217225418586f2820f1a2436b40e993a623ea067cac91436280204ec15f0589023e32b85d8811b169418b40738292060a035c41d08261a0a032cd2b19b634fc31f8acd1592282c152404f912a105a024c73d0215002e565800b02262b4c02480651592013c56740659592005429f814f0b5e08943da85dd05be061c2eb809d10a21c4c21f806500d607944be82d5068628a418184af16162b34286848680cb053c2d78851011a2742027c14f0b5e181c549894d0eae231446483c505760d1c5148a328093044c5698225159e002c089804f15a616bc2328b1915262194462859707e2119425f8653130900164c38049000a03a2027c00b009e11dc567404f82262b4c2d78065001624043b6867f1452194c4128347159600942f982b310b223ec4dd8a33047211e44f181510fc62b3c43a894d163205ec03f808f0c7a111c10b8623084e02540b5804e80cb31543368d2b052a053449984211ad626041b1800b14520d1c7238d41159a3a1c775811315a616bc5658ed7158e24043ff81070be63c4c47d897d12f6278c66d8acf1cb603344a68b190f8e103c33e8ae31bf207ac23f854109a22d9c05a831500e6224c7278acd093e350469586351a6635244ae8e01158e31ac03285a3130e18fc43685f9019d013e3e284c90dbe187c027414d8016053423b8ace829b002c514811315a616bc1a38901159e05fc54988c507e2114c32985f3141e01fc1aa89bb088e11f420382b6826b2b2410c82df0bae0962089c00b08a22b3a085c769026901266958acd1a82127c02440e398aa040c4368d2b19b618d46998ac9164e038c0b8819a81d3336c62a817508cd038e6958c5519b618d46998ac902062364593404986d2261a011c6311a5618d46998d4901c500760b38418801700740058acb158e2b3c49d802315a616bc23284f5072e2b1c185846915a611942d7855715ea0d3c4a5895110fa00f401b811f023a0f940248aef00da058c2cb85eb16b5006e00c801b0c31011616c83e08047007445f89e8803b01147438acb0016155c01183e500920074569846500a605a43368d2b052a12dc66d86350e2a34cc1a381a71c8e3834234819f033a1e5472d8f130c1e044423e85eb0bde0b1c2e7843d053635ac69f855b13023524340895d08fe2b4c23280e915a60d1c22b8ed715b212ec08983a312b103a61ec8385097e2612024c4ef0a72083a022cacb0016007456985570046014c1f28169068e11a45678045004a03a423e844700fd0116565800b003a155c011805307ca05a4563846915a611941f283470aae011418588950bd617bc1fc804905b2003423e8111087a17145ad84f1119e083a074c40710bd0076565800b004600742ab805307ca05a41a384690f2a2b1c44a8acf118e056c036895116a90076565800b004603a401284690aae014c1f28169068e007400c8ac706160124567815b00da042a074ce470046069c7068c550cda34ac14a800b096e336c31a8d6b0ab61a0423f871513022b2c07484690aae014c1f2816908ae3b5c5638c6b0bf2040c0868ac71d0e22540a687271c9e13345638e5b0616014c00d80190aae186457a887d06e6018c78981f915fa0b9a0b4c34f06e20f620adc8c709862d4a0a6cacf118e254a074cac7044a11ec23483e50aae0c2c44a8acf059e0b5446385890bd617bc16c804901160e740744049880e0122074c225068e16fc04588bd0986109404f843d09e2256446783850872182a011c02315a61334565800b158e008c0748ad3159e231c23480c9112a101c3d58333124903a618585bf15ea00f427a84ce80472b2c005815b004605341128ac700b603a20a6c22508ca16fc27a8ac715d221941858025007a0ccc49240e98b7e155c23482b301d211942df84f5068e076c1c981e5069a0f64203838508f9008e0ad814d1e26002c2328acb158e016c63585bf1c8e155c7068ed718aa19b469582951ad611a418580231cb6336c74386350e2a156c4c089e108fe0f9c23d84f5112a1bfc01e86870666224c3e38df912ea2a6c38488b7034a3b7c4438e651c9e1c9c06681031a7e21b42e7816509e613b40f2415b80162b2c0ad40238616008a0adc465158e16fc234830b08f613d444a84cd007b2b1c02d8af50faa2b0a011c2250b7e053c01182df030e214401e414d81fa2b2a022c4690616011430741039a56336c31a8d331592063c13a810282630b8c13340cf9cb63b5c37f80ce8257340c682888107fe08344488328820f16bc31687ff08e6020c545410392ba1e2c6958b2712ba08bc0cd40f3850a))) (q (ReplayFast.packedGroup 6 0x3c0478183e90e8a14244ed8157169a17fc2cc888714ca04920f3c8b713121aac62a82a304ca1944123836504a23c1c38c88871ce211c41ff859883973b5c45b89891c8e38342d683471bf231544c280b50396000c5a685f90b322994047865505461c64781829d13b62bec19541cb9c8e31540f287450a0e140415188ef02562bfa092c7190caa118414e405798aa19b402b8793130228144b587a11c8e350456687231442064405f8277011a224c0ab88b7090608cc5a68aff011d02fe7238e5b153609144498a2104ee023473281cb07d101f610a818b118a23241f84015959e106c5668acb15922b1c00a8d6b0cda337431a8793130237e45658ac90e3633c4318814b140a2b3418181fb159e106c5638125017e3bac11a8193073225ac3d0853f030e3a1c1f38e5b00fa38343918059048a079c72388b506f9079e3918a21011a399445b838902ea221c0f386fe80fb25945668231145221d44ab898d165a258403e87a8802b061c18183fb002a020a0e6c1bd0aea27420e5c8b708760a12092cacf08362b241a3804f0b0a04944e841bd959a026c4e0887a824b2b2c567841b159a2b24563804f068e14fc72d8d6b18aa19b466e86350f2626046fc84511c1a25d41f3882b1c8e2a6c6358585118e016c4b587a1030e1c6c74385eb0bde0c0c6a084ff039633c40fd8eeb0c622494266814b0e4628840c8808d116e0e243538e65024a29fc4bb8e730c2a1bfc47989c903162a7c4df4125910e299c132824706ca094478382630cc61954328859918fe31f45588125024606f42838568807f11ec01f41cb830e1f84566404f959a2b2c567841b0396013c2428199033a0e6411487ff158d072e5668acf08362b2c0278ac70192032c11486b3161d04166fc8c55142e33c44ab8e0d0e4628840468e65116e0e240ba82b90521027620388fb07520272027c2bd159e106c5668acb060625dc46383470b5a2b1c02d804f090a247c0cc819d11f6249426683a915d6157c4f881050faa15043598407016a004a0afc443087a209c594848a809f2b3c20d8ac71d0e2b2c566805b057a2cc47068df91ad619b40e58cdb0c6a1e4c4c0897507ce25ac34089770462350406580c91cb631ac0cb8e47153608e447d807f099a157c2238cf103d218c4775813d0e4628840468e65116e0e240e6841b0606285c542818907521edc183800102be013a0e6ced713121aac14b839902ee101c1f383d715b60f943a2820903990a5e181819902be02842c941cd98aa090c1328a65052e166478384711321065e49d8197108a0ce20e5c2bd068e2b34567841b04622b2c181818705d20be44b781cd039608d4563819314f20e64358840716520eb215ecacb159e106c5668ac90606292215cc88714ca39c4739843b0776166215bc44700fd0ace6a08acd18aa28840468e65116e0e240ba8291110e29947388e73087611c4159427580b2091413b88931c8e1a9c2f18274817f08c4547847b080a02fa133c08d116e09147328893029a099a15ac23910d613447388e73087610d40a542b3886a1662156c8b71cca0e24142c88702eb0a140ba421d8b32221c532821d1cc909ae53280de8493221c1c4818594ce1aac124836505820994430826a82db23940b641759dae08ca01fcacd159600fc0ba413d9a822b3462a826d0296061409e42ab95960c2c06488950f2a05d40af82c51369096e192838b04b609ac14b8f0706fe0caa127c93b032e2262119c3570716093c119836485373bac14d42338466099413584571dd61c62133c31f06ae099a154c04107590a8e45b808f13121c64783829d8d5609ac14e427780b228840c8808d04ed0a7e7238a208487016406f808d116e262413282431cca224c353824706ba0944783814d0e310a76128824706c90a6e131826b048e0d7412884ff1e0d0a5e123825106b9064672d8242831b19b402b87f105ca064433d89810f4221ac11c8e711ce610ec268891b031909de44988b704ed0a4645b808f050b299c355824f06ca08cc27f826484eb1c2412788b704ea0d9213bc989063e099e133826507a909d64c482650465004e199894d002509c622182f50b790586565819902c109b633683c7159509ae786829084cf3c2c15442659e160a42131cee11de9096e76f866e84af380c56242519e2628b2127cf130569092678982dc848f3c4c332424595560c52121c685062908e623f8314845b2aac34341918322174a115ca350ba508763268e5081bf28fc72840d181a2037a080c101158d035e06b8ac880a3014456340d581aa20a2081c21d020508a65508ad2843b015c339411382262b2a10ac1cf16c9083e5278a75149908360c9879b03bd07e616f89d50166022c42a41ad845206b20f9cacb032a0aac3ca808b016507a6565830b08f61e5416581611129063e23d818e83c30d1c2d6853f11d2064c1cc41db916a1dda0ecc47b1596044c0c7830b030e155c02d8405019202140ca817307e60e4c1a0834d0e8607f41b78af5089a0cd20e7c93f00fd06e6564864101aa1bfc414821500760fda08ec11d0a762b720d7c297163a052412b403d880a1ffa014cacb066600a401e41ad912a02020d5c00f159505f65698a4f14ea180a029ce5b049d00ae565855707ca014c01581690f29001662a8cdb0c623504695800482cb391c04740f98682) (q (ReplayFast.packedGroup 6 0xc2c54685ad068e01fc49d844702ee2b2c4da816700fe0c1c0fb84470aba031a02bcac7159e106c0208ac900ae25e447d4057802a2b3c4208ac7083600dc0208ac9106211942d6834715960c2c1f8889903d618f4419884b00ba12fc26284b9060e06641cc8a7d0b2d00de5638acb159e00544208a8d12ca00dc564818907fa226442388730fda026405f8a291592285c4b28056817f285c4b2830b07520b140b389951371026600a8acf108200dc56481891132285c55a4057924a0ccc0d24037959e005404c8c550cda33c413687f105ca2b1c565830b083621046b582e90e36061c1a3853f01ce089452482df029e02042f781551222032c06480371bf21acc66e85dd03ae27ac52086310dfe0804115850913021e8402b8a291c1a076405f880d18d5015e567841b002a2b1c0a7853f1596089404080cb01921acc58b830b12ca2a34020817f00ae0c3402740e792ca2b2c1858a8d118a21cc3f68995008205fa05fc2371dd60f9c72d822d017b3a1c03f81cf127637e47238723021a288438482ac816b0e240ba40578a7e051409c8b1714d9013e35984070732229a020cacb00b6064c0c382e906162a9423d8161031e065408983d10d8e125c0858895073202140f284c503fa08042f780f8806300c436e403792ca19da00cc407002500565678911159e2b2c5668d6b0cda37e420d823107ce013c7438015158e0494678803f04da3bac3c9896b13021e8400c84030aee240472d8e0d12ea00dc0208ed703c2336c3188057159e24ec03f40579c8e0ad454d8893020e04f4635404195962b3c566841b0462013c2d68ac70032100c2bb80371202383420287950b0633c4136805b068e17ac2f78df9060635ac020853f0942336c35e863107322254203883507f20e840ed80570e46052c1ff824b083d015e6b5866d19e209b43c989811bf22b3c20d804f00322404706897507ce100c5658ac7159a08c42bb8037008214fc0ed8e471536396c4b587a119b618c415a803f1dd6049474382b318d500de56683030136200444a892c803335ac3368cf104da25ac6fc879313021e84567841b158e00fc7758125002a20c42d68347009e3a1c2f585ef07ce2b341188acb017a3b5c00c80e919b618c402b897d12f2102472d85c7006e2b3c23b8104806f391c09582b50296224c50284d1020e383458c82b707e20ca4329805b0bd617bc5668231060602d42d3815101ce0e9c17787c507920f34108803704de042202bc015162631ac6b58acb1bf22b3c20d83e71d0e00540928cf104da2b1c01f8eeb0cda25ac3c989810f4202f476b801901d2336c3188e0d12ea041405f816f02e207b47238a9b027a015a083ce470e4602fc510816f02ae023473285ff116e0a1205fc19b02c602fa05ac393038a15d405a41059ad631543368cf104da1e4c4c08df91c1a25d45658acf0836013c00a8ac7017a00640748cdb0c623b5c4b587a1007e3bac0928e870bd617bc1f38d41159a178c635813d1cb61c8c116805904ea224c3848f0108021d1445b8509169a08740ba40e980b62b341818187046a065c4be8473112a13ac0dd80e8803302f4678826d158e2b3c20d85ad068e013c2f585ef159a08c45658d6b003211dc0bb82b68033383400c8105037a05dc0e685c7087a336c3188213029504166b5866d19e209b43c989811bf2281411f80bd1dae25ac3d08acf08362b1c01f8eeb024a3a1c1f380190e4602fa05ecd6b0cda33c4136896b1bf21e4c4c087a1159e106c563803f1dd6049456580150b5a013c74385eb0bde0f9c56682311a8225945898e0d12ea02f40828acf127601fa082ce471536010429f85390922336c20486311cb6171c122812b11de052c0828c6a80832b2c5668303159e106c118804f0bde17ac00a8ac700b6259408c816b002a285c4b28acb158e016c1a38acd159e106c1188303030e08d40fd839300820dc457588fb112a057417540419316079441889f50c4e111c02081bf020e0ebc1f9416b8312071c1b88aeb11f61da42af8847052e2494203889502d5071e0c48015142e20c41a38acf15960eac1d88041088e1ef4083876915c6211c2af8379124905ae19989f082332b341c981c502b22ca410281f503de157c32540bd9ad619b4678826d0f2626046fc801512ca2c4c706897512d61e84567841b158e00fc77581250b5a0d1c74383e7159a08c45658303004210ec04d80191c8e06f44e08a9b0fc60a040438e5b02ce1c2444e88b70e0e0e240ba88871cca2884391814b0c6205ac66d4019959a2b1c04d802100322b3c20d801510620d1c02785eb0bde08c456583030d2624ec458803d0512024428d828b0dc2227c05e8969087a101c08c86d51652233c15441c5959a0e4c0ac828f04fd065e2d68347046214fc11a80b50b4e0e4c0e281c7136e0eb41b88894824b2b2c563805b002a2b3c20d85ad068e013c74385eb0bde0f9c56682311bf20c0c6a08d6b0cda231c2c485850af211447068c6b19e200fc1368eeb0f2625ac4c0868112ea04944bb8a85142e1ee457186770abe0ea409b887305e20c1c4ca8488824b04942c2805b068e2b3418181870a7e169c0da81c707e62d4c1da412599b618c40928acf032e0052092c1bd1cb6049409e8722824b391c76b8e0d1bf2315402c8a210322023444988b7131239940e5853903ce) (ReplayFast.packedGroup 6 0x1fc1cc88e3025d00be0048acf159a2b1c01d8acb0626269440581cf068e011c20d8235009e0024567803b1596073c3b98771158e14fc42383471042106c344835b013e00ba027c2bb108a111c36189f5073201360bb8392805f016c01282e9091e0adc0174047927601fa01dc53f158e2b344b28009159e105401d87af0f622bc456586fb1336009c13088f500fe111c1a3804080770024567841b10422b3420a8ac7004a20640c98305159607ec02d8235030e003c1cc803b06e2230c03f812f0abe24ec1998299006d00ee0048ac7159e106c5668acb030e064c11a839900b60c140fd85ad068e009420a803b148a01fc2af844700ce0fca020c9c70d6900ee29f88210d2624ec36d877d072e189c0284037868e215c15b88f502ee0e4c4d840318d1223241ad402f959a02e41d8887f0246077200ac3e5007629da009c079022d002600a8ac7159e2a3420d8acb061600dc2d6804f0abe0bfc0178001118a21cc00484050f2a0b1405583f302ce249402083330b06054c26f896700262b3c20d8ac7009e28a400a8acb061600bc4628873172e2a3401b80010062002420287950abe0bfc1f981cf1bf204dc020813f0506391c49c82c502ce2494199815309be259c57e85830b1217ac2f7894718d6396c66d8ac907ce38345138a230b5a31543368cf104da1fc46b588950556028455484ad1302049c4eb850901aa220c0c6880d0179004e1998acb0faa0c740098063080e193c05084ac80832b3c01788c508362b1c0278925128e0ccc565830b000200242028795058a059c00a8137027e289c5118a8d12720a0c0e7870b1c8e37e40238ac715960c2c027802f00022b3c20d8009080a1e541628167002a2a34439833302a6137c4b3894705fe157c0558c6b1cb600dc462803119b62b245148e8707ce38345138a23172e16b476b8c550cda33c413687f11ad6032c44a82ab0d66028469f8aa9095a26044eb89db12ea13a44418615153620340c68aa70e121c8c4498651116e288432a808f0081011e20b82cb12a2089c49140418cc6096a004cac7159e0054546841b006e013c0178001118a00c466d8ac9172e1fb44398a291d0e0f9c70682ff144e288c2d683471dae31543368cf104da1fc4565830b1ad600242f785eb124a0ccc635804103420ea41618795019e28643ea831d12a227c40348df91cb6034c04f8d3f15520c2425389810d02237c2d589751c8e135c21181c3000e1d8454d843d087213a41228add101a2a9c44987230ca228840468267054616144548eea80832314492833302a62e5c17f855f0b5a0d1c565830b058a02ac1f9816709be2314492833310e6000409b813f15960c2c141884500de111c21480f103ca0c8c03183590902217405380c90556028a004cac7159e0054546841b006e013c0178001118a00c45648cdb172e1fb44398a291d0e0f9c7068a27144616b41a38ed718aa19b4678826d0fe22b2c6b58925066631ac02081a1033206741d48795019e22541a98541143202144f88df9017e254472d8d3f15520c2404f806913021a0425384d7084625d448d89190862110c0cd83e909d22034553872314ca090c775800906022562020c2ff0abe2b2c18580ab118a24941998001026e04fc20d8283108a01bc10b839306f20dd41a9824b11c100c617f855f15960c2c0c38041167202ac1f9892500ae0c2c5288167068e16b429f88e903c20bfc199815300de0c3435c89670696240c44a81b109d500be567841b158e013c17f8a270abe00dc2d6834715960c2c00a8841151a013441883f1113218f40f58939018e00bc202886508060e6435988cb0f2a0584050884b058a0fcc2d381670a8214f42b084e704be275c4b3830d02a62b9c073402f959e106c01b804d002a210444c81eb07e2093c2d6834715960d84578807f0a82111c017819908fa0362017c04f145238340268015159e21041f8841b01320d846fc8d6b19e2315456380370abe0bfc44c81eb018e336c318826d0cda1fc456585eb0bde093c03f844702ee0d1c2d6842907fe08ac4c0897507ce0b944f5868115e2150431e8293106200c40bc8c6b06160b1405583f3005e0e4c0238e5b1dd60e9c2ff84d3045a017c40687c50b0a02f2073c44d112d0266567841b158e013c00a8841009a00dc44c855f05fe07ac1278b9707e216b41a38acb0eb62bc403f8541088e05dc2148099033211f406c40998b5a0d1c565830b01560fcc04c83930d660e9c02f87c481b31acc2038af8818f2b2c18581870a7e0fcc0da81bb0b4e13ac06486b2809b2b3c20d8ac7009e0bfc2af8037068e2b2c1858ac905d2061c0c981e107e6031c2f78b3500ae2b2c0c38b390b5a017403f86b3088e01340b940c795962b2420d830b068e16b40f0819314f21acc02e4057927622d4493404f809e25e402b88fb159102fe46f810e80af2b1c5658acf0836013c0008187002a2a344bc805710e626d40b38a6f05be13aa027cacf002a013c5648841083622641f881eb006e16b41a38653146601fc05f8a0f073102fe567841b0b5a093410b409984760324165404f959e106c01b85ad068e0054420853f11d2013c4be84a503d60e6402ec07f039e24ec22380d8809f00dc567841b00ae2b1c00a805d15960d1c2d6853f11d2064c186804f04760324040405d9596016c0f0818705d2)))) (q (q (ReplayFast.packedGroup 6 0x2c0038a1700122bda00ccad3006200cc6b589110a4238344f08b11030e25747438df91c8e0f9c37d82370e462a6c7758a210322023445b869f030a0d1c03e86ff110e396c732401387ce2a6c11c802f144222dc732869f02ea0d1c29f888713f61bfa004cac70002002c0038acd15960c4c10f8acf12ca0204524818705be032c0648035068e08d40a780830d6601f4203833704b1001e5678acd15962b1c189800100162594564800715a6087c2d8800900b6004c5668acf000e2b4c5648acb00fe24ec22380408027004c0ac80730292151c2898a51025203cc17a85cd0031004e0008ac9159a001c569821f0b6209541c98acf0c0e2b2c005803b0b8e17341a3814f0a7e27d407989fb088610f40f2801315ba1404520403b80022b345658acf1592001c3038ad3043e16c412a8393158e00ec01e8193006a1ea201dcad308b610141a382350a7e1d5411440358b06086c1cc400980120004567800b12ca04cc3fe840e801300045648acd000e2b4c10f8acb158e020404180e5029e100c1b883370269001e72d8ac9006638340008acd093e31543368d2b052a24cc6a08cdd0c6a1bdc5598acf0076001c0c18937046e10841b189e107ce002c2908e47021a091456386fb1dd6259404b8cf1118e05f425a8acb0e363a1c0e789251bf2253c635872309d216dc510802f14ca399445b8389029a0612003c001001600ec25a8ac715962b24019805b159a2b3c463803514fe0c4c4b285b1039e232c0038acd159200ec5658ac706ea0dc400e40078012171c2e6857904e2011c0038159029229440798018800f00045668acf006a16c412a839303ca0e4456685cd0b8e173c5678acb0002002c4b2882702be253c1bc8529000e157c1e940099592002401d401980322ca41868ab907b6152424e404780b6005408f811d131501061a3823508fa101a00ec18705be037401e85850436077a004c001159a2b3c46380350b6209545658ac70626144c1c981cf00b6061c16f819301ba002401e85890b0a086c0ef833b066e0d444fa81e5088e005455f807101d6007201dce5b158e2b2c564803300b60f9c33680011a560a544998421159a127c6a08cdd0c6a1bdc559836313c2383456788c7006a002c4b28d6b0102177416f80c912ba24447438783046e37e43918059048a00bc45b83890076148446b8e470b8628841588e6500823bac03a855702d2132c1064041959617745648185029e221c2eb86fe807703240c982df00b62b3418985b10b1215e417485850bde0ac410d81df080e0cec19b864913ea2a6429d843d002a2484077827c806711445674031942e2bda017c709011a178c14f40138b8e173447f821f0a7e053c24680f315ba2ca40094019959a087c00c4029916e02d2013ccf104d90066289807313962cb2009c54904b9003e27f8327064a0d7c14d4009807a064c23d86bb041900060048acf0836004c3d38a8d10822b2c00c876d07fa00943cc8af704e62b1c486800f142220cc02d8899094a211c366807f10ae232c000887313fe111c19983eb133e157c455897f12320ca4202879502020a8200cc009159e00a40098acb1082106c564853f068e16b447480190ee21dcc15d8001158e0c2c02d81cf00fe215c2238333007600cc1cc81df01ee085a00ccacf083600a42d683471592002400987a71596061c29f88211032006456383110326016c0f081cf00fe0174223847313761acc356803b06a6157c1f98173036602ba00ccacf127601fa009cacf08360024566802f15921db411880310f5e2b2c009884706f6009c4194013801200c44928333159e106c566802f15921db45658303158e016c020831d0faa27c401f8027106625c400980010abe1e5414b80ab00310106012800880632b3c20d8009104200bc564876d00c200a440c8311068e16b40208ac7006208f44bd873b02ce2b2c02d804710ca01fc2a1846b088e067423e80d8808f2b345638009005e2b24018897b1596016c39d8167047a0104567841b005216b41a3876d10422064188802500c201fc492854308d6111c199819d13e20e6406c4031959e00240178ac90eda208440c8031108e06ac4194031958e00240178ac90eda208440c8311159e0094566841b1596003c02d892510660ccc4f88b4711561f5401881e3094a00044ff87950abe0a5c591801880832b3c45a89e8805f2b3c004802f08362b343b88773050616b41a38acb046a211c563805b00820dd41b8840716aa2d4c1cc82bf025d010656587730ee22694566830310160a0c0e7841b046a0104223807e805f2b34567841b046200a45658187005e0d1c2d682e9158e064c02d81e100ba01fc4be89bb0d66111c0c5855f065213040b9843301e210b457388fe80831b0c1cc803680770d1c29f8040806f0d1c02689f4805f24ec03f402980122b3c4b2802f151a21040608ac715960c2c4e68ac900521dcc15d884704c221cc4cd899502fe2ad417f83d102a60ccc4924029801200bc56587a712ca2b3c42080c1139a2b240c38ac706162a3420d8821082a009440c8a4515e2003c2af82ff133a266c4cc83f3164628f41308203052618e430b8089113a00dc4a68028806f1b344338036805f00244b2802f15922732017cacf08362b34004803b159608d4563805b0ee21dcc42385ad005e0dd41b8840716aa) (q (ReplayFast.packedGroup 6 0x281c2e08ab50ede01aa019c001001625945894015958e0004678801319b618c456780151ad600dc01984cd1c8e1bfc3368d2b052a09b438a89810ab6278472d886b1c1a3a1c1f381cf1bf225d454d8709116e0e2401d8eeb02ea221c7328a210e46038c635403b844a2b2c2ab816108f62c0444a803b080a021201dc47b1596016c11285b1061607a43ca82a7098e1354204403380022b1c005800f1596016c50b896500662b6c2af8a0880670004563800f1596016c01b82250b620c2c0f2803b0abe00cc05287d5014222541cc833b00dd00ee000800b142e25945044037958e24ec1cb8ac70002002c007800519e231540098cdb0c6200ec775882b0cda34ac14a826d0e2a26042ad89e10dfe0f9c7068c6b01c608dc72d822d0d162a347438acb00b608942d88a1712ca0e540e7894f1bf21c8c02c8709116e0e240ba88871cca037c328803707be2b6c1ed855f061a2b8c22489be806f31ac02d830b03ca00cc43680a50c1a1f540328147092a0abc3f440158002002c00789651625004e000800f044a16c4563800b15960c2c50b896505be061c174805b00261db40308025140e0b5c1f985ef038206fc0d783aa80272b1c000800b001e2b2c185805b05be061c11285b1142e259400980150afa04843a98a0713161de43bd81c912e61b7a009c001158e2b2c16f8acf039e16c411282e9061629242f781af0326004c00381e5068227d4223807e80272b3c49d807e801f0014000800b001e00dc56580d7002500de4608ace80272b3c3038013158e00045648193000e0e4c0f2834113ea111c03f4013959e1b32007cac9158e0014000800b12ca0b7c5678a8d1596003c0008ac715922b2c0c3830b0e362b3c01e866d1a560a5466e86350e2a35ac4c0855b13c238341748a491d0e073c2f78e5b1bf225d401f8eeb19e218c4018872300262b3c45a837c8027391c00985890b0a0d1c3d2853f006e15a40eb812d0081003e56989ed118e089c373800f0fce133403f85c30c1a111c1c989f506760d044848894808310f447f403f844a11ec0d64007844a16c4576888f000d00f60008ac90016259401e8acf1596061c4ab8a710a82074c01f85b1044a2404576807f03ca111c07d403f88a22b4a01ec477159d00ee565805b061618643d5816112961f52019c30b0196067402589a88063280c5af84b113f90066565805b1226137c363400f8f0e1dd44db40098002002c51480ba800f089449740058002002c4b28c550cda34ac14a8421159a3504499849f158e2b3c0038cf104da1bdc55983630012336c0028ad30062231c5988d6b0a42235c0be8e0d13c225747238a5507ce08dc54d800f1bf21c8c0c88a21011a23ec74389250352288c51388b70d3e251c77584e918d6220c0c2865b00a5003e000800b000e2b3c0028ad312ca056c49f84e10eb50016000800b000e001450b8af6800b00640078d6b158e00fc77583e700022b3424f866d1a560a544998d410016001c678826d0dee2acc4ae800919b618c45a5857104ae2b2c72d815908420d8c33e8e87142e2b3c563831312ca2c4c7068a2500b2064401788b70d3e05d4002867107520b12002cacd093e34ac6a0826d0dee25747068a251d0e299400280df02c900660078ac7007e3bac6b583e7159e396c0e78001159a127c6958d410016001c678826d0dee2574336829512662acc4b28b131c1a08dc21083630cfa3a1c0048cdb0c622b3c5658df90e4601640c8802f116e1a7c0ba80051c8e28840478e65003100167068acd093e34ac6a0826d0dee25746fc87231d0e178c4438c6b1cca0014135400f959a0004563803d0016001c50b8acb0626259404e8001159a127c6958d410016001c678826d0dee35ac4ae866d052a24cc5598b311c1a08dc21083630cfa2b1c01f8e871596016c1f385b1043e002466d8631159e0c4c01d8b4b02b2144c2b88e5b0b8e17342bf8579144a073c02c8191005e299445b80df0d3e39940a681d10262003c16c80450066157c103849d07ad00ce7438ac71596016c000800b000e2b3c566831312ca192c019830703ea391c2a486550416198a01dc001159a001c5988ac71596016c2d8821f0082171c2e6803b0abe011c1eb84cc80772b2c000800b000e2b3c5638acd043e01042bc81cf1cb615fc2e685c7118e00fc6b5831312ca192c01d82d305f60244022815f00661daa023c04505610106000800b158e00fc6b58acd043e2b2c13d8e5b008219c401d404195962b1c566821f000e2cc413d839300b6157c1eb84cc80773bac000800b09fe3a1c566849f18aa19b46958295126635040038cf104da1bdc559842106c6257433e8b311c1a08dc1f38df90e4601640c88acf005e22dc34f86a70726002466d8631158e00cc7238a211cca00ec5a685f90ae229940a68a6704ca091c1b282511e0e098c0f88c6a80770004566849f1a5635040058cf104da1bdc4ae87231442399427f866d052a24cc559842106c619f411b805903222b3c01788b70d3e1a9c0048acb0dfe221c5338265048e0d941288f0704c6198c32a8651000a31aa019c0010016001c50b8ae316622b3c53f8acb12ca1a2c46a81b7129e14a42818a308033221c32886ff169a15c2004c66d000234ac14a893308422b3424f8d410016001c678826d0dee2acc1b18acf158e2b2c4b280190002) (ReplayFast.packedGroup 6 0x3e00d801700022b1c40785df01a2006c00b8001001e2b24001876d11420fb44ff855f012613dc4e184070051005e0078ac90eda00ac0018017159e006c00f8227081a0084492402b959e001c1b98019142e01fc223811480432b342a8837306f213dc1c9401f959e27b200bc021003e00aa007cacb001e005c0128227081a2b344938447006e0094113803a806f2b3c0008005006e228446b8b210aa214dc2928a430b862b1c12a80428077003c179402593da2b3a00bc01b159d00460088017004900ce112803280730b8400184fc806f24fc493400b8006002a004c003001100161b980008007000c002402b80562b4a006c00d15a500d62288ad28067268456940318b1e2b4a017c0b3167900ae56380c3077a133443e401d80022b2c00e878e8053016c04f809b07260de403d40278006001200cc01915a500961cc84bc804708945698227043205ec0068acc803b1db413480148037231c5694019918e1f0200ac2e10795004e1c9878c801f000c002400d95062b3a005c7110fee077a004c2211385001e0058005800a000407e8aca800b2b3c20d400380722b2a000c00100162594002800715a62a0456788c113da231c3e186e715962b1c1858003142e23ec33b83a9058a21cc09d8167131e069c4dc4003959e000c0038ad3000a27b4000800b159623045638cf10cda34ac14a80270e2a35ac4c0855b044e1c0c7238ac919ba177438d8631006219f404080c912223a1c22881a71bf2383477583e7080e28dc0ff86ff1cb60052003c001001600245658a1707522b1c185805b12ca23ec2af83f3000e336c5678af7001e001454682c515d61da43b78847124a0ccc0a984df02ce0c3437286151ad631543368d2b052a33c413687151302156c58989e10032391c7068c6b09a618cc081810d010e26e44e28afd128e289c7438939039e220c6fc82a502da2994046808f0052264c4ca87db0f860982003c003168a0dd40008009159600640098007038206fc35c8447127e0a1a004c0191c8e000411285b1159e2b1c0018005001619b4695829508422b2466e82df05d218d438a83e706ea0dc400381f9001a025c01280090c0e24e45658cf10eca38346fc830b0e36061c02d86310bde19ec50181d904f20cc477589751536396c11c801b158e2b3c00680010006002c4b28ac915960dd41128371004a01fc49a8939012e0b7c0028a8d118e13343df801d124a2544107894f013e2b7c41d86290ff6214a00dc01b0ee21dcc423892516aa253c0dc80bd004604bc69f401b800234ac66e8cf10c622b24565871b0cda0a5431a871514060cc4563805b159e000c03f8447126a24e41ba83e70b6200140058965118628042af8a2703a60fcc0dc880303ca02f41a08743126e10a451780351a7d00360008225159216c4001837103f200641ba8007158e0f9c3368d2b052a337431a871505d2391c5678d6b0ab62604565830b030e00fc0408a49001a3bac03f8911112a111c6fc8143146e1e842eb81fd04021ae437f83190682109c2c48901006a396c7068d3f10d6033405e4019959e24ec03f4013959e01fa006c30f0bde29cc012879c80070014000800b0006004c5698acf13da1f0c56585dd142e00345634015821a1c8c11c8a211cca0c5c1c182488027000c0098001001625944e685dd1595004e0018ac71596003e5678d6b18aa19b40008d2b052a002c2ee8cf104da1c544c0855b142e0c2c11285b111ce2d2c4b28b131c1a27841f3805b001e3a1c6fc897500260054475825305be02540458cdb003208942d8847b03e607a200cc6311dd600c439180590322006400d80010b62089400589650616177450b8b1300b6004c00a8253012a006462a866d1a560a54678826d0e2a26042ad89e11c1a003c6fc8b4b11d60b7c66d863100621c8c4ba83e700b206447758e87000a2a3412085e318d6396c3848029110e399406f8a6502360a9469f828d03da21bc44e87df079d006e7238a21011a00a40478a65130e396c732888708e20d9c6354019800217740058a17000a10440064015969e02c405481a1140e07ba009c0b7015a07bc0fa81a1140d0036571800c801f25943a983a9164500361d4855f1645000e002800100162594563800f142e2b2c185800d0002002c007896500062732006cad315022cc446986e70302016c3e188fb099a0ea433b855f02a60064183830d02ce0bc44c78966800719b40008d2b052a002c0078cf104da1c546b589810026336c3188015169a00c45638acf0066383411b8005151a156c33e83e500063a1c565805b07ce00dc00d83330f8e396c6fc872300b2064401788b7071200347758175005618544438e650076288200dc0370cda000469582950016003c678826d0e2a35ac4c0801319b618c400a8b4d00622b1c56780331c1a08dc0028a8d0ab619f41f280031d0e2b2c02d83e70616285c4b2801b07b60f5c775830d0abe1d4c24385c1136a192c5718df9045e059c46486830e4607d43eb80590322017c69f8a2f130e299406f808d116e0e241488993132a1b8c723844706d900ee72388b507e900ae54689650e9e272439f84d9137900361f28acb0616155c0b08917099e137c26d802b001a044201bc00f002a2b3c01984cd000a0004005800f00920f940018ac71596016c50b896500360f6c1eb830d0abe))) (q (ReplayFast.packedGroup 4 0x153c2a282fc8023000422280930012030c1708a7b01da14d41a083730002111404980090b7e14cc07a83b2800f001c004400f95960004013844501260024061800b159a00340cf830b00aa00543cb82270046007419d83770036170c4c185330f1203d43f980771115002e0098ace800f00040d1802c800b002c000800f03a900065658007159e00645638001132600140b3881c800b2b1c02d80010aa22b3c0098005002200a44b38837124900460078021158e00440038acf034e2b4a014c01107d9003e008800e804f0044007402580222282010c011004900660088018801b0044006401f802200d200ec0110061006e0088594802f0044352401380360046565801101fa0002008cac7159620e4005c009159e22d44f440098002009c04985bf002e11141a38789003a004423e801f044a0b8400488790016101c009401f803a00e4000401d9142000435b8865003a089c302800d04322b3200ec0270002005c1a38445003e22843c485bf01262b1c17080c3003a00bc52185411401007e5638001012616fc00b86b7088a0d1c4508375168a0dc41708009018a002c00e806d140215041d38acb158e016c00080db091d005e3038ace80130b84004400f9596003c02d8ac6801f2b3c00d800f159a1912007c2190606006c00783331249) (q (ReplayFast.packedGroup 2 0x2c170802305a20c2c56540078002000c008800f073e0e941c7839b000e1114049800901860b842df86b7159e05043c48013000211143c485bf004e024c00480c300160b84566800d152203c407f89970a9a11bc48b82230a3e14741664013877a14d40178437085e01dc38880e1003e000406189171116) (ReplayFast.packedGroup 1 0x8ac70009000656380010006024c003800b05c200242e1803301650026566800b004a005a003c007001624ec49340078002001c00480270186))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880080004000000400064000000000000200460a0000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880080004000000400064000000000000200460a0000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880080004000000400064000000000000200460a0000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 77, 79, 85, 86, 90, 101, 154, 157, 158, 174, 202, 219, 231, 235, 250] 0x4000880080004000000400064000000000000200460a0000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j16.mp hpred)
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
    exact (j8.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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

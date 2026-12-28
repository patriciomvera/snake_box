import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1b21e42c857) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23a4738a9)) (.fork (leaf 0x11218f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1a233448851)) (.fork (leaf 0xde1ac2782f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1da344668c5)) (.fork (leaf 0x103163) (leaf 0x128820))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x115623444))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1742a84d) (leaf 0x12581a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea35462855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x20238440861)) (.fork (leaf 0x1da2b45582d) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19e32c6388f)) (.fork (leaf 0xde1b43584b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x87)) (.fork (leaf 0x17e27c4781f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13224444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xbc5712e0)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c634c61883)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2744a893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61d439863) (leaf 0x105603262))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22c454889) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x138840))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb355f2bc)) (leaf 0x17e2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19e3346588b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x17627c4e89b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc39857) (leaf 0x110619430))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x14227c4e89b)) (.fork (leaf 0x16e2d459893) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a233c668c9)) (.fork (leaf 0xda1ac3282d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x14620c11803)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023045e8b9)) (.fork (leaf 0x1b61742d84b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3b47586b)) (.fork (leaf 0x1a22c448889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b635469853)) (.fork (leaf 0x10c16f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb214424809) (leaf 0xda19416825)) (.fork (leaf 0x15229c52889) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1da374668c5)) (.fork (leaf 0xea1a432825) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2844e895) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x102a03) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1d232462889)) (.fork (leaf 0xc217c2d84f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x2023c4778b1)) (.fork (leaf 0x1722644a889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d439855) (leaf 0x10de14266))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d61ec35863) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4e899) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x2023846f8dd)) (.fork (leaf 0x15623445883) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xc05792f0)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19e324638c3)) (.fork (leaf 0xfa1742d855) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13e2644b893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e61dc39863) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xda19426845)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21a432829) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1be2844f81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x20220438841) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11b806)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d636c678cb)) (.fork (leaf 0xe61ac32863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b62744d81b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c23646a859)) (.fork (leaf 0x1021e43b839) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762dc598a3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1c234467891)) (.fork (leaf 0xfa1b42682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xda1341680d)) (.fork (leaf 0x1c629451883) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19a2744680d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc758730c)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x37c3f8600bf1742b84f03e)) (.fork (leaf 0xf21642a849) (leaf 0xcd593242))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23a473869)) (.fork (leaf 0x14224446889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae35469893)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3446684d)) (.fork (leaf 0xda19431845) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc3585b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b232463889)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13225c4a889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61bc35863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x5a034)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1be35c6789f)) (.fork (leaf 0x19226444809) (leaf 0x126645274))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x11d80a)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1aa334628c3)) (.fork (leaf 0xc21742d855) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1111d3)) (.fork (leaf 0x1e61d439833) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21a432849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2844f88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b63346588b)) (.fork (leaf 0x10aa13) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62744d893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762d459893) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a233c66851)) (.fork (leaf 0xe21b42682d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x15222414809)) (.fork (leaf 0x1822844e821) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x15a2744888d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11f88e)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1a631461883)) (.fork (leaf 0x1b617c2d84b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d638c6586b)) (.fork (leaf 0x16626c49883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x103e00260))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622a452889) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1da3746688d)) (.fork (leaf 0xda19422825) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021f43a83d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb155b2b4)) (leaf 0x17e2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xbe16c2b84f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1b22e44c889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee35c69857)) (.fork (leaf 0x1ea1d439865) (leaf 0x134838))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622b448831) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4e821) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e63ac738e3)) (.fork (leaf 0x15626c45883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x11e88c)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1742d81d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e61ec39863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1a233c2884f)) (.fork (leaf 0x1121ab) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be3446784f)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023fc60881)) (.fork (leaf 0x13e25c4781f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c237c6789f)) (.fork (leaf 0x18622c41803) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb956b236)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d636c6588b)) (.fork (leaf 0xe619431823) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x114621440))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x1ba354668c5)) (.fork (leaf 0x1e62dc59893) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x13a2540e815)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x120890)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xc21642a849) (leaf 0x121812))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14224447889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x105147) (leaf 0x13a26c0e81b)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a23346284d)) (.fork (leaf 0xda1a432863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422744d895) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1be36c678cb)) (.fork (leaf 0x1ea2e45a895) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce33c63847)) (.fork (leaf 0xfa1742a81d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x133836))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xea1cc32863)) (.fork (leaf 0x1da2b45282d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d61b43582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x10ca17) (leaf 0x5602c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19224444809) (leaf 0x125643484))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xbd5732e4)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19a324628c3)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x123896))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e636c69853)) (.fork (leaf 0x1e61d439863) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xee1cc1b833)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12a824))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1be2844f897) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xb4561234)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d6334658c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e638c69873)) (.fork (leaf 0x13e2744d81b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc39857) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2d459833) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21b43284d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12222408809)) (.fork (leaf 0x1c22844e891) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2744688b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc4d82302)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b61742d81b) (leaf 0x122894))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16625449883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e635469893)) (.fork (leaf 0x1021c437869) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722a453889) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1da3346284d)) (.fork (leaf 0xea1b432845) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021f43d85d) (leaf 0x1378be))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ee3cc738e3)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1d234464889)) (.fork (leaf 0xc217c2b84f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722844c889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be35c69857)) (.fork (leaf 0xfa1d439855) (leaf 0x10e615266))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1da3345688d)) (.fork (leaf 0x1622b454831) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f89d) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x2023846e8d9)) (.fork (leaf 0x15623c45883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xc157b2f4)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1742d84d) (leaf 0x124898))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1aa34c62855)) (.fork (leaf 0xf61cc31853) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xbe15c27847)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d21a432849) (leaf 0x12b826))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x17e27c4d88f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x12622c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb8569236)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d633c6588b)) (.fork (leaf 0xd619431823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1b235464859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1a233c48851)) (.fork (leaf 0x10a16d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x107145) (leaf 0xde13c1780f)) (.fork (leaf 0x1662ac51883) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13e2444788b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xc8589310)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023045f8b9)) (.fork (leaf 0x1b61742d853) (leaf 0xce595242))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c54869)) (.fork (leaf 0x16228448889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x10616f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3446684d)) (.fork (leaf 0xca18c22825) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2744d895) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61cc2d83b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3cc6a8d3)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a232462889)) (.fork (leaf 0x10815d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1722644b889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x72064)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x13b846))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xbf57723a)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19a32462845)) (.fork (leaf 0xc21742d81d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x20230440841)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d21c434865) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746689d)) (.fork (leaf 0x2022043c871) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021842e821) (leaf 0x12789e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235c4c859)) (.fork (leaf 0x106a0b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1b43282d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x14e29451883) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc6d8623e)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a631c61883)) (.fork (leaf 0x1b61ec2d853) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1d632c5586b)) (.fork (leaf 0x16a2644a893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1d439833) (leaf 0x131832))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d22a452889) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3344684d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x10613d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021f42e83d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb255d2b8)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b633c668cb)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13e2744d893) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1d432855) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b435865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11620c05803)) (.fork (leaf 0x1822844e899) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d639c718a3)) (.fork (leaf 0x13a2444688b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xc357f23c)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xc21742a81d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3345686d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61cc31833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x10114b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1da2b4558a5) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de3446784f)) (.fork (leaf 0x10a169) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x85)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x18624c41803) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xba56d236)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19a32c4684d)) (.fork (leaf 0xe61ac31823) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17627c4d81b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6989b)) (.fork (leaf 0xfa1ec3583b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x109151) (leaf 0x1de39c678c7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc3584f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e27c4780f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xca58d240)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1b21642b819) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23a473869)) (.fork (leaf 0x12223c46889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1de1bc3582f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2b452825) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a23346288d)) (.fork (leaf 0x10c163) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13683c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1722d452895) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce35c678c7)) (.fork (leaf 0xba1542681d) (leaf 0x12589a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1aa3144a855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xda17426845) (leaf 0xda1ac32863)) (.fork (leaf 0x1da2b45288d) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12c828))) (.fork (.fork (leaf 0x10b13f) (leaf 0x4f01e)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be36c6789f)) (.fork (leaf 0x15224444809) (leaf 0x125643274))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xbcd722e2)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b616c2581b) (leaf 0x123816))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e636c69893)) (.fork (leaf 0xea1cc31833) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d22e454889) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x390360680ca18822024) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x14227c4d897) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x11a804)) (leaf 0x1ee2fc5b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b6334658c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc2b837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c2344678cd)) (.fork (leaf 0xda1ac2682d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x18620c21803)) (.fork (leaf 0x1822844e891) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e639c718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc4581300)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x202304588a1)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x122814))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3ac7186b)) (.fork (leaf 0x340580a012223846010) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c43786d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd214424809) (leaf 0x15a29416825)) (.fork (leaf 0x1622a453889) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1da3346288d)) (.fork (leaf 0xd219422825) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13a2544681d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x104a07) (leaf 0x13783e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1de3ac738e3)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1b234464889)) (.fork (leaf 0xc217c2d81f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1b22644a889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1d439865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4e891) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x2023846f8a1)) (.fork (leaf 0x13623c45883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae324638c3)) (.fork (leaf 0xba16c2a81d) (leaf 0x124818))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16e2644b893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61dc39833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xea1942a845)) (.fork (leaf 0x1d62ec5588b) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d21e434865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x20220430841) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb7d68236)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b633c6588b)) (.fork (leaf 0xd619431843) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17627c4d893) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021e43a869) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1762dc59893) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e234467891)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15629c51883) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2b44680d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc7d8830e)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1101bf)) (.fork (leaf 0x1b617c2e85b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c64869)) (.fork (leaf 0x1a224446889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b6354698c3)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd212423809) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3446688d)) (.fork (leaf 0xea19431825) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2744d895) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61cc3583b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d232463889)) (.fork (leaf 0x10615d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1422644b889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x6a054)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1922a444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x11d88a)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1aa334648c5)) (.fork (leaf 0xc21742d84d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b2354698c5)) (.fork (leaf 0xf61dc39863) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762b45588b) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21a432829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x110a1f)) (.fork (leaf 0x1be2844f88f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043e841) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xb5d64234)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d63346588b)) (.fork (leaf 0x1021842e859) (leaf 0x12781e))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762744d88b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23646b899)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1b43284d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xca15424845) (leaf 0x19222424809)) (.fork (leaf 0x1c22844e821) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d239c718a7)) (.fork (leaf 0x19a2744888d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc658523e)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1c631461883)) (.fork (leaf 0x1b616c2984b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d638c5586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b635c69893)) (.fork (leaf 0xf61dc3a873) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722a452889) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1da3746684d)) (.fork (leaf 0xea19422825) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x10213d) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021f43685d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb1d5c2b6)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19e334658c3)) (.fork (leaf 0xfe17c2d857) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21d432855) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e22c456831) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21b435865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f899) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d639c718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xc21742a84d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe618c29833) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xb215c2a853)) (.fork (leaf 0x15a2ac5288d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de3446788f)) (.fork (leaf 0x107169) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14624c41803) (leaf 0x12363f272))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xb9d6c236)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d636c6584b)) (.fork (leaf 0xe61ac31843) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x107151) (leaf 0x1be35c678c7)) (.fork (leaf 0x1e62dc59833) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc2782f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xae12423843) (leaf 0xbe15c0f817)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc9d8c240)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xc21642a819) (leaf 0x121892))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a224447889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x130830))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1111a5) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da374688cd)) (.fork (leaf 0xd219431825) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1422744d88d) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1ea2d452895) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a232463889)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1de3ac738cf)) (.fork (leaf 0x111197) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10c611266))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xf61cc35863)) (.fork (leaf 0x1da2b44682d) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be33c6388f)) (.fork (leaf 0xde1ac3184b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x5702e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1be36c4f85f)) (.fork (leaf 0x15226444809) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xbdd742e6)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2744c895) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xea1cc29833) (leaf 0x106605262))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762b4558a3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4b81f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021fc3783f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xb4d62234)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d636c668cb)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1762744d893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23646b899)) (.fork (leaf 0xee1cc2b837) (leaf 0x11161b268))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233c66891)) (.fork (leaf 0xe21b43282d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1322240c809)) (.fork (leaf 0x14227448821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11f80e)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x18e31461883)) (.fork (leaf 0xf617c2d84b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a625449883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c437831) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22a453889) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x19a3144684d)) (.fork (leaf 0xea1b432825) (leaf 0x129822))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021f43a85d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb0d5a2b2)) (leaf 0x17e2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1d236464889)) (.fork (leaf 0xc217c2b81f) (leaf 0x12681c))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b22844c889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae34c63857)) (.fork (leaf 0xea1cc32855) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c456831) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844f89d) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19623c45883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x11e80c)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xba16c2681d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea35469855)) (.fork (leaf 0xf61cc31833) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x10f1ab) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1be3446788f)) (.fork (leaf 0x1d21a432829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e27c4d81f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14622c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb8d6a236)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d636c658c3)) (.fork (leaf 0xe619431843) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1a2334648c5)) (.fork (leaf 0x1e62dc598a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21bc3584f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x109145) (leaf 0xba1540e815)) (.fork (leaf 0x1c62ac51883) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2444788b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x120810)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023045f8a1)) (.fork (leaf 0xba16c2581b) (leaf 0xced96242))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1a228448889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b635469893)) (.fork (leaf 0x108a0f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a23344684d)) (.fork (leaf 0xda1a432845) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17a2844e895) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1be36c6b8d3)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1b232462889)) (.fork (leaf 0xc217c2d857) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c6786f)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439865) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9611421803) (leaf 0x79072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13623445883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xbfd782ee)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1aa33462845)) (.fork (leaf 0xba16c2a84d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16a2744a815) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235469855)) (.fork (leaf 0xee1cc31833) (leaf 0x132834))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba15426845)) (.fork (leaf 0x1d62b45588b) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be344678c7)) (.fork (leaf 0xf21a432849) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2844f81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x20220438861) (leaf 0x139842))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb6d66234)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d633c658c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021e43b869) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e62d459893) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a233c64851)) (.fork (leaf 0xda1942682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x13a2340e80d)) (.fork (leaf 0x15629451883) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc758723e)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a632c61883)) (.fork (leaf 0x1b616c2981b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2644a893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1722c454889) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x10813d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb2d5e2ba)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d633c668cb)) (.fork (leaf 0xbe16c2781f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e2744d88b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ea1d432855) (leaf 0x110619268))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x17e2dc4f897)) (.fork (leaf 0x16e2d4598a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xda1ac3284d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844e899) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d639c71863)) (.fork (leaf 0x15a2444688b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc357f2fc)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xc21742681d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61cc29833) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x10614b) (leaf 0xee1cc2b853)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c4784f)) (.fork (leaf 0x10c169) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xbbd702de)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba344668c5)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c6985b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1a233c668cb)) (.fork (leaf 0x1e62ec59893) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e234466891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e23a4738c9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xcad8e240)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(bitC h 51 0 5 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb1c2ba4497958a1f94396849689831514567449b9052228224cc9a30cde1a5a24bcac50bde28d43a54495863e0c6414d447f865211fa249c2b70dfe1ca437c4491850e2c9c140448f87e20fb4152448b83f22b1a243c8d716fa236a242c8e711c20a9a241c58b046206f413e448192c212021d0c39f07420a6a240c963054d11fe191829a88db04f409f82a488d72a0c2a444658ace150222dc90512120a7222ac54108a30e6c1cc829a87232b2c4a3824312950e3e1c8838f0535113e7bd8f8a862b0c546dd4425862a36e220fc3151b6d107618a8db4882f0c546d9412b8256333a207c12b199910360958cca880f04ac66443d58256331a169c2d319810f361698cbe87970b4c65e43bd85a632ea1d4c2d319710b5e16b8ca2874f0b5c65043a585ae327a1cbc2d719390e3616b8c9a8713002c6494385861230f21b8c30918750db61848c3886d30c2461b436385b2306a17bc2f718150d8617b8c0886070c0c5fe430b86062fea16acbed06160b545ef435986162f6a1abcabd0e090d5656085fe82eb2aec0ba40939576024a027cabb009d0d464c48b8513190d3e42189f2868f2b0c057834188c604ba19fc39705350cf615a8625121e186a19dc13315850ce66e688451b9d0c566d780011b610c4e6528703194d0c460fa8ac683072afc387818280532b0c097802902690c3e52389fc860b0e041f682fb07cd0bc66098c1505cf18bc56442d7992e0adc64c42d3996a1c3c65b42d1994a2c4c65342cf99a2334c165c1b7158d04ae66182bf198904966418c81161a315a005c00b18fa31b2005c30f024a0c2461f830718620c1461082f7182204ac16782d105a60b5c165800b1f123e1c5d0400b80162eba165c2cb17790b5e1738bc685a70b5c5ea42d185a62f92167c2cf17e904ae1788c02824b0c2418382d905ee0c0c6298c551882310c61e8c2d185e308c60e8c0b17fa049416a82d117ba2f7c5ec8bcd02562f2a092cbed17ce0494561430f86120c1c16c8c6718d2315c1868c4f187a30bc60d8c1315f23052186cc5718822c14621430b86162f241578bca86170b445e6430998660af461a430785b20c1460f42d9860e0c2416c82d505a22fbc5f88be917ba2f7c5ec8bcd02522f2a184c30317fd0c1e17b8c0c860b0c1418182f118010c1617b8c0e86072fdc0018bf885ef301415a8c0685e30b3c16c8bf2859f0b4c1678be285a70b5c1698bd285af0b9c16b8bc485cf0b9c1788f871f0a2e7a178c00b17590b9e1658bba85b30b3c16a8be0859f0b4c1678bd085a70b5c1698bc285af0b5c16c8f851f062e7216cc00b17550b5e1658bb885ab0b3c1688bce859f0b4c1678bc085a70b4c16a8f831f022e6a16ac00b17510b4e1658bb685a30b3c5df82d105a63dfc7be8b9685a7002c5d242d185962eca167c2cf05a23e047bf8b9885a3002c5d342cf976a0b2e55f8bb080172aec5d1400980122d3c00542c980122d3400542c780122d2c00542c380122d2400542c180122d04005400780122cb40054005800a2bac00342bf800a2ba400342bd800a2b9c0034003800a2b94003400180022b8c00142b780022b8400142b580022b7c00142af80022b7400142a795822af456b42a5957e2aec56a429d957a2b04569429b95762afc5684295956a002a13acab1001509c6552800a84db2a84005426b953a002a131ca550015095e529800a84a32944005424f93a6002a126c855000d092e4298006848b21440034243909e001a11fc84d000d08f642580068477212400342399042000a11bc81f000508d640e8002845f203c005422b8e46001a100c721000d07ce38f800683e31c7400341eb8e36001a0f3c719000d079638b8006839b1c4c00341cb8e22001a0e4c6f70005071e37a800283831bcc00141bb8de2000a0ccc6ef0005065e3768002832b195c00341938caa001a0c8c653000d063e3278006831b1864001417d8c22001a0b9c60f000d059e305800682cb182400341638c0e001a0b0c605000d057e301800682b3176400141578baa000a096c5d3000504ae2e78002825317340014127800e172c0024123800e17240024121800e171c002411f800e170c0024115800e17040024113800616fc0004103800616ec00040ff800616e400040f1800616dc00040ed800616d400040df801216c400540d5801216bc00540cb801216b400540c9801216ac00540c78b4a0022062c5a10011030e2ce80088183166c00440bf8b2e002205ec595001102ee2b780088173145400440b78a26002205ac46d001102ce18a8004815b0c3c00240a3861a001204fc30b00090276184800481230c1c002408b85ae0002042c2d30001020e164800881030664002407f832e001203dc195000901e60c9800480ef06440024075831e0012039c18d000901c60b2800080df057c00040638192001202fc0c70009014e061800480a30304002404d817e0012022c0bd000900ee05d8004807302e40024037810a000201ac081000100c603f8000805f01e4002402d80ea0012015c073000900a60388004804f01bc002402580560002011c029000100860028027000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2b0a22acacf0ace11522e9ce6f1ce2165c2e945a39072168a30fc00110da20fc411461b856a187c30d464d8f361e5c4f945b1946a13422a5c0010b6114de56785570a6d146656783830aae1464593854a861f1464567430186020c3a325c2b910110e76567839d08c919263408769067919161f48afb07c5190e564879316ba1e422a2cacf0a962c9c2a244eb89d62b322a4c549159d15062a08ace8c83152c567463d8f1e2b2231dc78d159118de3c98ac8875f0ebc56546358002208a161c2c314ad18c600288588b3f0b242cf462f857a196a314c94d159518664a48aca85b7000416d461781622b04322461592962b2a309c0030c250b0616089d6893f127c5664169856e05a21d6c3ad15950ec61d88aca87670ecc56543b7876e2b2a237c2c108dd021e15a80868c230abc01941fb83f62b1a18bc005062d129e2538acc893b127456644a389462b32250c4a1159912962528acc83ef07dc56341e383c62b120eec1dd158901f6001807c83b3076456241df83be2b120f0c1e115890b3615b86f8800f001c166460f8e962b122f9c2c9155d00260048ab68b531e2c564413182622b0a097c12f1585150e2a18ace874b0ad430d436d801216a2025c04b0be62b12181c3a506da322c0928c8d158631b46388c5b060631040758c4286db0db463641db83b62b12199c99d0cde0d42196c32d06660a6a306c0e701c60a6a305c7e10c5a1a6a0bfcac702fe080c0ff460995860aec032812e88eb11d414d4135826a2b0a303ca271706287a2e6c5cd17d50db61b68c748ab315647a746058ab23d32178c2f1182d16fe2df8c268c072b243dc878e8bff3ca45248f2a86d7387c1b58e208bfb0af431589790cb517ee6ac87bd1ab517e656487b70e021e4a2face6f12ca39c22f0c2b908ce04c22edc029054917666ca82b91b25175e6b38d591652356a2eace1f11d238822e9c97115b501b60368ac28ba32b2c1bf842f076d16be24285af054d173e074858d051107f60fe8ac687132b341768557093d0dce28081a109b10dc62f388a086c71ca4397829c85730ae4561430d846608c414d43098e621ccc14e4307959a11c426f849e85b30abc2ed42d78e161edc3d542d3921e242c14e413995860cec57d813885a30fbc1f58ad88257387c1b98e20823b262c5c5898680170b442e7812b05a60bdc65982d706e20d8c00582d9060e0c246498c95061a04746218c830d0a305208ecc1b185e0e246208c81184604745614389987a30ac61d8c5118c631b463c436386c6312c1c4812518bd0dc61c4812506e2318c63d800b1929173e1678cdc85a333c467785cf19be0b4467045cf85ee32bc1e6840f074f0b3c66d42f7874e173c1b68c7b05ee0dc463245cf99220db463a8c6c86db0bdc6308c5f061a0c0e16a8c4685ef0b541b18c4c85ab0db42e785d105ee0c0c2e682d48ba30bc460c45cf8b7e30a22e6cac317ce01b45f445cb9b42001c6d145c99bb600146ee45c79bd221ec6f545c595863aac2338ea88b873c7c51b8f208ab32b3c7a585591e9117067b582c91ed90e167b980091ee90dc61b18c51070a16fc1838c2c86c70dc42e082f106c5170661585bf984602c461245bd9902320c37385bb8dc20a9a2dcce191c5a38bc70f8e211c262ce470541f98bc61a5a0facac703ea01d40fc45b78bde268c16345b5854e16ce15e82a48b630bfc19682da8b5f20ac45445ad8ab2152a2d5c7b90f6e12122d3c00106420b8c16d45a58f222b222d1ca0b13f9168677e84ad1dfd16764a28aca8b371e24564459986ee0dd415240a7814e0a922cbce6f1ce20fcc4bb8aca867f0e4c19f45598ab22b322a3c547159d02761ef809d07c9165656281ab09c607722c8c74d1589161e4378875053901b60368ac688fb035c06c829a88f711f423d829a8b0b23ec48082a68b07251c565454d8aae11c42a6457f92ea25e4153457d93be287a2bac2b1033a124228cc3830a3115ce4d989c115b515c637486eb15b515be431829c8ad712141538825114d15a658a81fa8a2f27fc5028ada848727744ed829c826f34346914025826e2b0a011c0250a2e00b401182428a7f253c56542438a7e2b1a0c8c19104861a522b1c4b315b1156e4fb8b7d13f507ce0f98ac48a7f2b0c15881388a7b2b140e581f30f5d14ee79982c31e6914e6591827e8a6f11c42a5453590ba263a1f9ce6f07e639c2299cefd1dfe282c50682a68a630e0c2a340b181622b0a296ce431cad14a675b82c11d71148e7aa85228a2f145c0168023004a2b1c099cac3056204ca292c4710a85080610081cb13f107360e68f5e8a4707347ae43b5876a2b2a290c5570a9506ee11c81ba89d32b143f284e885df0bbc566451f8f6e1ec2274c72d03cf2b143a681e70e9508061008ac48323064427441f383e607ac3a444e989d20a9a0e5c1cb158914662ab8544840308040f887488a2f2bec56144e989d2092c44f41898a1e06221dac3b316660ed2274c19109d11456153848510b620944524513958e140424542c791422dfc44f41cd9eb20b1c7ad41cb839607343a445118cd21a5a284c22904f907fe0ff8ac68a0f064c0f582a68a07238c4728ada89fb065415341bb83760a72121c195090a0a9c121889e89d7128c59984a489d3090c15344d791aa2dfc46944d58fca1262268c85f1445131e4338a22898b) (ReplayFast.packedGroup 6 0xbce565882f15760bca3c7c3a7081d1e366988d388f17239c38f47899ab21f246ad457f9cde15fc7384787905218d2113c33106560a6a112c225044e0a6a3c0c2a305011dfe46b8b7b11b11df62f68a3d0e391dee37f829c8ef30a3c0ce82808eef36f41778dbe8eeb36f44178dbe851b0a4c1468ad88e971aac35e86ad1d221abc20f874a8eb71ed43ad476f96aa229a37ac7b70de91db60f885a48ec71d8c561476b854e120441b895e8ec70ac4097475b8f762b6a3abce671cf9022604480868ea70ac40da827c8ea301a406d474f855a14223a6ca2f14662b6a3a5c6b31da21d043a4cee10e8f3bd478447459086291c46e47418cc217140e68605074e148c207473f851e15d2394c7b9054d1c9e3dc862e8e4b0acc56c472386620cac18647219a72353238fc5ed146a1c764518b7911491c6e31283a48e331ee431c87ac8df317ac45186f902e62d6434e47178c420e92141c27d16320a0a2c8c5ed114605f60be85908e2b22840b388a88e2713841b944f789ee1362388c9ab0bde1c1e31687ed0d2d1c1614682a109211bee56180e9056204d22afca830abe2b2a37cc17302ce1a62371c7df0dc61f6a37bca4f0a02234a37ac70b0f5d1bce5168a2884d709ac56d41e3958a077458881e28de32b2c17583ed076d1bbe2f282d8834f069c14d46ed88ba034c21346e38e561c9c14e46df8bce0b6236eca4f0a021b6a28fc70b0a3d1b6e15384851072237236cc7df0e5a1f6a36bc7b116d61eb2109c8290c3d08361068213091d15a65638569091511d623984748dab2b2c36586c7011e0ed2369c2e105b5036e01e80db033e1842368cac50d96123c367c16f03c11b3617282da8d97080c103848e8d9306040b441d983b22c5c0ed46c78406081c15246c581d21174213455f8abe2b32361cac5008e081c0ef46c1807e06e430846bf866a0cdc14d46bd9cfa39fc1f98e631c8a393a35dced91dd910767658e9f083919ce73a8e888cbf392c732465d9c96397a32dce251c75196619c8e0e8caf37ec70745cb9bf638522e3c5cb0b8d19566af8d728ca7357c6bc465187aa3522327cd351a91191e69a8d4e871b0e3469142cf859e33fa2eccce519fd17361678cf88b93339467c45c38b82197c73b45c1882e19747304417882e196c7264417877a196471e43bd86c21764713436186721724708433986720d841de84171b890ce619c8dfc86c316d41b086571b1516d62da86551ae916d62c986531ac1164e1ea86511a950f561ea864f1a6d0f561c685cd1a490ea6000883f11ba2204411438d86ee0f546874377859e0ea467d42cf871a0b3c6734033801e00341578067092a00ca1bac37711de23d41ba85b48adb1fbc16489a914762a045574559953624a2287ca9b0e0d11a654d8646858b2aac4054179858a05e21bec46906f9026e234809a80b311a402c44bb8a1e12ea1bdc50f06f50bd628782f480af143c02b41878ada061a04bc56d012d06162c9818482bb164c0ae42d585aa19ca185c2d518e20c2c2e18c88871b0b541c685c118e514ee29d85588cc714ec33146618cc2198a35ccefb1e1d1ade77c8f0e8d6b3bec78646b39df23c32358ced31dcd1abe7698ee48d5b3a5421246ab9cda3a0a354ce6b1d051a9e7368e808d4b39ac74046a39c863962349ce1b1c611a4670e8e308d1f386c719468d9c3a38ca345c40d1c0d0c566bf83148d0b360418a467f9aae35aa33ecd551ad519ee6ab8d6c8cf334ac6a046779a5a350a005c00b1a3519d60058d188ce731c41c642d58ce60b546244673988a31721c2cf630709103e7b08384879b3d8c7b343a79ec23d9a17bc2f71a050d6617b8d0080170bdc0058d0486070d6467442f78ce60e9c20783cd06060bdc658467386b233b2332c35919d50e167b28384839b3d5c0e645599e8e1562331cf450ab118167a086048a773c7429d46619e3614ea2dfcf190b7d171678b85be884b3a9c212441f9d4a107a294cea30a52171475845298a523afa32fce5d0cbb392432dce390cb3388c2ecce0d0b930ce46fc440d9b961032203cdc9080d0f2e6e383ca8b8f370c1de4339882e171c2e48dc1067237422e4c5c91bbd171e2e38dec862b364418a43979b1e0e5a1b4cd8d06d1172e6c48360882f195c20b85cb1b0e17646cb45cb8b96369232bcd710cab3574329cd470ca334cc327cd210b9b342c1eaccf707530b3c671438d990e0c2a167c5c3059e0f541d48ca9190a0e32167c2cf19a9170e63785c1988a3162178cbd905e1113e5eb82f0870b113c1c285c11ee10e161c28f78889f113c2e185c11edd170e1c28f768a7714ec79885c31e4d14ee29d8f3a8b7f16fc79785c31e4916fe29d8f38884b10942e28eb4884b14a4761441f883e1714759441f8a523b0220ec41d0b8a3aba20ec5291d791036206841d0672376220ec5c91bcd10362e38df4880f101c20683391bad10362e48de4880f171c6f943cb8796101c19c8dd4880f17246f143cb8b8e37c21dec3bd07960ce46e943cb8b9237821dec5c71bdd0c5618a83bd0bb2367a1dec5cb1b590e5e21283970bb236721cbc5cb1b550da620f83690bb2366a1b4c5cb1b510d8620e83610bb236621b0c5cb1b4d0d661ac840d060632b41e54359859e3362185c30b080e0ef41cb8caa86170b3c66b42f186d216fc178836106160d642e6446788ce))) (q (ReplayFast.packedGroup 6 0xb9c04945d98cca17624dcc87910ee0a724dbcac3004a2c1c098492195860ac449049b5946a1fd24d8cacf0b16150a4d6c5eb114d26a623d82da934f3a4420f49a193be150a4cbc1b3132b01a4308498782be1a724bdca350bde22824bbc7f5054d25ce567858d0a8d17ce54085f292db1bf43db863692d7259414e496988ee11e414d459b9592166c2d445dd8bba0b624b3c45f084d259608180f10ebe124a4b0c0e101ca0a6a4aacac3026a2bcc01246ad8d5a1aba4a8c43b15b12016067819f1009253e73c894d908e3a34294421b9a0e086c684494b82962b0a4a4cac300d604ca4a3c69b16a21a724a2c46702691dc63b98771053924fe6418c8102962b0a497c87111fd24ae70f88e91c4124a670f8b391c4119ce339841c924b24441c18aca92472b6427d8209091515be434856e924301ac0984549959e150c59f8548923f1a0c3408242923b1cc44ee8a1e9233217c51b8a288abf157c56447178ec218fc38b46718ce2310c0928c6c922b2b0c1568134869f291c1a748f98cd218843b088f8922706940d4829a8b372dbc2cd490d87062b2c4888332920f35142fd8d4d1ac5183e56285ef0c1d1d262e288370e91240678485c490c719c443148ff93222d8c4c343ff87fe2b2a47ecac90fda17e247dc91712360a7247cc91b0c7e0e923f1c4dd0fc5175e6b485d71a8a3532479c3830ace1532478c285160609f2475c2ff07021b32472c0e50c2111f614d847d0c211f0e23380288f131f0c3c482a691c726744c4470381c2238a2b1cefd1dfe16842b14223958a0a3c0ee42218442088c56c417182e21c0c56248e38156021a066c0cd019e0a6a43fc4b5054a282c43f48df9cfa236e7848e911dea107c465c8371dc123164d2869691872cbc1d948c18d061a0414e48bf95960bac45848bd825e2c0409848bb81620e9245ac8450c8922ce1f28b3507c522c656583b715ee0ec244cc2eb0549224605783e491131c0415348858fc218b434b488380060ff4152487f80060a9a43ac8410c6921be337886393462622430ca351455009e013813890b326944cc83ae90af218c31a47af85721eba26ac5ef09a92156562817103bd214e19d803b025d05c60b88acc90a3212c014809d0549213e2ea8e28909b22a438a824b054d212e561813d014a04d227bc4db09ed1196567822908c901ee0ed807b03b9206642e87d59346262a3a5c14102862b62393c0b30549149656785570a490eb656583ad16760eba344c2bf054d1a1e2f586890d0e1c9c15345ff8bfe1f52227c5ff1032113c7178e411c521d2a181c31319ea2b1c5628ce10f5a0c0c67e8d108e8317fc3a046ad90321ab220ec44f10321072294c8190a51199618986648b8f1dd42e3433986261dd417883391c290f2e3ba83ca880f1dd4203468b8eea1a2a1acc31306b121261898302859f0bc418982ce85ef0c4c17b441785e21dd418984171cbd0d86189877505e20d8232cc2f106261dd432c465186260bc4328459386260bc42c945c185e21dd418985c0877b0bc41898775077a38ea2e6c2f1062617322dac31305e216d21c6c31305e20e321bbc31305e20dda092c31305e204921eac31305e20f546a74679801619e233bc00b0ced19862ff86608a7717fc29d46638bfe198a2dfc5ff0b7d17162ff85c48d63113c35846af889e1aba20fc819083d109640c8e970849211e2278ece906f113c768482f8cce19ac14e42ef905e0bbc56541bf835e06cc14d41bd837a06fc14d4787907e1e1a30cc61916f21852419cac301a604d2418c1f7163a07fa3ffcacb06fe123c1da43759c3e0dd471043ff933a1ffa1fbc3f707fe2b62416c321064e0a6a413cacb08660ed23e0cacb1c8e0fcc3e04825958a178c307c7ed0c1d208e178831319ea0e32410c99d0cda262240fc9bb132520762ff8ef70f921ae433185c5102f07343028523102d206e3d48b6f0f4d1d963b288158612287a3b2c85b10c20a72131c76515910946128826313f519d642f8a2480170c4c33a881b19e61ddc40a800a90370d6400547778f5a337a227cec513be3b1a189cacd194a329c22783131591113e0b88ac485e30bc42f8844e8eeb1dd43bb8aca90333a6c4d78e98902f3da41c2481586060bda409c0d105621de2408c1a91009203e21e844515b11b3e10186ce8e7f034439f480d8f621bc4152480b904a20d431a423d847a27ea404c0651585124e14e82430e1a124a403c10d02020eba402c03d0c21200e5ac86988fff18b42c147fd85ce18b41da405d8046017430847fb914e22a42f88a3703b5140e3f487f10a051fde56285ef146a0d8c0f347f5914608fc45047eb8be217bc30881a9158907ae3f987ed0502067456241738b5207ac31e416780821842050c17302ce1a52044c0a1011108f611e89f28fcf0ac4561474b9c7e3954733874a8edf1dbc454477d91ce1df21b7c36f05491f8e26d8ad88fab3bdc35c87410f933c2c7748ef08f8f209c31a47c59de23c1210ccd07043234223e1cd590f8a356a16acac90f7218ac16a455d8aba167a3e0ce4f0617398c73c42d5959218ec5b4863c824b0b54092830a8f7f37fc70947559a0e1d5468447b3958a067402147b19596023c1f883b48f5b341c1058d088e3f39bc2018e7080872b1415286c70086078a0bec5ed02fa1c7a3c9cedd1de11e4656180af025d) (q (ReplayFast.packedGroup 6 0x148e33b85229583279471f4abf953e34a255eca9f1a4d2aa64f28e4084a32aa41284aaf935617c434b4aa989f22b1a537c8711551094633784c309922b243168acf04a21d743f08a05155e1ee43db89110992132c3ae862d0fc213342678a47133a243c485887106120ef415c879b0f2e2b0c56385ab15761a5c3508805051e03440a2828902720c340368a6f05b52abe26184c9099613341b98ac694db05842f586a08c27090c38689f284a313242618aaf15921f84316875d140a19bc26584c9159e0ccc1ca8ab906662b0c22e885f0f7a1ee43db875d0c5a1f8426684cb148e29b44d5885f13262b0c2d587bb0f6a1ee43db875d0fc20ccc5238a1b142a0c242f98ac713a615cc058879d0f3e0944074823d13e6255415388c70c2529b63ed82b90f321e6c3cb8a6d0d8a2b1c38d84ff157612644eb828f022208140034abb8bd6179415382430479184e37385eb0c252ae6567854f0ac2190255bc0a109020a9c11f862880b7016c3084ab5959e1904592854294af295c46c4ab387222a82283c3910a0d2ac637386948e531edc3944041933a19bc4c44033808200ca0b4c16d02d12abe4ed8786940b18f4321855f14092ab60208a50955705c42d44aa9933a19bc40f43bd8cde1f6a05dcacd159e153c32080bb094d0d8654f89e501d60d8432d876d0779205e33b8663102d2a9e438898a954b193c329c65306d12966562804912532b140b684ef03b51e0e3ae86d888c311fc52c436d88c20db23b6c9291c1519de7a88a991ea5175e54f8d290ced083e6a985d6841b083410782d08d3f1a6c5a9869e845708ac3b645078f06182c34b81650a0d2a8e0d18ac68ef7178c3bd4aa18b52141c31e46c982da1b222cecacb1056167254fcd1d04c6347a54ecacf0aae0e2c2a14a9b959e0e542b38a7095272b3c2c4838b0a4929c65678a710a812a460a88130805f00bc1524a699cf229a2439c8cb1de921b64368873053929f65058acd09be29f2187cacf0ace0c3a183cacd05da0c1a0d3c1ad034d2a3e32a85c695172b341768a8a951b0ab44b082829517155c25348698cda268c434898a950f19743394a8590722362541c3e715fe0fa253ec55705da11c425343b9891e0e0c1dc4a7b855a03a41414a798d8e29de0b781de8c6b0a7447d863492eb25d4075cc41188603ac5614a179a76353450b45318ace14c253ac8471c2d167656589ab0c5a167242bc91710ad29ce432886b053929c65a285468ed31d9c3b4829c92eb0494636453f9596266429f47cd959e162c13189250a4a2b2c564875f05a510d63f987cd04fd0b3639882cc885710ac21a468987fa25d43444a6f908a2362536c86301d22b0a535c3691ac635da2ccce1f0b323882015cac5008e0774017802b0261096e562825b0af6160411081dc94d3253476e4a6787be2cec1f04a658f822532358c6030d61298e0b6849e80cf01b403388d880a70ebc02983b686d3279c1b445c793ce171a1cbc9e7072d1a164f38684862b279c18a436193ce0d8232cc9e70cb10ef64f383bc94c301b446c46898d120a9252fc38114bb0bec16d4a5b948e28a252cc47509be136252bc63d0b521a540b0850694ab0f941f18467108a23722ffc5290bfe3b5476e4a53855609f2528c0e7149f019430845558aaa167a526cac3015e2452525c3e9008a0f7a524c42f06fe109a51ec5ef158928e64d585ef0d2d2896561806b0ec528762fa8e5a8f1b359c2eb85fb0f191ebe561806b027114e614085390f5d17b624285af0bda1c7250cca3713be127a3accd070eb2342247ace1f11ea388250bcd651a5e193a507c99910ba26424f1cf071daa1aea1b7cefd1dfe28344f1412b9c3e3884095836e940b127c0b8c171159114d64cc853494032b3418384df00ff01fc2534535937614d24f7cedd0f89161670f85851c411a06340830893db02bc22e83de93d72b3c2a48ac90abe155c1ff46e58dca17ac34a49e79b0a1fcc6c142f785ee33d467e49e59c6e38d41c389111595278e77e887f1dfd278633586ee93b319a419e418d831a071c14e49d7884e10e42168ad893ab08241028ad893a7188c1d249d195b61eec53f863c939f28a45b68a1e939b163c0da828893972b0c22e802893930c344b48168938f394c7848e671dea39f44d388ca938b33842ec8ac51a22344c3d68cf30b9114e629c828091c70b4c4714977870624944718aca906f2a5400446b182e60a9a357ca9913e519fe73c8e7b0bea396c32e4435886a2b6233dc18f12ed085e78285be841f083c10b848e84ff09fc58382848bb719fc33d8d591ab635445948d4484eb25a42ab8544831f1a640c7869684d709d4135433f95860cfc22e809d0bb5109621286b087971094357436986d20f2a1acc3591a290bde17b8d168d6320dc3584529906e3b8a206c5291cea3a3a203c4070eea103470449c3880e3812423c4071c0514a62948846883f3a4c20f49bf81d62b0a4dec0eb15851fce3f98ac892db03ac56148eb865a0a6c23a88ea921b25b4564485b872a2432367c6cf15891e1e42d878683d71f840f542139216084a360c3290d81148656789df0a422b324b2c11312c9201603288048b3323bc2cc88f50d1121fe25b887e8a9711cc1c082e50a95186630c8aca906320c4563481181b2204230ec7610c3a18cc1d247d784c60b2c3eb827c8127) (ReplayFast.packedGroup 6 0x255238dc2b102711b6612180b10e35133e0158ac5099e1fb456444cf958e2b2431684cf133a2b3c0158ac50992132c2a4855f0b361c0456685570db21e64487890b0ef61c1c56180d10ea51e6631683910c2a065456182a70ea617a406887068db317bc35044cf899e2b1a283c39512ed133e0158ac510e21cb44ce8acf0992130c26684cf099613e427f8acd0a92216c2a7855f0aae154c564862d0eba1b644b28a050b362b0c15c87990c92141c48582d30ef60b64383806d01a2220a283c62d0082141c2e7811b0d89220e3a58138805700ac56647e98d4a1ab23e6c66f0e9e2b0a3c7c1650d351e064ce86968e3b18fc4e942178d66232c10b46dd8e3e0a9473783fd1ce119c64818a6e8bff15cc4c942179dea3b747848ef1042e205a2eece6f1ce21c7c441857e8a4f062404c45238e1e20c2281c3090bba0a7221aca97069d098638e85eb0b5d095e15e82a684a31fc43f48ada80b7251c34e85f103b5008e011805a8057094426484c3159e00ac13082310a4e114424f84350462095a21ac4cd099e2b0c56385751012073c30843d38cb2196a130c251099609843c78ac684c32b3c01589111356094426484cf09962b24316854907320e0c4f5855f072220a413087f304fe2b0a130cac9137e2b0c068896115021a5c15b85eb053a1d84358425787322584561402b80562b1a105ce6f07f239c2015c4cb09922ae40158acf04a210d4564862d04c6219c4d584c3099e291c27c84ff0a020a0456182b10aea1cfc0f582911502281456c87b90f6e16ac22b820b0cd2090c109826112fa1b7412b848684c3132426684cb159e2b2456182b103d62a0452388670a02115c1058669053a1c3412185ab0f6e1ee41318261159e2a5c54c85ad0a6e0e4430c86b107f217ac45a8a5684c30b0c11e8abb108a1ca434a82db0dce0c34404813284af17ac12ac1610d29082e2d58ac30d2e1a7c2f581550e5204cc41c8a6080572b1c5678251086a2b243c08987137e09544f38ac301a208c43e684cd12c2130c38884cf0d9e1eb47058d6f1a5e19e46a285fb0cfa0c54338866505ee2afc69e8d511ace35ec1cb84070baa1a4c4e28abd1a72241c6bb83691386385c7168aa90d463ba426482db19c20bec62b8e5b04c2219c7428f3f099633d42e481370c9e19542e38e011c2638a45608e551cce1aac35e89a7084a082c2af86411daa0f641e083d3119639bc77a86b904ae338463686570cb237dc49f802b0549095e32d8e511cc639e44a685230ce61974722893710c5082e3c0886710c6082c26684c9159e10d4118878113ce2b0c4b082db108a0bec0008ac9137e034438884cb1572095431689ab0986133c523890f0586179434e825702e207842ff855309fe081456184f915b2115c0aa81ef13c626da12bc5e5099a132416d8845159218b413188671356291c31d82570b56284c46c88ab0bee140a309ca0314122b6a281c82b0e510b0e309829c84171e045678435046213344f38ac312c2132416d8845159226fc068871104aa18b413188671356130c26784cb148e2a6454485ad06261fc43f4850311b223742b98a2d153e2b442f285f702ae22ac515882b13d21ca4161863b04162b4e0b881e095a3243c0008263148e0a741218a2b0332095a54fc86710c50c4e564862d0b3605c418949e78992130c26684cb06e62b1a3e6c9bf10ce26ac33b443584a2132c54f84c90996150c564862d0abe150429282511356130c2678a47137e2a644f389bf0c5a26ac26484cf09961d7c3b087cd0bca10d24f3cac304fe03443f986030d2e28140b985eb0bca1ca41c8890f13ce0b4a54fc78f158d2a0633685e50d2d279e3868aba93c7029436344359586034421a86968f9b1f3414e882913d5261e26484cb08c91e065678395158e132c26484cf099a130c128898704c62b3c4f189e71572217c564862d148e13e427f828115861b1422e82b10aea07ac1488a0515b216ac05a813300da019446c87810619279e26484c3099a132c1b98ac693cb19a438b49e381d22b0a281ca951512140a4c3c4cb04a2261c0748ac2930f2b1c3c7c75315850a1614582a105091e0642282da8eeb23bc153428185160a841404677920626ec4c7463185161e02302c67301d60c061f98e4484af133426482db108a21c44ce8ac90c5a130c2658a470cee27044d986310fe21fa4302875b0f721edc180851704ae0a9c46c8161130d19de438899d13150c0642289f916d60c02318cac9140a16a434b869b0f6a1ee43db8a81126224b40b282a70cee145c31846778f721edc3ad88ed054d1816564862d0c8618ec3f4855f14fe19042b984a71532280c4fe45239dbe170c3e485bf0cc618140e685230f1d17fe26484c3093d170e7748ef113c510763028522862718b43888aaf03b50bc633b85fe81d727940758a9f13ce10743ba82f10626170c744481d8cee2072227c9e50cee113a411ca9f01d6208a3a0c6770e81196e4f2865a86732a7c07589e706711a8e4f286a28a5b279429642cf81d60b3a20bc9e501d62a7c4f384168cb303ac54f86588ca303ac54f86508b2703ac54f85928b83279454f80eb13ce17022e6c0eb0b9916d60758a9f0b690e360758a9f07190dde0758376824b03ac0924137953e04da1eaca9f01d60f5233cca9f0cf1002e54f800b1a56350a0e6c6770399)))) (q (q (ReplayFast.packedGroup 6 0xe941ca858d01620d5c137826504b209cc0f18ac308ba04bc0f78ac681cf2b240ac87e10c5a26ac34b8a47031a219c514889d1116224c5168a31146e182c2f5875d01ce09bc12c87fb062605c453f86430f6a17fa073cac90eba291c567858d072a2b343f0862d13560d5c5678ac308ba2b343038ac705621e1c23c84770612039c15a880912d10da6121860686af150c54e855f15650b1651681c885832b2431686e90dd607264e88ac882b32b1c433818d158a291c1ab8ac7031a3ba46978ac9058207240ac8b068393338442482f7157e34f462b8975138a2af469c820f1ade35ec1cb89df159e16341ca8465120e35dc1b489c30bf6351479f81c9148e219c76a8ac5033a1eb42eb85db0d0a101c31689ab1cb63c443a68467158631b407482b103d61f5c540869f0d2e090c2f583670c3a02c429986fb144a1d8c3748e0b00da17544e08e1719ea2b9439a86911c5a193c39b8aa90caa0b1435185c70c9638047098e291582395473386ab0d7a0f2c35987411e123bd4465841f0602196c32b86591bee285444788d88583291c4338acd158a2b1c564862d135606345148a37146228b439c89bd130205643348ac308ba0ac4546828303d61f5c56782290466143c099800915122a542b8869511160ea43ad82c10dc90ea6564862d140a190c4b481990fd60a7419883a88e73219c5238a29145a28c451b8acd158a2b1c564862d031a1d342338ac301d20ac4546828303d61f5c567869f0466093c4e08ac90c5a1d6c31e8a0514fe25a42b8880902650d5e50f857d144628dc5188a2d161a2b3c2c68867159218b44d58ac301d20ac414181eb04c628143da87bb0bfd00263b180b102662b2431689ab0e72002416b83570f721e5c11e8abb15621ca239ccac90c5a26ac099876301620b5c1ab87bb0eb61b942b888f70581143e5668ac900da2bd403288d712d216ac50242c192de0b021abcac5033a190c0b8819906ae1cd42878738951b1634567499194fe17fa095c2bf02551b9639486e50eb506365238867031a247457988c1123e1e1a1a3c347158506061148a8d030226422d9cefd1dfe14cc25b84b50b652c261ad8770942b211441c83df0b7a2a6437a499181c203944b0816d139122f62ba827f046225820c6cac9159e2664433899115e62b145238669161220841218a29146228b437e89c11366063414e875b158e066450a87f30c851dee45e8ac2845b1dec561419b833608b258aca1f154608b45634b13959e08a42c68a70917b02bc15d88bc8ef312d42534355903a3b5476e41ed80da0d5206ec0dd00921de40f68222961f25a454e4b0d8cd219b41214aff846608c4186896915fd2c2e3f9859a9613267450f898910422c1e334824295c70674024828f15c623c2582c4a3168a1272581cf090e812c0677e8eff141a12dc1ba45a792d2169a3bace1f1c4223d43ba4aff88a21dc257ecef5083e232a3c7c78f0d2d299e4228a6695f7283443f4ae599c22b145638cf50f5a2b92427c84f15812be67098aea9107220c5614af78d8e078a579c99910ce26221fcce6f1ce20fe42008ad8889f382c2ea844e95e30dfc16883e885470afc152428785460a1a344cd7b072d100e201868895df344455e4adf87362b7a575ce2915810d1e15d83468c3718cc30d4ae99586010c23686c095cf2664460835095cb172409b4ae383da0772570c66911c50d9e3b0833c844339bc73886dd08020fe4110431786ce0c5a56fc0ab07bd2b760a6813084c326ac1304ad78cfe3bfa56ac1371a752b4e36381fe943328645114ad1884a25341784aab826e193a54fce6f1ce21c7c3444a6f8e1628342ad4a619c02384a344c9790d11295e3278a8e949738a45608e4e942b262456189bf0ae9113e709844e941300142de498791963cfc4c349eb9cc6253a053c3e907ca0bf405349e99aee0da24f3c1371a763532393c3e914961c9a4f1ce670d561af435689a70d66232c4c3cef51e12171440b497782aa2b62430c0af0c111dc617f82da81cf1ccc3b88309056a274c14d80b11586039c0974835946e28a22dac5b50b8d038e07180ab025d20a635988cb0e8f1d1c3a0467f896a12dc1524261890a0982180ce511cc619fc1808e788e132b0c05782bb0ace2554428810d021201ea360c0a512a9033e03280cf0d811bf64ed87868c7718f431d87f315a5133e39684ce8d930aa419d42cd8dfa1c24166422d845a1b223e3c70b141a27d23ccc7010c851dee05788bc8ee701b409c474d9332219c4c9471d8cb20d8432d836b1bed1c6e32b865a8beb20a443a4437872a10dc36245c18ebe1d8414e442b917a2b0a015cac9085600ac56289650cd219b414e8243042503ae07585c11cb617d433946d9906a1f1a2fcc395086e1bb2267c85f10c1079e56285ef146a079a264c4a70946157c55544c381d21d4a249c7730e3910ae0158ac508561fb4564442b899e098c0158ac5159210ac487890b158e0d8c316899d092621c42f182d90e0e1a840368ac3028a034438d442b958e00ac56784cf158a098c564862d0bf2130c2648a050f761ee43da84cd0996291c27c84ff085621c426684cb00561ee44ce8ac5142a26242f6839515861b1421b8710885721c4316899d159e26244c9839508ce26cc4e08ac301761d3436280e9145617b421b842b0e0e1a7c0a985e30db2) (q (ReplayFast.packedGroup 6 0x1ae40d487410cb62c0478443859a8a227a0e6c1cd070929564338a22942b1f841de4025814a009245ecac5002e05b41188169117a07a43f98aaf03bd1bde03686f6939b0c341444335866a108c18689cc89472b34562816f094602040ef49d193a22b22459c3cb1cc61acc4594a038c5a1f8450243a98752320a4f6c5fb0ca5279673c841e8513034414449e38352107a1bbc5bd06ed16164e18e16825704ac2c249d18c5a1f840b949c98cba1032357ca990d5e21143d380b107cd22462b38890938f00ac00449c58eba1ca432149918c5a1f842cd440f8c8e0ff21d3c3a7081d25de42a85a892df241c4f4496793561794442492f8636259a144c28f033a0a2247bc1250b91238670b80a99c5a1d3a043c0a9010d22ee18685ce91671d0473c8afd1e11227e5648d2f0bf6295a449c4cb001121fe6fb866690a31fc473348338b663c2240fc7f113c51a167348e7c8ccf172c2ea8aea8927199c2494013802e004c4e440e781da039a166c9dd0ece0b32203c685080d0c5618a84068d171a1434543cd862a1a2a0e6c1cd07990e9e0e683a68d472aa435147f1955239523a7caa91ca50d661ac8abe85ef0bdc55f43979afa0e5a13bcd13157906060c0874e84b709dc12d47eb956e2b2a3e6cb0f159d10de2c684368af322cc52a427584ea2b3a071c0e3158514c64de87cc860314c456742998fe60a620cdc47903350a5e2bc829685bb0b7452f417582e205d20d4c3010f8100c601c8031012500ce0d480328dd3090c37447dd960a2b323ebc999103d1b26561874b0d922b623e7cac30e9620ca309c6131dfd0be617c82da8f7711b419d4503905e05842814009801219c4025419f864e067a258c70d0869067e0cf8aac895f12c425782a48f3f2b5c77e479d94063bfa3c3c871143d175e6b1865289031acc71687411552271a004cacf158a0024563873f158500265678ac700120aac562819d009608a424089bf04fa163439b4481958a0024561861915e50026567804b13562b1c2eb858d00122b243168ac3056203a40f584808e2f229c5c1889e8903279454082428013175c563804b1586291c0748ac5033a1634158827d159207ac1318717130218b454b89ab10ce2794540848115ea117c3038a290cd628b40044717959218b44d587170d2e1794374870d08691d7e386875f0f551da64b485428baf012c4d5876913ba276c56489e51376175a3b4c04b10ce291c564853511fe219c2fa8a9713ca19b44ae82c28e8b26ec3a247658cd219b414e474782ae0a72240c99d152e210c1a789bb13fa23740f280a1049a1204153863912bd1ce62ab85488e6f26ec4974735959a155c1c789a08e131acc3a346e994e617d414e466b935628c43354137826e191a372c2ad04520a0a335c7f10be518662c686188c97051409c463b934e2b4230cc22914f5175e4dc829d0cda263a185c30b083d171e0f08aed03bd0c0e1818abc8a7f271455e451d9c562b02253cac5051e069452c43fd8bf6358a1d2cac719ea1eb41b0435d99060544640418d88c62b7a042c0851599039e0818ae0816f077442a8b0a810b129c58884a080670394019404b959e06341ca804b0ace2b0c07380d308ba192c52385c710ce2b2404283950ace2b0c4f680d306ba0d1c56340858dfa02144ef8521156a157c1d28ac3015e0f945238979016e0aec56343a58c3218ac05b82bb158d02161ca8867123a159c56189ed015e034c22e8acd158a181c48c876515462b1c15a87090c121bb44b48085162a0a6a05bcac3015e08b4036866a8097063407385c70c960e545628a4710ce2b3414b891d158e175c4ed8ac308ba02dc1d2829d1446034c147819d0562173c5668ac5033a0a3c51b86cf15d228b45188ac910ce266448f8993136627043ad83fd00da07bc02582d887fb0abc18682fb15860ac451b8acd13be2ae4433833b0ec6051405883fd018e14743a580b9094d0ff648f8005003a28dc4ef8ac90eba148432083e90e4e157c1fe85fd094614fc0b888930c860b643e585f70c75012e02582228c77147c15346259586034c28284fb15ea1d2c09943a5948e219c05b8a23145a28c451b85d7158e063407385c710ce2b0c069845d158a0674564862513be1d744cc891f0c92264c4d989c101621d6c3b18a0503de1f744c8863a816f2b24325818d072a171c0738acd0bae277c55c89db158e1d745628aa3061218943728395158a2b344ef8ab913b60c243128aa30eba02dc1d246e5959a1f3c1d280b9099119ae1ef8851108a0afc24288d8874b2b0c069845d158a0a5c1ca828f0fb20ac433583a50b9e07bc03280b103c60c3437d81090e961b14063808507bd0a5e2768553052d175e56480e715860634069845d158e291c2e38867159a181c5148a370dfa0c242eb8625056a2b0c069845d0eba25a4032866a8baf2b243128ac30eba2b343ec87cf0562186c1d28a050992212c3db879f0f3a175a335c7630fb222ea144c2b105110a5e21c82970b3d195623c8969044e036a325c18d0b1a2b3a2ffc13f040e01f22ebc87f13f5171e56280e7159e2b0c39f8ac68a1f20ac47088a6875332041abc15312ed0c4e2af855715650566394879b0f2e08f2073c159148e039c33587d90cce0da2073cac902b21f8431689ab031a182c55786970bd6179456680e713be276c1218acf0ed2) (ReplayFast.packedGroup 6 0x118c116465b8f3a3bf232cc1b10535195e22c8426881f34bc69c840f159108de11c82371451194e4c88ac88ca3382c349868f1c3e388447a8e1711de211c3c4863b9ac60e5a302c30906d1002643880088bf31944257cc831902054425745d389de2b3206ec9df143d002652380dd0c0a002426585d3146e246411c85f88ba72b3c004858d001218145c58a4701ba132c48585f90ba614745648a2d14621d7448f898b136627043ad85b8895f24fc25783a88c4b27f45b589f88c0b224c004c0091206271a025c84711c100264388009148e0374015804b146e28a411c85f9921e0c2452a45d39216243c40a451d9216243c184857c801321c452380dd0012242c015890f061214743378a1f0486259c564451d958a291c06e8009121e00ac4858309158e2b3c564875d0c0a26144818ac308ba034c4bf8acd052e219c2be89110176288c5168a310c0e396c5c58f3f1daa3c4412186250a3a0abc2fc8321139914766fb8a150baa382c2fd8d4519c2212417b8d2f1a7a35446b3800b0cfa2b143d68c6d024a17645778d39120e0e5c2038693108e385c71686a31dd21d7414782b90ff220044258ae50ba6193c35286531bfe384c57587f11cce39f41e58ac5033a1f2c222879f0d661d047848ef51196107c73c8e631c9e391449b89390c061472302cac90056219c52380dd0012243c48583090afa288c5168a310c0e247c08e875d136627043ad85b994062b22295c9ab14f5147656489d10c5a121436d8a6d11ad113e2f58698888b006c00c801d008510f671686a2870b2a3c2fd8ac886bf105c3024009805600220c6cac90ca210f206ec18d1bee03742658f111ade2b1456387ad1a8a338442482f700162b2469785fb112634f433e89031aa20f3472d8acf1e7e359c67a858d12ea1a2467e8ae5108e2bbc50b838513d238042dc8e190cce1a3435187f11cce1af43558e85134e109476a88cb103a3b744a681a91dd2207c77e8eff141628346b78ac50f5a33841af8ac50e7e2b0a1afcc570b7a295a0c6c0dd159e163406e8d6f159217ec6a28ce110920bdc6978d3d1aa2359c3448ac5158e1eb467a8cfd15de34e448389e9138625d457283851c0216e4005867d080e386434686a3158e132c7888ac91126240c72d8acf1e7e11141b584fb158a2b346b785fb1a8a338442482f71a5e34f46a88d670d121eb467a8cfd15de34e448389e913862c9c2bd8911018a0d7c2278ae5070a38042dc851d15d618ec62b8ac318da00cc19c83a90a9e15840c684c08a3b0d7c76a8acd1dd23a1472d8ac7158a1fc440f8e671dfa3bfc35586bd141a12dc35689a70bba232c40e8edd129a39e47318e4f1c8a24dc49c8ac300661474295818c8a3b2b342778b09071205c40b6859b12c2147231dcac50e7e2b0a0c6c18d12d114763f98574888b35bc56485fb1a8a338442482f71a5e34f46a88d670d122b143d68cf519fa2bbc69c890713d2270c005867d080e382c70b868d089e2b941c28e010b72384c35185d515d63b545668ee91d0a35bc56287ad19c21fc440f8e671dfa3bfc35586bd141612d450684b70d5a269c2ee88cb103a3b744a681a91cf2196c7318e4f1c8a111462b85bd10a1113e0928c6c888b155c562828f0f66110c00c808f077110f62fd8a8e81bb35bc5628ac70f5a33844ba85d915de351442482f71a7e35443c68689156e2b9450b89e913860e1470085b90016176c2038e190d1a1a8c5648d2f19ea3cfc56789031cb600ac788819d087a2adc227898513062b14563890f159e2e2c0158acd09de0374564862d158a2b0c07482b10aea07ac55486970486129a21ecdf70cce1fc473386ab0d7a2b3476a83cb087a3a144c2844515ea2b0c07482b1151a1c8c14144458bf62b143d68d4519c2382c2ea86570a3a204c561443d9bee199c3f889031cb6399c35586bd07963ba479f8ac71a8a18ec4d3850511960bc477a894d0d722c0c4818e5b0352219c6fb8ac90bf634bc5678b8b1ade2b143d68ce11dfa3bfc5058a0d096e177473c8e631c9e391449a86590aae3bf477f84b7096612d4562819d051e010c00c808f0b660ee438a8119087a111451b89d50445196662b85bd06c231b228ecc571dd235bc32d81a9083e0bc44658ef50d721d047848efd1dfe282c50684b70b7a1774206841718d9129e44e8a28889f3514563802b156e35bc562897515ca0e147888cf5159234bc3d68ce10bb22bbc50b89e91c02212417b8d3f1aa21e3434489c30b72386400585db080e1a343518e85159e24445638d45089e2b341ad8ac7094e18b456284ef033a2b0c01982b115122ab44b482830ee226f445e8960889f3b5477485fb1e7e240c72d8e0b1c2614742278efd1dfe282c5068658894f2bd456284ef094e2acc1198495102119666b78ac50f5a33845618c6d1026315c2de86588a3b3b545668ee90a3a1fc473386ab0d7a227a55bc02b00110376562819d01b92ace5718ac490a331b432c463b9cb637dc31d866710a21aa231dcdf70cce29cc3f881a91cce1af431d4a199432287a558c58b159d20464088afe955b08c4119849515fd2aa63f9828f0c5a2a02195c32b0ee12a36141849115fe1fcc14788e50c5a2aba544c23301c20a0a53dca8105a529ce70585d50e35297e19285f894b334e44834a5798da0d8244fc6ad134e232c1788ef5129a))) (q (ReplayFast.packedGroup 6 0xb6e19182da94f720043ad49f793ee2e4c4fa49b58bde26d233dc867158a28d433d4a77933a19da539cd511acd246e510898d123626e22e7c9bf0b9e2e3c3ea4a6d90ce28823acce0b0baa2be229ac9bd120614d233dc9a30bde079c2c8867a84af1d6412b4595958a081c023859494d32674531c62d0d41194e0b8865294bb291c4388a2894b3059456646d385fe1b4a4b6c7e112d9295e0b28acc877b1f941de4a558cce393a0b1c16311b90ef639683bc94870b9c31b4421952e10841614a3f8612282251cc70f1389289e5238a1e9443262c5c78988942f23ec39b4a09948e1e1a0b2cac301ca05940708969159d12760b7849c939b2b1427789cd15892746565848f10a1273636786cb091e011c0f1449b9356126a4b6c6270d3d213631382a68f3b2b0c0308a908e73164415345d18e722b3a28aca35139905960b28acb0a2a155c56745cf90ce218a2cec93f0eaa28240b54515959e0594565827b04e60e0c2a1427989be140426c4081810201e44e2426785da174212ec2e506550806565837f0de1076e41f82010a29059613c827304ce25b412e8acf1586173c579896d04f61674567827304f209744ce89110a862b242af875d0fc218b43ce85a9155e05c40b281da9057137c01584d885f30b7c17c460b85be29722cec0d1158505965648acd0aae2b2c4b6860b110a059431687e10abe2b1451b84ef0eba2744358860310561674433884c90f321e416c486d81da03c443689bb11a513ae56685570cfe1de4275816f05491de656682eb0ef1280e5658557101928064b4829b08a21dc61718770835b06b4194816693db03b42b786de93c318ac317449393b6124a4e6c867133d196631c896312bd036606c803f0cb1271656381fd15ea07fa4cfc72d072524264938363121221e41c9492793b621dc514490986c6090c51342578eaa095c0b5490584522b246978a588c7b18b431e48a9959610cc3ff4169846205a2452c7190909224e6a285fb15492186567830d0a4920462ab8ace900b018409c4337866e20122fbc4f909fe2b621b9c32d06e511d614d847502d1177e2ef85f705b11fee5238a1e8faf01ec3d5472b929a0fcc73c46df8e561b7a07ccac51546078c3658ac681e703cc07c83ae869317c41a488a68ab72a64386855a813b2b0c2b380af05760274098803b05491dbe310869e8ea3229445446ab8ac21aaa053c567014d171e562816f0406171a02ec05d053515362c5854c8de71174524435986b2341c17b884919c2337c5908d0886f323a41bc438795960e1c4934449935e1122223cacb133e111a279ca3709e5013e2f8804e8dd320445644335866e0cd21eac76f0ff50e361c683d48cb30044449460f8cb21f5a2c8c591158917d64cc8aa88a17271456441138226183a154c0ed0551004e48186e8801f003c0094493920a17d206bca470a1500d601a80f5012502261cd823301ae022208dc11b158901ee15c807a86630cc43a844219212124a00cc01d003205aa20dc88d1bed022e045842115362b3220cca3f0de5016e34d87f300b5022e563841908462184210841b044a022c232486190c22b0a4e4c6c70b8d0bc64e482f083b3076456245ad953216b24e3c14d05491d1e238871289d32b1451a85ef09d1183e5628363146a183a0e0c1c10e8d222e218842913a9221e4458485110e063a435c86b1591183e37f860e936f2b0c22f806b10a526b65658433011a0eba452cb53114921ae3138602855321ac18489e0828f0aa40a380069177291c48f8786872722ec51141f787262c5c0fb467593be11c452386748e07023438149a9861a25843a9499193520a6a4c2cacf072a2c4a4c1c75b0eba1b5a4b3c91b0e6d24e6523893590e2273a483c017002211442b383de91eb119c22e898a87c7211442183e291df2b0c0a184570269239e73d894c91c30b9c1d748cf959a0bb450048c98ab627cc1368a4315b5230e56180cd0536019409c44fd8f1e13f21fec06d11a5046e0d083fc8233046408d81dc917b298c5664025958604f401244c7898e22ee5c98a20913f21742f642e185c212543b8405f8fe60a3c34b403b80be00ec1f24893837e2652428cacb11860ec23c6cd391aa61e323eac8670fa9007e00f8019014a123c1f2484b909626dc02f804d0761212e01c80450761207e316899d0d35018e4dd88711086234a028c06300a20ec240ec2e515990ff627086ce83c328dc51a81e087ab25d43328cfd15de34ec1ea83fd1591205e2e28816902b2b0c22f80e9144917762ee8a689027239c4d648118b2627b2360cac3027a1b02309c6131df9171e2e38ac48faf0a6c35f8a50843337dc539416b9a0e3424563821902d501ee058812e805f078c03d802e8f97123c458473d87ca119c469455d958a123c3658a7689db13b42ae473b8e7a1cec45046e990ba1f5a311c6231471116e22d86e88f7701e403987dc80ff01fc24f4789856222ea1c9c2b90f110cae1c9832a8f53188c4a347258eaa1d6415342a185421c922c7c701138908464d585ef058d05ee0da858f09b105ae10882a4802705ac0bd80128f3b18b426a4659837219623c4c70f062108b6561806b057608b23a0c8cf1192189238ac7a916e61eaa1b2c36510ba23a445446ab8aca2b621b8cb8b121e0b4c2b7837086db15941b6468f958607d43dd422d9586) (q (ReplayFast.packedGroup 6 0x90612088f280732b2c1f88039076512ee3f0866f057201b40ce848b03ea13445664039857201b401c804d0975134656586cb040e268c15c806d076a1ff42ab8a030de21a7c363894b007212ee561813110ba23d200ecacf003a2b2c365819315990b6e23f84d883272b2c1768557076d007607b8129057201b416d819d091607fc5678a47033a17c4565866f0fc22b3427782ed0aae0f8437883b700a60b9c1f785ef00e6007426884a713be090c54582b501722abc04c84bb09722bec0c9869e894f21f425342db959e01b4566858b15960bb42ab847102ca14dc1db81ad07820bb42c582db10c103de07b8ace893305fc247422f90ce2b2c15c8a470afa2b341da81650a320eec1e2812e81ef08bc565880101ee155c56643af934619bc15c806d09321a84561814501a204e207bc7e101ee268c1d782ef10ba16ac45348018fc22b3407b83e08ad706842894523857201b41da83bf0792295c097422f8fa608ba07bc2b900da0b9c24c80f7020a04e2268cacb159a0bb41f082e70c6e05c43ee86c300f2123a117cacf045e277c5048471159908be567822f033a2b2c33782b90fc201b428a89a310ce2b341c981650a32155c51b86f1158604e451e88f509321d8c1e287fc87c32b2c1768557075d08be567866f00da21c456189a311ea2b342c5846515960ae40b285190aae1bc403d885315321eac363852283f302c43b140db800a1c3c56940a3833e019415782b901b629442f889a30d32063c34b822f0c4204e414e86eb0dce20fc4008adb0ad6281c31240918122028c1f040ff946e1342078c0f101fe07e2497c38b085e24ba586c14514d1237e73388df102d2c2e1db88b107620b9c4d787e10d2d2c26458803107612c1e56284e10b8d2c165238062960724fc0b5476f8fc21dba580c5610aa2151257fc3811a621e32531c691129118f656787150b5a18f456443e78fc2298a13cc47104f10f861f08b3f07cd2bf656182b10f5d15361c1854c95f3163455449118dc2189c34a407592221502039c07500e6077a0d4ce5b03512bd621e876d0d452bb647b8aaa84af095c555474f81521d3c3b6c76d1c252b963278a8e95c72b0c05780288db317c44d1869c8adf15bc36c829c95c30cbc280817a95bf15bc24d829c95af2b3c2b3898495a3162c23884d8958308a45674ab782e22b342ab8306900b2b0c09f88048bb31e7c0a485628b0f161c4e742778bb209dc67a85c8955303a4158827c905f2b242fd8a6a87f72aa43634247848e09240ff43558a520d521facaab0eee193a1a1c6c707ea0fec4ea41f9905e1f940fc42c785de0d0c2f382c695071724555434180d60d024e9c66913a5297e2f789a31145296e21686c88fff2b2c1bf87ff0de20134152431785d20c5a092c12504ee33d447b4a0192c62b5455b8cde862b19e418a46d3904625d42ed83810da50b3e2c982ce8e9f38bc3a747f19c5e1fc2351ce2f0d45270e71687f08a7f270c29f49ed93863862423c8470a7d0d661ac8d3e80170d6400542f785ee34f24bac2f71a7d208e17b800a8c8f208c323464f9046193a4b1c8231a7517664ba85d88ccb25d43324125824a17623d3ca830f4d03e639680f8810f0034043431d8b1a296a170c01505c109e618e82788dd31254500438d871a1ba223ac4df08e91dc618c8770863f19bc3ea416988f205a206cc31f01b11fee07889ec89e318e44b144c189822b3a249c44109e10aa64328492822703fc15441038206044a007c1af001d1bde0cd8454864f162452f43158bb60c9a110c6f71ade088469f83150d1234bc3c646d38d120c52193c7fb062900fe01f81b3064e29422c9c1250cc90e066a285fb14e508860058d3f0bb5087e1c086d2843b088410e821f07f100ee56180a5007604c21c2c59307092afe4d1866f144109560af825483ef2b1c15c870f03ed2af605684a487db0fb45654a3d8b8e11b23bccacd0aae1de43124475946e138451e82c687db0fb445f41a7834e11d21a3cac300d60d1a3e5cacb07061f2a469ce5b0f81058e0b188d292c718ac3dc89630c5d2aee2f7818e956f1eb456348f38b1623ca016cacf072a16243204027805a009a492c925159d2ace4de866f04f925ce567839512e52abe0298093075d2ab64d588129553102420289d48def0bdc33289748caf1a4432b41fd958e07fc37b81fc910b0c740da8278900719bc442469d90061a7252dc45f01d20e2c21345999906320449f86e10b3125c6561845d0269089673789711ce1021e1128086947f26ac4da414790e2296a028c051028d160e565802b05de160a3d3c3e70c8a02c454c87a69083157c30a47fb8f1a1a222a3c66f0f0113062a38b47098103b607f80ed147d1c0e233842a86930bbc1a4469182ca2b3231ac50506d91556420863489e30a442bd84f10aa9150e567854313be11c43fd468d87060a6c18687028a7f1a34348876d1c2d103e63681250a7e2b942074aa59a5e1e32210c85f1086124c210490788c602bc17f89068b9325d42e44a9185de127a4f4c111027104ee33789bb1031046609e8021814a04ea00ec8b115962b1400e86cb023227a200ec021003a1f2c56549e9958a014c1d786c7022e0772482cd6f120a27a2546c09101460fa2507ccfd15dd224e1698a0e872f24141cb440f959234bc207822911251ea64ce86690f51) (ReplayFast.packedGroup 6 0x16bc3a8893110d501f63f085e5075d01ce00e899d0cde2b0c47a819d057201b42718073033e038c2c4832508f6136401583450d8901ce4ce866f158623d431682b90fc201b41d78ab10252238c15b8073159901e6363818a80e72b0c2388165035a04bc055829b08fe0b8c4154035933a19bc3f08b0d100500c60b0815f07cd008e56182b9014a10ac2f0894b103d0076565801d124a0dfc433886e803b219c3f0866f003a26bc5658031086602e420a840b004601b401a801d00621f84337802300da2b2c365840b040a08242188429159e1aac1f48845082a104c2088b1705722b0c07188530d8e01cc2908a47159a10640a3891d12321de451880a312d100d615c88530f2204e403d86c7000a2a5c01a4073959614dc566403585ae00ec153403190ce3a140118203040e00744d78acb07e6391c3d6866f19ea002c15c87e100da00c46fb8acf1e7e00d43ea8a2108ce396c04e8c6d01ae35142c980b90bf633f433e851515de33841ac88f714e62b543458d4d0c76211c29686a5159a2b2c1038ee91cb60fcc72385b31e2217544688ed51c161ab453a86b30152237a01dc6e112d900d600e82b900da00d405a813902ca2b3201ac02300da19bc00e89af13162b3c51087e10572035c05c803100760b2406080c3006a18843b7869709aa093c2f881d902e2231c0388636806b007403682b9135e008c0188acf0cde28844c5829501ae1fe401d80c3017e03041648acb0fc202e443786cb162e00d4177866f13161f8403788cd118e26cc3a883d5145a284c0b8875b15b6189413685a480e31ca43cd879714f627fc4fb403b88ce2b2c365820504121124355844b07ca00ec04b86c7151a2b2c5668557161100d63fc82950fc20ec4585803505ce04a42f885ef0d3e07b40ec824f0c0205c42ac8637070e1e6c3cb8239107e232201ac7e107622c2c17385f10bde07640b885a880632b2c01186cb040a08241018207003a26bc33782b90fc201b41a2834b0876110456786ab1586288447a803b116a19143638a47013e2b2c5668a8b0fba155c4ef817113a219345214023803a26bc565866f05721f840368073033a219c0ff8a470062102c20884330826105405c8023057201b43c8402383f2038c097885315862b3456785570e1e1f8401a89df0a42268454c83d900e21eac36687290b560a6c41c80230c2227d433f8349010900d65618acf123a1064514815914621c5405180f6806333d4005807300da0ae40ce851506060d642ed848b159a33840ff8867003a26bc56583f30f5a19bc74287d514422b3c79f8ac318da23dc56a820f01ae315c01a80bd018a00c43ea8467057201b40b28790806335142fd87f91a9a18ec2038d451cb6291c76a8acd0a2a33843878ee910ce3c447238acb0baa231c4d988d100fa382c4ef86930a5a1a943568079068a00c203ccdf714ea02a47338e7d134e0d54465894d1dea234c35c8aeb102e384c7848dff1dfa16842fc85d6806b19bc03682b90faa33d428a830306b21eb46708c6d11ee2b54107848b052a119c00585db159a07fc01a82b900da05943c840359a8a17ec3fc8d4d0c76101c5658a47159a2b3c2ab8f3f10ce26bc5108e5b0faa3a1476a870f1dd23c441f98e470baa01bc46389b311a2382c349852d0d4a1ab403e89df1342103c2c280a91cce39f44d388cb00f20d1401a40f7953225a432040d781fa27a203ec419145227cc4fc8a3104d501ce15c806d0342122c265801d159601cc337843308621054208840b00da0ae40d0848b09f213fc4188ac301c604e409780d7159901ce56684e100da0ae4039885d0342291c418870f003a26bc565866f103201bc46385370a4a2a644f98a1304b2228c52f807c81af2b3c29b852508e215841ec80710d9a0d5c36c860e81730584227407d8be2077203ccdf706aa1c244a6861311a62bac7098dff081e28ec52f407380da0ae40d0848b09960074565842f088210ec1a5834500da0ae40d0848b09f220c4566870f159619bc15c806d10322b0c23388c7159e14dc3dd855708e22a643558a8b13ee12d40b2884b138e04e2037c8ad116e262a01cc479117900c656684ef0f76155c54588bd017200c40c14035959a13bc3dd8557151622f432080b903061594018c1870a1a035a00ecacf0cde1f8400e820309a22b3200ecacb003a155c566401d897600d4117801d01ee17bc2f8819d00da0ae45238acd03c62b2c3f0866f134600e43788867158623d4173817f022e1a7c0ff812900620b9403787d301fd01be56182b900e6077c152806f02a2258409c403195862b343788a4715960edc1f580311622139c48c89df0486128415a807901260a9404c815106f601f41a98378845f00d403687d3045d00c603981df0aba01bc3ce81830a4e00c20c5c8550c6d05fe0bf82470ef60a943ce869e806b01b415c885d0cde268c01c819d03fe03dc2f785f115962b3427086f103c601cc0ef82a500de2b0c47a83f10482060c0c5809b06fa0ecc08b8035006200a21f8c0f70bde17c40ce8855148e057c09487e112ee1694310824302b10df615c806d033a07fc07b801d0bde17c427081df00de01cc0c1818b06fa057c09481ed0c0211a45618471097613e427f856b0e1e2b2c33787e107d60de403e85ff029a0544168896d0d3e1dbc2bb82e70f0a16b429186170f55))))) (q (q (q (ReplayFast.packedGroup 6 0x794443426b87c61cf2134c48711b2119c533425d8dce1a7202ec22700b903d6562819d15862bf407a8a3c848f3804709884e807f0a3c0ce803f086e0c843c442378baa0f4a053c0a707ee0d0a11acac50daa078a07aca47106903ce1d680f301ea078a0efc5d501510416555810483bb37dc43f85cb0fe101ee11c807b05ad06a60d4894c82ef2b2c72383f3150d057e79f8e471596396c1f982f080932b2c1c18443009213bc0c984450ab902f646080bc825b25d45528396820b2a3c10c40f7934e3cfc41440bd91f602f205fc157025a1f6a018cac519be1d54576400b8cde002a011cac30562059409c400b803a002c011875d017e26ac018806d158603a422e81f90dae1ca43248177142a055c12180db85a615ba05fc86703bd008e0118ab1159e002c00e806d017e08a45668a9a817f26ac31687e1154e2bcc0bb84670ef614aa011c00b003a2b3456780db0b1a26ac55380bf1586119c0b280231499036e0058a4710be08a406d8acd1535036e579851d07390306169874c817f219c0ee400b959e19bc005402f927e0d74275400b8016163401740bd8c3a0a72017c02f159902e61778b0a805f00bc00e80c10eba06d40058ac308ba2b2c1c1806d10be0594158813903f21b5c2d5853705622b2c05c8104805f002c561845d1596155c060875d070600740368165056204e40fc802f1342148413780b9077a2b12017c0c1003a1d74036800b158611740b281f90dae16ac15888530272217c5238acb0aae0e0c3f08a29146e28d4562819d017e057c05c80bd148e217c5148a35158a067451b80051072189412289a30e2e17c4017825912e502f639485eb01ed02e65658557153215942b0881b0e1e07fc10182070179002e060875d15960e0c00e87e100da268c42e800b103221bc3ed8467119a055c2c5826904be09ec3b1851501622b3436b851f0aae1ee405c86210c0a090c20c80da801700743ae800b046a286c50a4235803a03043ae800b159a08d45238acb070614dc561806d02ca0ac40398acd09c211c403680fd063e119c46388530d5e1de4363822e846b1d7400e83bd1589002e74280c10eba17ec6a285d515960fcc723801d00da3c4428a80fd063e2b3476a8ac519c20c0c67a8e5b08ce23445618c6d02ca1eb442488f712ea002c79f81f91c160ac44298ad50bb60e0436b851f1a9a1ee4697863b1556101c2eb86930b0a14b43f4824683ef04dc41740c181821634060806d0faa119c13d81f681832b2c566855704520c0205cc1b7158a01b40998853018202e434b82a70be2001457b40db846a1f8400e81b7158a119c036813303f2214c06086d701721ca400286c703c6291c2f882370c4a1a6451887b50dd61b9c135872901b6206a127c2b5053600341138331132a18842f889a30d2d091e774877506de1202120ca8f14a908e654b86f482bf22740af422f80da1c3c41841f795860aec3c841ed9086291c4fe81e5069d077e50a815703bb19bc0bb88e283b317ec31d41c990e2291c2be830e830f2b2c562849303260fac1f789cd04be0a2c31a892282ff0e0c00b847705c105de3b387311429058619785890e8d00763ae801c82bf2b2c44d842f05da238434b40b3816602120acc3fb076d04c65238368825f0b94042412995d61fc208bca47048628aa082cac5092e28d455b8a5e81ff3cfc76a88cb1dd21c2207ec867157d014e176855700a503de0b089a30d3102766ff809c81c7291c2c340d791fa0a9a062cad5026d030656580d7021e042c08280f9076502fe56185c7027e2b0c06988a9020a04e205ec88b0ffd028e23b825c813f2b0c052894b026102764f6874e803b21c400e40919a5e2aaa03eca41145e288a00ec01d159d01be233845d11fd0076037801d158a01b4048807d0b1a162c13d8acd0e5a0e4c5198a2f15960bb42ab83830cde0ae43f08a470afa286428c817100e61fe40c98851135e0b9c55385a90c6e09c42b9407d803a024403782b900da027456682b9003a01bc0b2806d02722b2c176855708e20e0c18388cf0a6e14940398233046201f40ba409d959a0594562872d072628dc09c8acb05da155c1c18a470a8628242be8a19046608c4290807f02ea01cc03e4091958a1cb43f089a309d217bc51a89b5075e1644426407d90a222c40bb804d0136024a039c3bb078a04ba037c2b9003a2b14561806d159a059409c85ef0069008e0948034803b219c337801d0a0e2b3a00ecacf159a01b43f0866f003a267456188f5006218b403e82b900de01cc04e82950ff2008c4bf866b0026233446389b3123a1bf414e83670c3a024423b84790c1a117415a8969016201943b1409181621e8c3d085e10e06207c189815113ee2bec28b8085054e0244151409d933a19bc4c982d3148e2472045ca47123901ce00e806f0cd619bc4ce862d0fc22bcc073898b12160c243fc8295119a26cc1628a2280df2b34039806f0b1200744ce866f158623d403682b90cd600c4316807d033a1f8423884e1013a0a543fc88b7118e26cc04f84cd0116108c0fb807b00e218f204fc62d09b200ac17782c50ea1027627084710b1226743378ac311ea038c31687e113260b4c15b86bf06e629643628139148e035c486881f0dc21b6a037c01d0cd619bc4ce80310c5a01f43f08af31316238c14a87f9121a01bc4d981c9145a) (q (ReplayFast.packedGroup 6 0x1a441a340db9cb6036a07cc46708b2047207ac48d0912272206dc6bd01b6399a078ce5b0d521a9473383f31c8a027206dc9c30eda1fc203ec07d1599030601381e280fb01f45658ac3007e118c03586910ec602ac56280f101822b3c019817f12d20c342e840c180fa2b2c1f98e5b1c8e33844248c6d024a25d41c088230bf6351433e8acf158a067401f869115860ac40788d2f1a72353431d84071bee211c29686a50aae0e0c231806b10a6298c3d6866f19ea23dc55585d7013a399c73e80db01e22b3c00581130cde1f84562803f0d222b0c1588d2f00fa2b2c77485570706118c03587630162214c5318c6d0f5a338479f80c10146315c01d80f5033a090c4d08231049d03d676a836f15960fcc72d8df71c8e21240928975070217ec6a28d391a9a18ec67a88f71556175c04e8e671bfe208c33e8407108e14b43528f11052a21fc2da8c830dd6291c43384191412051c3e98a311306270441b40db9d0a269c21280f500760a3c06d40f59e220dbc07f40f1958600fc231869100d60ac43b180ab00fa2b3c12f8acb07062b140ce80f100661ba40c3834d125103c612f8acf00fa2b2c2ab8383007e2b0c2318ac5033a298c33780db1daa01f456583f31cb6391c6708849104617ec6a2867d18da04944ba83811bee1a2c56287ad19ea23dc56a8d4d03b2211c29686a5159e163474286ad1dd200fc3488ac308c601ac158885314c63cfc788803b06de1acc40b8f091dea232c4d38e7d1cce02742eb8d2f1555036e088810b07da08d203ec07d159903065628ac305122b3c15886350286118c0358763015606741ca8655052e1c8c55c86c514b6275408484e7044501f65678ac5007e1a4456180c108c601ac3b180b10eba276453180350cde219c2f585e50a0e090c06d814501ea01f414481110e46195a03ec00505fa238c394807d059a17f415340db90ce1d744ec80350bca090c20c85eb0cd619bc3f0881f00760b045228a95123a0b5c06d82a681832b0c01f846314c600d42f8866f00d61a443b180b10562214c562819d159e16042c6857b04be078c1a186c7000a0bf403ec8670bd61794283872911c6191454c875e8083320c3738c80807f03e401f80c1158600fc05780f90e5a1f7c5238acf04520aac2b38acd130a21c44cf878711760724020807d159604744e089b30e0601b43ae875b0f061e94324824305b21d0c32140c18e5a2b3c114856701822b342c688711176072404580f1159503e601f8acd00162b3c2b38229130a216c538825f10e2022c0b28ac5033a291c1558ac3015e09ac07c866f10e2238c39986ee81f32b2c18781c913be03e448c80270da10306567885b14e22b32026c11d0d06224a024c6fd15cd00fe28a803e80831cb45198392807f2b34020803f009a030476a85d51bee3ba47238acf0b1a0fcc6a285fb19c22124411867d158a1eb47058f111cb633d41818975070201243458c570d2617242968ad50d4a353431d8a750152399c6978e7d079617242ea8df71c8e17ec6a28e0b1e7e396c55585d71bfe384c57587c1052a107c0af8efd1dfe08645058a0d0b7a31b42da40c1959e16340b288710aae2b140ce8395148e124c27782ed04ce0fac4e68253051609644d08a71153a0eec3558479149220b407682b501160a7441f862504de12b424e404d959a2b0c158804108ba2b3c2c6800b022600fc0b288710aae2b140ce8395148e1d74337808b01820b4c37e8605056a0cf405881f90df61f0c03280350f9a25a413a85f104b20c34580856503c60b94182820311161b1c02683b8825b121454282a68093391c567858d10e22b141478433033a0fcc6708849072a291c7058f3f1e22396c2ab8049088a1ec437882351dd237dc2ea880d0f3e1b5401e868b1daa1a4c007816f03c214b451486a50e6a103c0968dff04da384c7338aeb052900fe01f885f01162b3c020858d0016044c56681651daa17546fb8e45159635142fd8ce11092208c33e8ac50f5a1d747058f3f1e22396c33782d319ea0c0c5618c6d00de1bf447b897505620a7456a83811a5e0cf430e8d4d0d162aac058863b0ca2175c37d80290a5a09b46ff80351cce384c2f586a915d614cc54f8ee9052900fe43887e1159e0104337808b159a002c565862d158a0e54523875d133a2b0c22e803f103e1e043c780230a56225c447889d094e18a446c8393080621144f887d30f4d0a5672d8e4f0d7a22ca011cac300c205440114271990632041ae86e7153d010628a804084df2b0c247806100e503c6316899d01e2238a020c87101163a142fd8d451c163cfc7888e5b158a33843d68849104619f413783f3008237dc2ea8ed510de002c67a830318da044c4ba88f705a60e0456a8e470d163534349863b0a5a29d435280a90d5a399c73e89a706aa25343e08aeb1c2637fc2eb8d2f1555010613783f319c2212456287ad10e2291c2fd8d451e7e2b3c78885d319ea0c0c4ba8381159a3b547748271008224dc28e8653071109c60248c571a5e17247238849104619f47428e0b1cb634e46a6863b080e2aac2eb853f04da14b473386a51cfa1ab44d388cb06aa3bd44a686b90f82205c1238f091dfa3bfc5068a0b0b7a16d46364049958a0674147804884df21c40458acb0cde002c08988e2824f1f7c08f81270b1d09b6705858503bd079646c89fd13e6) (ReplayFast.packedGroup 6 0x7b407684851102215c05e404581662b12021c037003a277c56281a3141100765678acd006e2b1405f801d02c2219c55f8022803b008c07e8037158a2b2c56680bf10ce2b3c2ab8ac30eba008c22f838b008a023c00e88f9033a090c0218acd0b8e28dc5238a2880870a3c021408f95962b34175808e806f2b0c1588037052a2b0c566816500e100de5678acb07062b0c1588037159a059406940378a2a2b3c561829500d614045668acb0aae07d45658acd159e155c28a8295158601ac15d802304be145413d81b103722b3414a8acb11d600dc07f425f856a13020fac1f507da0a92129cee904bd07be0f787c90b8a05fc12981cc8577008c561829500d614545668acb0a6e0ad6561846307ba10aa14acacb159e0e0c28a8acf052a2b34565855708e2162c55a4295959e2b2c1c182950a2a162c56742a38eee283a14acacd159e145456585370046155c14a82e5078e22c214ac515159a2b2c29b8ac310c2019414a429782fe0dbc480429590e21d7401189bb10860f5c1ee842b0572044452388dc84cf0684133428982fe0e9a135c1d91cc61ab40f0826a823704943bb811a84df1a9405486ad0eae09ae35989a7130d097676e825c81ef1a943ab86ad01ed099e13383a684d306844d3825f074d099e2e2817e84bf1d240bf425d9daa07bc3e485c502fe0e9c129c53b049f3ba435b42359dba07ba111ce0b0baa1a4a10fce790819085e35d8f0683f714a477b41f991961ad20f7c8cb1ded07867348e7e83b3399c35441c99cce39fa0d6c8230cf9069641185da83433cfc33041879e7e198a0bfcf3f083905f64918ac681e72714079416f8efe09a20b4c555053904262b4810880a7014c565415f87062c020a5c471159d021e0708086824f049c5644143921e274a09ec13d0c8d04fe18c821e81b306940b4400d801a036209ec27712c503d651a817c81a72b0c09f8061027101ee54b807a81670bac07a408f816622fa022cac301a62b2c09e808f12aa0114413411b859e2bba08cc52d0d4d045e6fb811682232a5c11c88a4821307ec245870f0572206a079c1ff148e0ff205fc02300162c1201cc039159900763f08113003a02fa01fc5eb04b9008e01f8023159e11c456640c191aa2e1446c40b980ca06b2026c2d100990226337872d0cf501c6231806b0231013621d8192805b02ac1a0402380462b3c01f858b08ca21c40164049946a057a016c66f0a0d008e011803f159e162c5668165036a2b0c158802d159614642e88557070615842b28259046208cc1f680350282050c23687e300fe0b94186806503ea13e42fb880f0b3d00d656588c305ca22c41dd83c512a900b65668023006a02240168871133215b43ef875d0e5a28d44b28049009a242c487897d05a626cc37187fb0bce177c45b88c7115601c41778933140902265668023006a00b401f81270fbe21c43ae84df146e1df40af812305aa142c37f804900fb24c41b8402d807e2b0c1588acf0b1621c40b281b5072a117455c802d00fa1bb4568842d0872291c27c84ff099e1b243e7891f00da02c436f8649048501f601f8acf15860c9c4cc8395024e0ac4438875d066a09644d8855f05aa28d42f6402d807e2b3c56183271332162c1ca8ab908ba049c15887df10e21d740b28a3709ba136c3be889f02460b54285855f0dfe15240168259046208cc2b283350f9e1d2c44186ed01620f6446180650c92264400082c7053900d6011803f159e162c56681b5160e01f45678ac5004600fc5618acd09c219bc14781b5160e21c40b2899d0a0e23d4574814b0172039c199890b0bd6045408f8acd007e06d45838ac5051e059457486c10c5a1f842c58ac3051208cc27082310562111433788710eba29a401a88c30c160b7c17d832309921c9c130867f1426156c281407d959601f42e880890462099407940b98b160a24158828f066e0cd4305830c804721c4011800b0cde135436f86210211008e0118acb07e6396c723803f159a34bc33282f7070217ec6a28ce104ee34e46a6863b0cf219f42038acf0b161744207853f0a5a1a9476a8ac509c208c4119837304da399c73e83cb04b2099443880c1159a2b2c7748acf0706155c01f8ac50cde13843ae8f3f1daa06d472d833508fe3a146fb89a7134637fc05c875902210306567803f036a2b142708ad10b162b2c2e882590236099428c85650ac20e0c2ab866f02ca2b0c13780c1158600fc08d8acb158a19bc0b281b508ba1b1444581e30be2009c36c8b0b026a2262060c16f0182214c09a81ef0db2078a060c0c105d6182c58588610be2293a0b7c4671031030656282a50d8e0302011c03f158a2b3433784e10fc218b44ce878f02961f8431685470be200fc562866f133a207c43884e1036a2b140b28ac300460ac447a813514f20a920a5c62d0fc21d74002850b0d621ca40b8855f157a16e209acac3014a052c09a404b9bee382c2ea804a82231f04088415f9332227a08bcdff0eb104464a6821681f72b9410c40f395960e0c5618ac503421384583855707da28f446182e50f961114103880501f603ca085cacf070614da084c72d146a045a05cc7e11dfa3bfc08484b7000617ac409848f0171042629987b9158a16cc29982070c4e063c2f8818a81ff0d04561403f8a2a00fa03ecac5051e2b2c1c1855707da1eca01fc07d007e))) (q (ReplayFast.packedGroup 6 0xb2c0878490801b0074561802501a20ac40068491021e1eba006c01d1ade31b42c98ac30e7e337c0928025045a1b4c4ba83810d1200346fb884701a20ac46978d3912de37fc4f68af500fa18d40388805158a00d4566879f10ce266451a80ff01561ebc0a0846300d606d40db81b3037e25a42288ab91daa022c012801d1586034415880ff015601f40d984510e7e2b1401a800d159a25a411687af028a118c03582b509e21504131807b0091022e72d80f101160bfc195822713ae0bbc27d836481173a143568f1119be04946978d3912de164c4ba83810d1237dc6ff89ed158a2b3477486b303420e9c0bf85c51e1221cc4d3808d158a28d43a78e450ba2098c31687ed042228fc07a808a811b1d5c3c58a9e81172504358400d803a2b0c01282b101a203fc055800d0116124408787ae811706bc3748acc80fb06bc11888f08087266c3f785f2804b007456182b101a200942c5858d10e200d439f8ac5011a12443f98a4712ca273c4ed8043121e0b4c1b1807d12fa022a021c01d15861cfc5628035004a162c2c68871148e273c4ed8042811b0074561873f158a1fb400e8ac30e7e00940db8ac50b1a259415880d1006a0234169807d12fa022a046c01d15861cfc012858b158a16344388a47139e276c021803481172b0c2f1887914d201b4325407d90e219b408e404381ce20844b54025803a2b0c15880d101a612444788231046600941cc810f1185009600e8ac30e7e2b1401a808b159a009423882b101a623c411982311ade31b466f812501a234bc69c850912de164c4ba878d0d12382c2c28117011a37dc6ff899909221fcc13180b30442088c0218705100a259451a8049022a18ac16a87b915723ba454f85b31daa157c03e85ad0d4e190405f85651cb6036c1e586b3017a3a144d388731e12061c0e6817f0b7e3c147788edd129e398c047810f118502f6068845d0d7e275c26d84f902f5023e7278e4505ca250423a8a04804b00746b78c6d15861cfc66f812501a20ac46978d3901a614244b7859312ea1e343448e0b0b0a022c08b808d006a26645628acd09221fcc4788263016608841118043046608c44028f1112ca219c51a85ed022a0b543dc8a9f1daa190c353807d0dfa00943dc801d15861cfc5628a35006a0ac423b867511860d8c39d81450c6602f2012c0cd072a0e0c2288e851c8a0abc3568e4f004a1a1472d808e819b2b34561899910ce28d42f682d51dd225947058f11022a16cc03e87b90c56291c6fb85d50b5a02fc1c981471212033439d86330c363a1449d87ab0c5e26044f881450ee6135a05ec93b13c1022e00e8ac301a20ac4069849111e208cc118808b0732043c461408b817a007456182b101a623c411980cf08f608c423f8a47135203442488293159a022c17184f909fe264455c88830e960a34422806d08ae23bc21f80c1078623a423740bd803a2b0c15880d311e208c411980d1092202f4008810f118502f600e8ac30e7e2b14076803505620344069849111e2098c4b2872f05a621c41188233017a0c34000896b133a043c33489d9131e02c44a240ed803a2b0c39f8ac5148e16c2012c2d310e2291c4218a9713761d1405f81630ed60a9c31f823f0049034e00e8ac30e7e2b140da81b7148e21c451a8a22819b16146ff80f11c261ab457586b301b609a205fc84313761962047c9a71cc6023a05ec82d086d02ce3db8798811b17544e140438baa10f201ac01d00862b0c068858b0ea608cc15881b50922120c5658acd0aae0e0c01a8101020e201c172808c811f253c01e408d95960e0c56180d10b161d4c11982b1036a124424189a911860194308810d09a60ecc03986408117033c2304043959a2b2c00e8ac30e7e2b140218229148e0c3c4ef8934808700745618acb0706155c1f682b101a220140458491008601ac23180710f5e03fc1528807020e02ac00782e508fa0d6c34740438086396c56583f31c8e00746b78c6d0b262b0c39f8cdf024a25d41c086890da60ac4068808b092234bc69c896f0a7e14b435282930e0a3ba44028f1104da1d5c047858d0b023a1476a86ad134e21cc35b81a1039a05fc2e2808d1e11023e565801d15860ac406884910706155c47882310466043c01a408d8ac61e7c22b86c0806b2b2c56182b101a204e401a806504e9022e565838315860ac406888050aae06dc0d781b30d1a005423b82e504ea22c43e583c10d9a21ec03f8a370725010e565838300850116202840915b1010e00e8ac3056203440218491008a01ac09c80ff021a04041e483b4808b007456182b101a2010c2488b0500da04e40868101076a0f241df876280870074561873f158a28d443381b7098d00f676a825c806f3b540f74025848605a200ec0230ce22b3400e814b159e2b3400e8037158602fc23b8479019a01ac0128ac308c602fa01bc037045a02fa01bcacf15960e0c5668acb159e155c1f68023008600dc5658acd003a277c0458045007a1a0c4338a970eba023439887d10d0223ec11c871910160a9c00182a50b8e28dc5238a28811b00744ef8a470c0d00f65668acb00462b3c2ab88b1006e00745628867144221640468969007a0a3c36581e2811700dc562801d13be068c5044043803a2b340118acf1596155c4ef8037158a0e2c0218045135a25a41988867152e1d14421808b14ba) (q (ReplayFast.packedGroup 6 0x141c489853080272b24055862d159a004c05284d5158a2b1c011816101f902960558ac9014a1c4456680130b162b1443381ad03562b1c10a8711158a2b34238858b09c20adc1b9802c842b238c2fa827f158506b6270847115c22b1a052c0130b1626fc5618753158d004e0558ac9014a19bc5638013004502966a28ac90bf637dc6b780ab014a1c44670827710ce08542c689ab14422b1474285810af62b1c67a87ad0b922b544b78dff1dd22b0c63681ad0cce2a3c6978aaa835b2b1c76a8c570cca1c44670827712ea2bfc3448ac50f5a33d42e48ad512de37dc6a285fb035a0f344238dff13da2bd407886ad1e222b3406d89a7006e21cc76e86b7035206840e6817f0b8a3c2477e8eff0b4212cc1d48d2f0749029605582150b1a043456480ab10ce08542c680e70cda02940db41f99cb63b5456680db1c9e269c731826b006e3bf477f8a0d096e1772052cd450cca2b242fd81ad1bee35bc1e68ac719ea02344ba8aff0d12211c0558867042a1634073866d137e16042bd8acd1586118c51280a51292090c0958e851e223b543d682371a5e338469c85c912de2aac6ff8a8f13da2bd443f80f101b61ab44d381f9034207340bf85c51e123ba4439421590ce02ac4d58ac9042a1c44562825314422b0c074828305622b1a129c0ab042a01c410a8253015501c67428acd10ce141c6a28665159217ec0d68df71ade0f343888ce104ee25d457f8689108e2b147888ed5158e33d40ce87ad0b922b544b78dff13da2bd407886ad15860ac413e8a891a5e03945558071151e391443f81dd0179094e5648711158a2b1c0ce8aa9158508560558ac90cda19a40db8ac3137e0a0c1588ac6836f2b1408185ef146a2b7a05ece5b0179049656283630cf502ae56380ab036e162c0928acb159a1494492816b158506de5648125158e03f40114125959602ac5498acc81572b2c10a8ac501562b344338a35061e277c5238a28815708545628ac9036e396c0558d6f158e33d40928215158a28d4565858d159a2a744ef8867148e28a2092c9a310ce26d40928725047d091e310851084832b2c77483831cb635bc72382ad1122258424883eb0516158c4958d2f0d261e3429681c98d12072210ac1b701562b245638acd042a09040cd8ac3068e241c4b04241958e1eb467a8e5b1ade0496332808d10ce3a147888ee918da04946708a3502ce0e4c39781471172090c33487d4847f17bc3f68abb122226fc57e41259daa2b2c1f98e471bee315c3328975034a0f3457f8689108e14b435286ad1a8a2b342e48ad512de37fc04e89ed0eae269c01b8edd14ca199c0c68c83190224fc09286e106de053210ac0ab158e067457c8ac2836f08540db85cf068e2b1a10ac1b71346219c510866d159208540818a1683af07440eb8a9112f508560558d6f1bee35143328ac90bf606b41e681b71346219c51086690cda31b45618e851e22391c5638cf50f5a0234697897515fe34e4344896f108e37fc04e852d048608dc6708214846f291c4e742159c8e37dc2e48237155609020dbc1b7158d079e4da85bc836f2b240db81e70156067457c8ac283cf2b143f685ef146a079c56182b108be03a4433806b0676268c4888214836f02ac0db8af9158502ae56480ab00462b1a055cac7011203f45668ad715962b342ab80fd071608fc561806b01fa117c54b8ac915461a443e9881501a61f6415889a3007602c400280ab103508fe2c689a110ce289a11bcacb04423b5411383cb159a391c62b89a7006e3b741168361127e0d743cf81f90342094c0e6403b8eba0cec03d803b007e0a9a116c65f0e55089e1f9868484430fcc353421b92ba255c4c64215936a1ce2108c9a310ce2282087cacd05d2043a104c2e308e620aa087c4b50fb903d625482a48063337c62b803101e902f672780db1cc602f2056cacd09ce127c25280ad09560a9205ecee91daa2b344d388730d6e043c05e414f88a6053a0faca4703df28d4484416790ce28d452f4089958a1f9404440ef833a0c6c03480ef02cd03365658d071a12086c066821512a2064a0e4ca75029906e6432849a83670024245414d9596391c1f9826e82573bf477f85a10f3e12cc0a6812a8347162c0d141b1879e0f6c2a241af959e00b41ee83d112d21512016cac30562038401641a388e222120b5c75310ce218a0a9c17f190632041ae85c502a61764784416985ee06920a8c1510271059617782e712860ec20a7c429084d052e334862282930bbc015414581d224ba0a0c83d12bd04ae0a78ad8824b320c640893f0dc204aa087ce6f1ce21c7c0d08979052e0e9a086c9030e6d041e3cf80f6820b091c727410198da2b0c62b87570392398c727824704e20e1207fce0b046d03d62de864e81db02bc2b18457122a2b8c0a4879e801b003456740d395860ac44db40d18542144a067c96f022d03366838d09043605ac10a8044817f240c04740a7840e080c1048205014d02f6353894f0d5a3b7435b8ef11e16099a055c6c71471006676a8e4f1cc6279401e8873043e1adc32e81a10e360e9c547817f1556171400c8832811f2a5c05f408d854609da045cf110b8901f678485be80e3155c3b4401d8b7e0072024c32d0e2500d65558b0307e900962e68104803b061c144400d803a2b0c06882b10e7e2b1401287af146a219c006858b0726) (ReplayFast.packedGroup 6 0x32410386c70f8e056c00285ba80af15d4148801315922b2c024804f00aa3c447238d6f1bee19946978169079a08a417b83810d12211c2968cf5011a241404e8acd1dd23a141108ed50d5a1eb443389a300d60ac46ff85fb1a8a098c31a84630f5e214c03d812b019e1acc55581a1151e0e9c43f805680b32b1466f80a10bde1fb44da8ed500021ab44b08c6d00622a3c43f8e4f044e269c09c89110e4a00f4116846306c201ec2de405782fe393c2e2822711b501560278ac900262b3c1148ac313462b1c03582b104c6117c07481eb00ae2b2c5618acf00261c8c074838b029e117c0278ac911f22b1c03582b1033a18c45668a97136e1d8c05880a300a9015e56285ef146a059c4a48911152e034424240558aae2b1c0748575033a1c8c18e843100d60ac411482310466098c186805d055e01a45288243039e071408489c5148e1414387817d13f61eac25984eb0f7a1f7429783a30989013e6b78ac900262b3c11486651a5e0bdc1c086891bee391c5638cf5011a241404e8dff02d20f34423852d0bf63514118823300923c445658e5b07e62b0c15889a310ce013c0248acb00262b3c561886713460fcc6b78ac90452199469782f707021a246fb8e47158e33d40468905013a396c0b483cd108e14b46ff85fb1a8a3c443d68ee9003e3a1406b8667151e2aac76a80f71dfa3bfc5068076809f2b1466f85ef0fda25ec4da85c9048e0bbc0508001159a3b544b081bf09223ba40278e8501ae03dc3338efd1dfe2a3c25a8256809f2b1c0098233037e08c44b0830d00d60ac4114804915961c8c18e805d14a210c4027805500ae01640c2829f09ea0a6406f808309e607fc3dd818280ef31b4067401f958e0674158863508c601ac1c1823104661c8c074831d029e18c4218817d019615442b083ef15e2007c17e82ff0d8e01740ff82a5010201dc26240d7959605ac1108e471c9e029c2128e5b14ca00f2068c1cb03e61f5c29e40cf98ae17242e681e719c102865648103158a1fb43b2812480d3239407281d30ae901265678acb159a01245628013164e08c4119832d0a9606f451a8ac90fda17bc23884f711d6155c1c189a304c62b1c28080cf10e201a41088ad102ce26d426e80d102ca08fc05080d681a32b1c1f583ef041a0342024c013046608c4593847100922b1a0b5ce5b07e61d5a0b0c7ad1505054e72d8176829b291c312401380262b3a0a5c62d0f0103b656182ad01d904ee31386e10d3504c62f880b6812317243d68d6f01222a3a096c7e7156503e63fa80f88223291c09640f9831e1be415340dd832a2222067c2b306d902960ce82b115f22acc33b4087856206fc13e406f88620a4427640378b7a00bc41c862480272b2401b80130276008c56340138b1a217c01b8087014a2b34549847100262a6c0374013810e004c5648ac7006e002c0528acd08e21d745498acb0c5a1f8406786030abe1522037cac9159626ac316875d152e01bc16b40cf890a0984508877e81572b1c3328cf5011a34bc69c40a5810e00dc0098ac910b62b3454d80a500162b1a052ca4710861d745388a9910be1f84089877f0842044456588110a8626843e881e51451021e01b8ac900462b1a01bc037159a2b2404384710b1617440388aca810f00dc56285ef15921fb44d1824703e901c656287ed0bde268c123862d150206da037c54912b6254c4204037959a00dc238858b0ba22b2c4d58ac90c5a15242af81ab10be2b1c5238ac3098609fc158816b01ce1fcc2fa8ab312160b4c03a878f103e1c3454c859b0b8206ec11e8aa0806f004c05580370e6e259c4dd8869122e25644ab8a47160a090c09881c113e500de56680a51dd20fcc038857b0b02396c00980ab18da2b0c7428f1115923b546b785d51c1637dc62b8665158e33d43d6819d011a25d40d283cd0d26033c0098e0b0baa35bc6fb8c570cca2b1c67a808d12ea06941e686930f5a2b340528a471dd20fcc1c180710af6160472d885f015631b45618e851e222b2476a862d01ce07bc67085c915aa083c3448a75087a1a9435680370ace02bc187819b13be11dc06e821312c215d43f985f5053a071c0cc85a9126e01bc44886090756021c13a40379daa37dc6a2896f1bfe045c06d89a7006e21cc76e86b70352068410c81cd02a60632067ce470a5a033c187819b08ee258412080f90ae9033e76a8e0b0baa37dc3328975034a0f343498e470a5a1a943568aff0d1229d4025814d0eae3bf42d089a7095e00dc2e68edd15aa033a07cc4571a5e0a2c3c685630391033e0678a64814b004c42f80ab1596039c7228e851e2235bc2ea8e0b1bee19945638cf50f5a02344ba81a5079a1a4c2968a4703de33842e48ad5041e1a2453a804b1dd2029469781f6814b3b5472d81d90d5a39145658df71bfe045c0fc407195862b3403885d108ee11e44b0828305622b1a038cacb10be2b3405580a515862b1c038819d05622aca055c58d158603a414182b1158d029e72d83f30615004e56480a701562b34009858d153502ae07e8023158d029e05589ab159218b40538ac50fda052c54081b6814f004c05580a701f2240c5798161158d03e600986191585029e0098867159a02942bd85810ace02ac563819d0556066c0b080f90a0e029c4e2824907be0bfc1a38961158505864df8346814b159c538839b0732)))) (q (q (ReplayFast.packedGroup 6 0x31b46fb80091c1635bc5648013159e08a43328d2f05ee0e043448a75006e103c6ff80db19c23ba45938ac3056203a40f5845d148e098c0178ed5159a067431689ab004e3c4442f803f001217547058d6f1bee315c3328013159e34bc0b483cd0d262b2411482f707021a2453a843d1cb6270c0ec83cb164e0ac407481eb135617ec6a28263022a048c43585bd127a193c547821913c621cc12781a1074e05fc2e28f090b6601844e58139016204ec343891080333914636803f001217547058d6f1bee315c3328013159e34bc0b483cd0d262b2411482f707021a2453a843d1cb6270c0ec8ed507962b342fd8d45164e0454091857f06ee006201fc485007e1e3c12a898111ad00fe42f8261145a28dc3358a470c5a26ac15381110db60014287806d138226cc2f888530eb601e201bc01f005f2b1c6368acf0012004c5938acb1dd2396c6b78ac90452199469782f707021a24723804b07e61d5c2ea8e0b1bee05a41e6869314ea10f435280271e2200bc08b8e4f014e109401b811f024214cc35981a1074e05fc2e28f091daa21ca01bc7ad1cb600242ea8e0b1ade37dc3328013159e34bc0b483cd0d262b2411482f707021a2453a843d15960fcc3528e4700961d5c76a83cb164e268c0138f1110be17ec6a28e63014e00f410f865d04322a3c5558cf5019d00be0098acf045235bc56480ab12dd009e5638ee91ade2b240098acf0452315c3328d2f05ee0e0434480090baa382c6fb8169079a1a4c53a843d04662b0c118802f003e103c07882631daa37fc08b80db079633846368acd09c211c431681ab1cb617ec6a28b27004e13842388d6f134e278c7428219072a1afc074817b151e2ae42ba84ff09f2193c14883a8804f21cc01b824f023e04843db85331e1200747828ef11dba009c6a2803a804f2a3c10c8e510352398c74283950d7e03a40bd8ab90c6215d427f84f9007e0a4472283f90cba009a01bc7ad1dd235bc5648013159e08a462b86651a5e0bdc1c08689001217547058df702d20f343498a75087a08cc5618231005e007c20780f11daa37fc08b80db079633845238c6d159a1384238885f1cb617ec6a28b2710e6093c01b8d6f1592004c567822918ae199469782f707021a2400485d51c1637dc0b483cd0d2629d421e8ac3005e007c20780f104c63b546ff811701b60f2c5668ee910e6093c3d68ce118da138431681ab1cb617ec6a28b27022a048c3dc857f0b7a193c54782191ca2398c0138cf5082d00de1308a13009e2a3c10c80491c8a0e0c0af803f006e3a140d48edd0f923bc400e821719ea0d7a024c00910be004c5678229003e103c08b8ce115922b342388ed50bf63514697823104662c9c6b78df718ae012472d865d1c9e398c42f81a9043e3a142bf86bf02f6052455640499dba1f24778801d1e0a085c2998041155a01241778e8500561afc0bd404f9a8a00ea013c2b1043e3b743e48ef1003a3c1410b85b30ce6081c74280e903d6009c0c540498baa382c67a80ea805f004c5678233158608c472d80090baa382c6b78df718ae19946978169079a1a4c564822905ee0e043448a75087a17ec6a28b271596391c1c183f300961a940b58c6d159a3b5423884e10216155c1e5815f15323ba40178acd09c22b3c2388a47134606ac42f8013164e2b2413185ef0fda28d40b385b703ae091c2d582ef010a127c0b886370c4e12143858a6f0f8e14e412188af01d221a2017cce1081e045c72780a710e6093c0178e85007e2b1a017cacb1dd23b5472d8a651dba1f24778801d1e0a170c77f8153005e03ea01fc4e103561afc074806f029e2b4431885f680772b1c67a8160806b15d456340318062001401a4009801200ec0388ac8801300ec0048671159200240118ac6801300240098229159d00260048ac900762b3c01f8ac711f2173c56185750bea090c258845a807f2b3c56680091d0a35bc5638c570cca33d4046897515fe1a2400989051bee37fc4f681a5079a211c57a8d2f164e2b242fd8d45007e3c443d6803b1cb603c47748ed50d5a2b0c636801f19c217245558a8f10fe077406d80bd134e00f40d483611c8a24fc1ae83f3020d007e56485ef0e2228d44b281b90ec900260098acf158e2c9c564803b0c5a26ac00488f915860ac407481eb1502116c12184b0801300ec5678acd00261c8c5638233164e067422c839515860ac4074806b003e1b1431a82810aea030c09980b5088e05f42268ab90ac20bd44b48477132e07140ea848b00122a34179403f958e14040ce8013159e08cc118832d159a1384568403b8076004c5938ace8043080410182070d8e1ffc010403b807e01245648ac7004603f40448acf00260674433866f134609cc12c8265045223e45668ac301a601ac22f800b0076145408980051076090c363814d03c6093412285f1114d00fe7238d6f1bee315c3328013159e34bc0b483cd159208a417b83810d12211c29685fb1a8a08c40248f111596098c5638cf5011a24146ff809d0442013c56182b100d6268c43388f900aa3a1402c8c6d15862b3c563805700262b2c567804f158608c4119805504522b342ab89a3137e03944b0838f12d20b940428ac7033a0ac40408acb04ea2a5c0358ac908c606bc10d83c7109624841db83b1012600fc05a8099012a025c0c4815d0896060c22489c5148e) (q (ReplayFast.packedGroup 6 0x1e66b78cf519c21724046866512ea2b1c56287ad00d21a24722801113be2b3469780c5105e09b443881a500aa2b2c31689db13ba1d9400484ef1daa2b3c0ce899d0a92157c5618aa9014a09fc7428e5b1dd21fcc02f80770f1e166c2f886ad02e2215436182030dba16cc0474011958e2b2c3168011159a01e456182b1158a2b3c5448009006625a403584ef033a2674231863501461ba4559827f0a9205b406c829100be157c02d86c30e1e17c404f80b706861b1c17e8317148e19fc4fd8741153201d44c6407990e22b1c56182b115962674316807912062a5c0178745017e07ac0f687ea80f300447428acb19ea315c67085c9011a19944ba8ac7158a1eb403481a51ade1a242038ac31a5e0314417853f00f2351401d85fb151e0204722826d1c1629840378ed50d5a02646368e5b1cc6040405dc9a7012e018e4a7827100c501e65668ac715862b14567819d1582294c0cd818101ca11dc22a4011959e2b1c562819d15960024008831b01de2b0c15880e900d61b945548a89136e08c418683a1159a2b14563896905f20b8c36381b280df01bc50e807880232b3c5638ac5033a2b2c0048a4710e22b0c15880e9033e2aa454481eb061a098c1cf899d0c5a002456684ef12d20b8c0088a05099221143128a0b0e52058c4c0878e80c72b143d68ce11ade34bc03140b9951e0262031ce5b11ce19742fd8062816b25944ce8765004225aa059cacb133a18b4487861507221fb43168761015a1c043db8794815b267433484fd0f5102ae3168597044a2a7c128878e8143398c05040a3846208cc37440299ce22b14737820b0dba1004014804704b502864a78095846a093c03d8095039902764f580999c16041204bced5046a093c03d83a7012b05fc0458ee90f25024e2ea812880cb1754032408f8d661d5c03d89a7074e21cc041817e802b0e341c28e010671004600880150b4d0236332808d158d022e785808a81133c240c340839e12022a040ce0113d901ee78881a080f31a8c0ec40778a5a0762038c43d0d4901be35186a680d32b54107406595d63942031c71d01fd01762c6814480b302cc564405787ea2b1a021ca330085012e0af8ace803f007c67a85cd1402012c5634055880e088a027c3150445012e09b8777027901262c6811c808b2b3401984ef00720a6a01fc0e9105a1bca01ecacd05da155c277803900660e3a01bc28b050d00d64d18a6c805f03a44df887114ed009e2c6810c804b1d94010c5e30e0d007e08d8ac6803b039405c4019958601840a840139a8a17ec1e94009958e004c564800b001200644218a471376135a00cc0131592008c56340139592004c00e826300322b143f688fd0c42009a00ccac900262b3c114801d00322c9c1318ac7003e23e4421870b152e291c11c82b9159a008456585570f8e0d3c4ef8243010a0abc40e830c8043217c316853514ee0aa40f5890d0ec9007e5648013159e08a4563801d0f6e00645938263159a210c3858a97148e08e416b82b9158618fc07481eb0f8e0d3c4fb89df048607c411582af0c86157c186812f1595007600e8ac50042006454b801e804312140b3401f803a006456488f90142245c00c8639022a00745628a3515921fb42f789a3137623e4050819102810076004801d090a217c3a28018803b007400c8903011d007609185bd15922b340048c5700262b3c5658e47003a3c4400f8acd10be2b0c0098263159e08a456487b9003218e45658557152e1eac313802f0fe618dc0cb80e9158e067438787190572268c4dd88f915020a74000883d061a03cc22e8065038a008420888e4803f3a146b782290cca34bc17b83810d12012c76a85d51c1637dc0b483cd0d2629d421e85fb1a8a2c9c5638cf50f5a023448281171c9e007c6368024803b00242ea8e0b1ade37dc62b866500262b3c6978169079a1a4c564822905ee0e043448a75087a2b2c723804b0442006431c87b9022a3b5442f85fb046208cc5938263006a3a143568ac318da08a46a28d2f164e35bc1318665158e33d43d6808d120a045c7278227134e0ac42e68aab151e08641168edd03f61f24127801d152e291c03187ab045e081c2d98ee90f8900d60d584e108e22b2c2ab86390f720af41c5806f0d7e2a5c29b89bb09b21c643d580c705722b1c38784f9108607f410286c7008a0bac1db80bb111500be0748034803f089c4d38221079608b401e401980262b241318019158a1fb400f88fd0c42009e090811f158a17bc51a87f7148e276c0ed401f80322b1451a885f15921fb42f78013159e268c1238167014203e42428ac3000226fc488830d158e0194158813880332b1c01780271e2200242ea8e0b1ade37dc3328013159e34bc0b483cd0d262b2411482f707021a2453a843d0bf635145938ed500323a1400f8ce1081e37fc08b80f101b61ab44d3803d0352086401d8a8e80332b3c0048013006e103c00c8013159e2b0c074857505222b2459382b103d60674140845d04c600bc566862d046208cc15f87b7121a05cc321855f02e217d429586fd0eca0a7440f8143026a02c437d8763139605540328969067e02b43554019822e37dc0048e0b1ade2b240098acf0452199469782f707021a2453a8037081e37fc06d8ce11dd22c9c56182b101d207ac22e8a4704c600bc0ce862d1356009c788885f0032) (ReplayFast.packedGroup 6 0x1c4356806b13b6118c43880331c8e212c0ef80cd02d600545258026806f2b342ab82ed006d00e611880a312c21254157899700e6090c2f8814b008e091a01bc3a909ca01fc01c8a8a803f315c67a808d003e167406240299272004a00dccf5011a004c00885fb1ade34bc00d8a6b0e4200a46a2401b9ade199467a808d12ea34bc3c68689009e004c4388e0b18da00441f98e5b0bf6161402d804313be276c5668ed50042351400d801100262b3428c85650aae00241768ed50096396c1f98c5719ea023433289751ade1e3402786891c16161402d8ac710e231b456185fb0926067404284ef006e01fc74286ad0072173402b8a8f009205ac0198040803700c4547804902d60f2c00d858d00663a14020401b80260044566855712ca276c3b28383158600244d0803f046208cc00d40439272004a020c0271c8e026201fc04902d6269c1f98e5b0e22025c723809c807324fc1ae80f5075100ce07380b4806333d462b8cdf0b9200c4563401b807e3a12009cacf15860024562801300222b34176801b0aae2b1c01680448027338413b8ac50bf635bc5638cf50f5a172469780431cb600441f9866519c209dc4ba81a5158a2b1c3d68cf50b9201a46b7868900aa382c2c2805b00122b0c0ce80371d0a0ac45668ee910e2291c1c185fb1a5e004c020859906ba16cc76a86ad0d6601ec0e6817f010621cc4d3816b009204a454787bf0076351401080af0ace051c20d816f0af201b424c40139a5e396c00883f318ae1994670827712ea06945628ac70f5a33d42e480691ade1a2402a8e0b0b0a016c0048ac3033a00dc7428acd1dd2155c27782ed18da0e14530804902d6269c2128ed5007221cc127807b039a05fc041808b1dfa3bfc3c98a0d096e253c1ba8e6300ca00cc009405b8baa01c2024ce0b14c2024a023c9a50325010e0628a6a806f0ac42c680e90de62be45448231105900a64388a470052273a019cee900122b142498567070608a40ce8acd14e20c3c2c0847712c200dc07686b300f607340bf80831daa21ca00bc42f002d00a60108acc804f3b541f98e5b014e0282010c9df159e08a41874017934a246a008c01112ca005c334866d0486038a00dc47707321dc200ccacf01ca03844b485490abe0e442cd80dd0c29005e565801112ca2674438802105a62624565899d00221c1c2f88acf158e2b0c1588acd00121634074839508ba005c016831b132e028c4b48771010d005e5658965133a0084169862d0fda1e3c4a38043148e21c44e7899313b6090c4e085c106ce02cc30e8059016229fc15389710ec620e42b8806d11da0302008cacf002216345658acd002e00645638ac3056219a43368243137e2b1400484ef033a2b2c035803308c600b442986e9056e003c0b689b905a61b0c47f82a5021e1d0200cc0271cb633d462b8ce10b9202343328975158e2b143d68069034a35bc3448407159e00445618d2f018a20bc29f8c6d0b1a3a147228acb1c1609b40808077134e109400c8e5b1c8a33d467085c9011a19944ba8ac7158a1eb403481a51ade1a242038acf00222c9c00b89bf158634bc062882f0a7e09b403b8acb1c1604042c68e85134e10940ce8037159a15ec2c080ed1dd21acc03d81cd02fe020c76a8872803335142fd80911daa026404a8e6300c5005e5668acf00222b2c561801908c62b140048033158e01ac15884ef033a26743168871004e141c01686e9002e003c0b6805b0d86027c15282fd05d201143ee851b0e4d00665668acf00221634742857b0b0235bc67a8ce10b9202343328975158e2b143d680690d122b2c4ce81a50c5a391402a802706a2396c76a85fb00522b2c5638acf00222b345618027133a1634438804911ea17ec76a89c11cb6199467a808d12ea069467085c9158a1eb40348d6f0d12015470582b1001213bc7428e45015e3ba400c826d00ee1ab46978101134e21cc35b807b039a05fc041865b003500a66a289e714d609b403b86ad00522b1400484ef033a39c410e892d016e17c4023805f0d9e1b72014c757134e02544a78d2f1cc600ec05c401b80de0024055801b005101be56780111596163463680271cb6315c3328cf5011a25d40d28ce10b922b1c56287ad00d235bc34480551d0a15ec2c08e4504da01dc3568757134e0254439894f0d6e398c03d8099039a05fc0418efd0b4212bc697838480332b1c67a85c90f5a02346b78a6b1a5e0312008cac5159a006403c8acf0012028c67a8c5719c21724046866512ea2b1c56287ad00d206946b78689080e00444ef8acd1a5e0314417853f001200641b58acb0c5a276c4ee87650bf613bc76a8acf033a267472282850a92154c2a78ac305622aa4544806b006609fc31a8e850dd205f40378ee90fe605b406a820b1a8a1e3c36183a9007616cc54780810152046435686b300f60e9c0bf808310e6269c3428a4b18da005203cc00900662b0a037c6f7159d0066438866519ea02344ba81a519c217245638ac50f5a01a46b7868900aa382c565801113be276c4ee87650bf62b3c7228d2f018a20bc136858500f208a46a2803b151e0264530806f158631b404782b1046608c45628009159a13bc0ce80e9105a0e540cf845d03d60c340a5881f05c6182c2f881350032128c152408f9d0a29dc76a8cf5158e39145658c571cb6398c0f083cb0175))) (q (ReplayFast.packedGroup 5 0x1fb4565899d0c5a1e3c40f8965002e0062003c357000d006e564896504c6002c2c584710012291c3f68acb133a18b44158059002e0bbc1718629061a0abc01040159592168c537801a8023155c1c18009000617a44e8848f05ce23140c9400f80162b1c56480230b16002456280110ac2159459f8acd08e2003c56182b11512009400a847e804b002c0048ac5003a124c176855708e2138c0da858b15a220ac0138205050a0a2c18685950d9e0b7402882a4801f002c5648ac70046162c0da8009158a138c56681a31ade199469782f719c209dc18a878d0d1200442b385fb1a8a1c84535853f1dd2396c5658e45133a18b4136807715860ac400e8a8900520c94191847f1d0a0c340b6800f025a09fc36186dd0fe61d5c3c789a71daa16cc21288730d6600ec5478089013200941d34029958a002c2c582b11512002400e862d133a11c427181b515a220ac171830d034e04b413f854903d2017c2af8130804f002c27c8009009a17da012ce6302fe253c4f7807c80232b245638ac50016002401181b50b162b34238801106520c8c186812d0a9a2b2c4ce862d00ea11ac1ff8ac304fe225c02f401180162b245638acd08e214640058009158a138c0da8ad10b1611c4565899d0c5a00ac1718011061a00745614011959611ac565801109b10086010862d133a1fb405682470476092c2f8806711c90086121861f0169006e39482a70c4e18da00bc99d12160094169401180ea160a005cac9002e2b3c00d8009001600443378ac300ba00d200dc011002e19c4565400b8022005c563800b1609005e0088023158d0046523801080271b9c09c4011802600444ed891710ee21d40048895124d00460098acf002223e400d8ac50042277c4b28765016a26ec566855700120bb41c180170a8a0f1c1db4021802623e400d8ac512ca26e44e7401f8466038413e401b80262b3c00880091586006c4ee8765003e017401a401f8026006c47c824313ba26e4582874502ae00244468392803700440098acf158623e400d886710862b1c0358009007a0174566819d09260ac454b82c30cda155c00482ed144226744d28053158e0b0c4f9866d0e1e288418881ff134a14140ac401b960a21c421a81c1143d005600484ef02da0e22009cacf002625943f68011158600241c1801b0052277c4ed813f159a1d9428c8ac7002a00b403582b1159a00e400440159a5e00240088ac30052277c0258acd0a3215942ab85490af600dc1c18ed5003601747428e5b1ade008462b866519ea02344ba83810d121b4c2fd8c6d002604fc1768ac7005a011466f85c9003e29ac29f836b07e635140188a8f0102) (q (ReplayFast.packedGroup 4 0x2b1a000c001159a21c40018a97000a00240058acd0006003c1948323061a001a007cacd158e000c00382330462003a002cac90012002c5628ab70fda00044dd8843148e058c47c800704c6004450980050485004600584710012137c00a8a8a801f002c004800308e20bb42ab8001070606c44c8801d1585001e00584710ba10016000884310da055c4124003959e002c004858b158e06d400182791599000e5618ac70562002c0da858b15922b2c31680011086000c3f68a47133a240c4dd80bf10e223743f5812700b2098c2618ab3131d000e5638ac3158a2b2c000800b0012007415881b50b1600bc33887531512120c186847f159a002c104800880032b3c005800915922b1c011858b036a003c3f68acd08e2137c4388a4715860ac400f801704c608c423f82db12ca13e427f801b156e0e0c2ab82ed105614640258a9907122a2c46780050aae0e0c00480030bd200444e88b63137a1d9417380010d2a0c344048012800b00544ed8765000a0b9c1f089a310a2274422088f5078a0b440308adc800b0024176855707062b240058ab709fe13e43f686370d3e1ef4394800514fa12e425e84bf013605e45578175088207440e18007004d005e5638ac900462b0c005858b159a003c3a98017001611c42e84017801606d42c5812d1592) (ReplayFast.packedGroup 0 0x2b24000800d158d000600580010b162b3a000cacf00162b3400480010346))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40408900800a000008040006000000000000040008000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40408900800a000008040006000000000000040008000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40408900800a000008040006000000000000040008000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 87, 102, 157, 158, 174, 183, 205, 207, 219, 228, 231, 235, 242, 250] 0x40408900800a000008040006000000000000040008000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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
    exact (j9.mp hpred)

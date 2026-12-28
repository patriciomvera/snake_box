import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc21742d855) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a626c49883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61d439863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb214424809) (leaf 0x18620c21803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d21a433829) (leaf 0x128820))) (.fork (.fork (leaf 0x102139) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14227c4c821) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ce39471863)) (.fork (leaf 0xf61cc3585b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee3cc5b8b3)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619c31823) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1121ef)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be36c6985b)) (.fork (leaf 0xfa1d42a835) (leaf 0x133836))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c457831) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635469893)) (.fork (leaf 0x10a16d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239c638a7)) (.fork (leaf 0x19623c45883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x104159) (leaf 0xb9d6c236)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x18e31461883)) (.fork (leaf 0xc217c2d84f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ae27c4b817) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61ac3182b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x20220430841) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb1d5c2b6)) (leaf 0x1722dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d232462889)) (.fork (leaf 0x1ce19c31847) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e634c59873)) (.fork (leaf 0x17e27c4d81f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x106a0b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762d4598a3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x5602c)) (.fork (leaf 0x1d22a452889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c728c9)) (.fork (leaf 0x14224447889) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xfa1742d81d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e2644b893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e61dc39833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2c45782f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61b435863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3545a875)) (.fork (leaf 0x14e29451883) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x17e2844f88f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee1cc33837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822c456831) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023e460881)) (.fork (leaf 0x1111a7) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ce31c53867)) (.fork (leaf 0x19a2b44680d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x11d88a)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842f859) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1722844c889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646b899)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b43582d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x112a23)) (.fork (leaf 0x1ca2b452825) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15224444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b63346588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023846e8d1)) (.fork (leaf 0x1021e43a859) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12f82e))) (.fork (.fork (leaf 0x109147) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2c45682d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1f23a472869)) (.fork (leaf 0x1a22c448889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xc658523e)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfa1742d855) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be35c698c7)) (.fork (leaf 0xee1cc31833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x19222424809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19a3144684d)) (.fork (leaf 0x10a169) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822844f821) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d639471863)) (.fork (leaf 0x10817b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee39c6b8c7)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1c61cc33863) (leaf 0x12589a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023c4748d1)) (.fork (leaf 0x14227c4d88f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf21dc39837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822c4568a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b635c69853)) (.fork (leaf 0xe21bc3384f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023fc60881)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19a2444688b) (leaf 0x125e44486))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xbcd722e2)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c631c61883)) (.fork (leaf 0x1be17c2d84f) (leaf 0x123816))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b22644b889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x107607262))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec3582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14624c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11a804)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e27c4781f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021e43b875) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235462895)) (.fork (leaf 0x1021c436851) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x6a054)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16224446889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc4581300)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x2023045f8bd)) (.fork (leaf 0xba1542681d) (leaf 0x122814))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16e27c4b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1e61ec39853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2bc5382f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c62cc51883) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e639c718a3)) (.fork (leaf 0x2022043e861) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1de3ac738e3)) (leaf 0x1ea2f45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a232463889)) (.fork (leaf 0xde1a433863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf61cc35863)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ba35469855)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x103145) (leaf 0x85)) (.fork (leaf 0x1722a453889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15e27c4788b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xc0d7a2f2)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca354628c3)) (.fork (leaf 0x10218428821) (leaf 0x124818))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1de3ac738af)) (.fork (leaf 0x17627c4d893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d439835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4578a9) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e4748b9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1922a444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb7d68236)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21a433849) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x109151) (leaf 0x1ee39c5b8a7)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61d439863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2f45688d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16625449883) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc7d8830e)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xc21742d81d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61dc39833) (leaf 0x130830))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1322240c809)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19a32c4684d)) (.fork (leaf 0x102169) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c22844f891) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d6394718c3)) (.fork (leaf 0x102a03) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1da394668c5)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ca35462845)) (.fork (leaf 0xe619c31843) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1be36c4d85b)) (.fork (leaf 0x102175) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xba15426845)) (.fork (leaf 0x1622bc48831) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc35867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d239c53867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125643484))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xbbd702de)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19631c61883)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422644b889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x14227c1081f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c234466891)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12a824))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14622c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb2d5e2ba)) (leaf 0x1ee2dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d234464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e27c4b88f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c237c6b89f)) (.fork (leaf 0x10a177) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214427849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x108a0f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x5b036)) (.fork (leaf 0x1d22c454889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c72869)) (.fork (leaf 0x1a224447889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xc357f2fc)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xc21742a81d) (leaf 0xced96242))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61ec39863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xba1540e815)) (.fork (leaf 0x1de2bc5388f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61b43584b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c629451883) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1d639c71863)) (.fork (leaf 0x2022043f861) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da3ac728e3)) (leaf 0x17a2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1181c7)) (.fork (leaf 0x107163) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x20238440861)) (.fork (leaf 0x1622b448831) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x20238460881)) (.fork (leaf 0x15229c52889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15e2444788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xbfd782ee)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842c851) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b22e44c889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21d439835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43582d) (leaf 0x12b826))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15226444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb6d66234)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023846c8a1)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x17e2dc578a7)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1d439853) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2b45288d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239454869)) (.fork (leaf 0x12e25449883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc758723e)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfa1742d84d) (leaf 0x121892))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee37c6b897)) (.fork (leaf 0xee1cc29833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb613425843) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc5382f) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba3344684d)) (.fork (leaf 0xf61b435863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x340380600a113826048020) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021fc3d877) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1b235c6a8d3)) (leaf 0x1722d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ae31c61847)) (.fork (leaf 0xe61ac31823) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4b88f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1dc39867) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622b454831) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc35867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x2023f478881)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de39c63867)) (.fork (leaf 0x19a2344580d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xbdd742e6)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1c632c61883)) (.fork (leaf 0xfe17c2781f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da3946686d)) (.fork (leaf 0x1722644a889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23646b859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xde19c17827)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1a233448851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x18628c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb4d62234)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d6334658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1021e43b839) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3646a855)) (.fork (leaf 0x1021c434831) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x79072)) (.fork (leaf 0x1622b45288d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16228448889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11f80e)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe618c29833) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x2022043c861) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb0d5a2b2)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1d232463889)) (.fork (leaf 0xde1a433827) (leaf 0x12689c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e638c69873)) (.fork (leaf 0x1be27c4d88f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x16e2d459893) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1aa34c62855)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x109145) (leaf 0x87)) (.fork (leaf 0x1622a452889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15e27c4780f) (leaf 0x13c848))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x11e80c)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca334648c5)) (.fork (leaf 0xe61ac33863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17627c4d88b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ea1d439835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622bc54831) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635469893)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc611421803) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13623445883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb8d6a236)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1da344668cb)) (.fork (leaf 0x1d21e434867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f899) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17a2ec5a8b3)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61ec3a873) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12620c09803)) (.fork (leaf 0x1da2f45682d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16625c49883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x120810)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc21742d84d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a62cc49883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61d439853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12222408809)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba3346584d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844f891) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba354668c5)) (leaf 0x17a2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ca33462845)) (.fork (leaf 0x1c61ac33863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be36c6585b)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x1338b6))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x20230440841)) (.fork (leaf 0x1e22c457891) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b635c698c3)) (.fork (leaf 0x10c16d) (leaf 0x12c828))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d239c63867)) (.fork (leaf 0x19626c45883) (leaf 0x125643274))) (.fork (.fork (leaf 0x109159) (leaf 0xba56d236)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19631461883)) (.fork (leaf 0xc217c2d81f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13225c4a889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61cc29833) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1a233464851)) (.fork (leaf 0x1d61ec35863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d2394718a5)) (.fork (leaf 0x12622c41803) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb255d2b8)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b234464889)) (.fork (leaf 0x1ce1dc33847) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be27c4d81f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x108177) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1da3345688d)) (.fork (leaf 0x1762d459893) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1de1bc2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x5702e)) (.fork (leaf 0x1722c454889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c728a9)) (.fork (leaf 0x16224447889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc357f23c)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ba1742d81d) (leaf 0xce595242))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf61cc31833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2bc5382f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16629451883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1d639c718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13783e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1d239c728e3)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x10d1c7)) (.fork (leaf 0x101163) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1be2844f88f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e22c456891) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2023c460881)) (.fork (leaf 0x1171a7) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13e2444788b) (leaf 0x128649276))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xbf57723a)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021842f821) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b22844c889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23646b859)) (.fork (leaf 0xf21d439855) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc56891) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1b43584d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19224444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb6565234)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d63346588b)) (.fork (leaf 0xe21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023846e8a1)) (.fork (leaf 0x1021e42c839) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3945a8a5)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61dc3a873) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2c45688d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1d239464869)) (.fork (leaf 0x340580a012223846010) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc6d8623e)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2ec5789f)) (.fork (leaf 0xba16c2a81d) (leaf 0x121812))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa25449815) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61dc39863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2c4578a7) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c22844f821) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1e6394718c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1da3ac668cb)) (leaf 0x1722d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe61ac31843) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023c4748b1)) (.fork (leaf 0x14227c4d81f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf21dc33837) (leaf 0x10d613266))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023f47c881)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de39c638a7)) (.fork (leaf 0x19a2b44688b) (leaf 0x126645274))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xbd5732e4)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xfe17c2d81f) (leaf 0x123896))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da394668ad)) (.fork (leaf 0x1422644a889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1c23646b899)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10760740c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x7e0dc17827)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1e234466851)) (.fork (leaf 0x1d61ac2582b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x18624c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb4561234)) (leaf 0x1ee2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b6334658c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1be27c4781f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021e43b859) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e62d459893) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021c434851) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x73066)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a472869)) (.fork (leaf 0x1a224446889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023045e8b9)) (.fork (leaf 0xfa1742a81d) (leaf 0x122894))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e61ec39833) (leaf 0x131832))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e63ac718c3)) (.fork (leaf 0x2022043e841) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ee3cc738e3)) (leaf 0x16a2944a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1b232463889)) (.fork (leaf 0xd219c31847) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e638c698b3)) (.fork (leaf 0x13e26c4b81f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023c440871)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1aa34c62895)) (.fork (leaf 0xde19c2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x105145) (leaf 0x7)) (.fork (leaf 0x1d22a453889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e23c4580f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xc157b2f4)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa334648c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x124898))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b627c4d893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b23544c859)) (.fork (leaf 0xea1cc2a835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1b42682d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3a473867)) (.fork (leaf 0x11e23445883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb8569236)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba344668cb)) (.fork (leaf 0xf21a433829) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1722dc5a8b3)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61d439833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11620c05803)) (.fork (leaf 0x17a2b44682d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1a625449883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc8589310)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xba16c2a84d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2644a893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1cc31853) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x15222414809)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3446688d)) (.fork (leaf 0x104169) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c48821) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d6394718a3)) (.fork (leaf 0x104a07) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3946a8c5)) (leaf 0x17a2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1ae324638c3)) (.fork (leaf 0xe619c31823) (leaf 0x12581a))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4d897) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21dc39867) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c457831) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c69893)) (.fork (leaf 0xe21bc3584f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e2bc53827) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de39c718c7)) (.fork (leaf 0x15a2444688b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xbc5712e0)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a631c61883)) (.fork (leaf 0xbe16c2781f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722644b889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x106e06262))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7a0d416825)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1c234466851)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10813f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x18622c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb355f2bc)) (leaf 0x16e2cc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e25c4781f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x10c177) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762d459833) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021c436869) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x6704e)) (.fork (leaf 0x1d22e454889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14224446889) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x118a2f)) (.fork (leaf 0xc21742681d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf61cc29833) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xea1541a815)) (.fork (leaf 0x15e29c4782f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde1ac3182b) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c629c51883) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e639c718c3)) (.fork (leaf 0x2022043f841) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3cc728e3)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19231c62889)) (.fork (leaf 0x10a163) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1be2844f81f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1dc33837) (leaf 0x134838))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee1cc33863)) (.fork (leaf 0x1e22c456831) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba35469895)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x102145) (leaf 0x5)) (.fork (leaf 0x1622a453889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15e27c4888f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xc05792f0)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842c821) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1d439855) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc56831) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae35469853)) (.fork (leaf 0xda1ac2682d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19226444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11b806)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1ec3985b) (leaf 0x114621440))) (.fork (.fork (leaf 0x104151) (leaf 0x1de39c578a7)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2b45282d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de3b47586b)) (.fork (leaf 0x13625449883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc758730c)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xba16c2681d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee35c63897)) (.fork (leaf 0x1e61dc39853) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622bc4782f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1da3344684d)) (.fork (leaf 0xda1ac3182b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x10e1a1) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1021fc3d83f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x101153) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ea2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce35c63847)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x17e2844f897) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1dc39837) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xba16c2a853)) (.fork (leaf 0x1822c456891) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635c69853)) (.fork (leaf 0xde1ac3384f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023e478881)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee39c53867)) (.fork (leaf 0x19a2b44888d) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x11d80a)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c634c61883)) (.fork (leaf 0x10aa13) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235c64859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc568a9) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21b43584d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13224444809) (leaf 0x139842))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb5563234)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d636c668cb)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021e43a869) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762dc59893) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021c428831) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x104147) (leaf 0x2102202402803004)) (.fork (leaf 0x1622b45282d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a228448889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1742681d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x105603262))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e63ac71863)) (.fork (leaf 0x20220438861) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb155b2b4)) (leaf 0x1ee2e45b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1b232462889)) (.fork (leaf 0xee1a433847) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e638c59873)) (.fork (leaf 0x13e26c4781f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba3546685d)) (.fork (leaf 0x104177) (leaf 0x110619430))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea35469855)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x10c145) (leaf 0x4e01c)) (.fork (leaf 0x1722a452889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x12223c46889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x11e88c)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619c31843) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf21d42a835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c457891) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e6354698c3)) (.fork (leaf 0x10616d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ee3a473867)) (.fork (leaf 0x19623445883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb956b236)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a23346588d)) (.fork (leaf 0x1d21a433849) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f899) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x115623444))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17e2ec5b8b3)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b235c69897)) (.fork (leaf 0xea1cc31853) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a625c49883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x120890)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24645c889128733079c1234397908229f44d4430f861e2ba21cac80b0fcd0d565738355168e0d421c9c86f140d0d561aa8ae687231dc457643858a522bb20e5c9110396245a1c1c15f08c90e0657186c10e410dfe425891086fb24645c48916838b0714571437b932e26641214379887a0dde2a88524868324841a0437592aa253c57c434b881e0fd41a1c38707120902187c30f11ee0d064928246867f154404f824e86772b8c3958b770e490cd6086810f04890cbe5488a830a590c9e45888b504850c5612c8b2f04a90c3e57488f303aa23da182c35b06c20912181cf611ee10ab61568dba86030ab46dc42ff855a36da17ec2ad1b690bee1568db285030a0466742f98502333217bc28119950bd61408cc885e70a046634287850e3302178c287197d0bbe1438cbc85db0a1c65d42e1850e32e2149c29319450b7e1498ca085bb0a4c64f42d985263272169c29319350b461588c42859b0ac462042cb856230fa164c2b118790b1e1518c2085530aa460842c58552303a155c2ab18050ace1558c00852f2fcc159829717c90afe1598be0828b2b5c0a240a595b6029202dcadb00b50af635d872885771cbc354870485731a0c3428af8856f20f44f089ac855b36bc0008db0854f22944548af88383070457142a594722b8c02b8ae68543266c4ce82428527325c1268c98850f32d465b8164850732945948ca68503330c1338cc481eb03d4636400b801631f4636828300160abc1588c7d050230cc6218c55001631fc62e8c668507311c5918c48850331b46148b1b1855002e15b8287056231141578c37055a309c1548c17054e0a0c14982a1054a0a040058f6f1eda2e9a005c00b17690a061408bc2854b0a945e642a185422f6a149c29317d50a0e1418bfa854f0a9c604428785620abc15182a90556316462d8c49188630cc61a8c2b1846304460182b9052e0a1c5f18be517be2f4c0938bd085732fcc32c8bee856f317463542b385662f3c1248bd085670a1c5e942b19872094461d42af85460ab461242a3855e0ac41518297050e2fd45fb8bef17c62f945ef8bd302262f42158c2ab18090abe1548c12855b0ab415582a7180d0ab61548c1485572ff40018bfe8553302c1258c0c854f0a0c1518bf885070a4c1418be885270a841498bd885430a941508bca854b0a941538f6d1ed62e92153c00b17650a961408bc085470a0c14b8be685070a4c1418bd685270a841498bc885430a841518f6b1ed22e8a151c00b17610a861408bbe852f0a0c1438bd485070a4c1418bc685270a4c14b8f691ece2e8214bc00b175d0a4e1408bbc850f0a0c5e2828705263d947b18b9c8527002c5d5428785022ee2141c283050e3d9c7b28b9e850f002c5d6428397760a0656d8bb680172b5c5d4400980122d84005427f80122d7c005427d80122d74005427380122d6c005426980122d54005400780122d0c0054005800a2c240034267800a2c1c0034251800a2c140034003800a2c0c003400180022c04001424d80022bfc001424b80022bf4001424980022bec001424795ba2b6457a424595b62b5c579424395b22b74578424195ae2b6c577423f80162b54004423b80162b4c004423180162b44004422d80162b34004420980162b240044207958a002a102cac3001507ce55b800a83e32acc00541ef9486002a0f3c867000d0786432800683bf218c00341db90c2001a0eac85f000d074642e80068397216c00341bf90b2001a0dec857000d06ee4168002834f209400141a59046000a0d1c6e5000d06863718006833f1b84003419d8dbe001a0ccc6dd000d065e36d8006832b1b5c00341938daa001a0c8c6990005063e34b800282f31a4c00141778d22000a0bac633000d05ce317800682e318b4003416f8c56001a0b6c629000d05ae312800682d3188c00341678c06000a0b1c5f9000505862fb8002829f17c4003414d8bde001a0a5c5ed000d05262f58006826f17a400341358bce001a099c5e5000d04c62f18006825f1784003412d8bbe001a095c5c1000504a62df8002824f16f400141138b76000a088c0070b720012082c0070b6e0012081c0070b6a001207fc0070b66001207cc0070b62001207bc0070b5e001206ec0030b5a000206dc0030b56000206cc0030b520002060c0030b4e000205fc0030b4a000205ec0030b46000205dc0090b3e002a05cc0090b3a002a05bc56f001102d627480088167139c00440b186060012057c2ff000902b617d800481530be400240a785ea0012051c2f30009028615f800081330af4000409585760002049c2b7000102461568008811b05e4002408b82ee0012041c175000902060b8800480ff05b4002407d82d6001203dc133000101e6098800080ef04bc000407381820012038c0bf000901be05e800480db02ec002406b816e0012034c0b30009019e058800480cb02bc002406381060002030c0810001017e03e8000809301e4000404780e20012022c06f0009010e0358004808301a4002403b80ce0012016c065000900ae0318004805301840024027805a0002012c02b0001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xb1616282f7019632b417742c599a2335a15fc2bf05ea0bb416c8caa857f334466a42b3859212a425a82c505660afc27245b1807e2b7a09cc24d030e056409c45af95d229f428b45ad8496181c30245ab8496182c302449d95c61cbc24e40858496022404244fb901613ea062c24b018a027c04243c3849a0f0a229c24b08a5116e22d8aec801300245634593953a2a8c1c142bb85762b821bcc37915d914b639e81e919063204340850b02362b7a0d9c4d3001210942bf8592814b017c31080a483632b840d88b27036514a6576852d16a614a2061c251018516a63928ae28b4f1cac57145a58a5a2bb2292c52515d914be2978aec800f001c40f45a38e522b8a2d0c70715c1167e00088308b1709cc526427f84fe162a2cec0ed15bd166e12886368b3323e4574459791ea2ba2160c0010581165647b8ae88b23000c2f9458f84d225da2c6c24d027110ee134843a8b13099c374458784960212073c0e715bd03c60788ade81d303a456f40eb81d62b7a077c0ef15bd00be124802e838f071c571417b84ce05ea278c27309e1070e0e18ae2836f06dc5704075800601d20d6c1ad15c1160e126869a856b001c15a434f869e2b9a2b9c70315c115c63828ae08adf1bfc570456d84fe2b021abc35715cd0d361a68ae68ad7299c576456994d62bb22b3c009158d15965318aec8ac729b4576455f94d22bb22aeca6515d9149e2938aec8a6f092c30242dd8012164a165cae10e6a289438142ab9456118c4d4403f807e174457040cb85ba032c6458c8d1906320462e8adf022a31b46388c610556311c0688c4881970b2c636853715be317463082ab188e032c62443ef9ce60fbc73a41af835e2b8206ac31906420902069c0d501a609022adc41312a60fda2a9c7550681152e68287371a0d0af6571872f05791506571833b032a1ccc123453f947214f65058b8b140513962728bf085970b2c63a44c389863cd229dc4c31e6514de1658c76896b12d460e44a9895230b2299ca31141514ae574884112be23ca290c72315c514767878f1109b9146e26c84c915ed145e57484130a27210447d43639c420d8c71145119aae1f146ac450f9ce6249c73a450d95c6202c2eb872a8a171d140f68247000a0912284cd951022364a283cd651ace355c6ac8d4b1682350a282c3f3163e0ff227ec80b0fc513ee32087e289af135c57344f782be11b2279c3430a6107260e48ae289df248c48f8af889db22cc45b837786ee2bb2275cadf01e22c3407644e984ba095a273c4d5030212b21d7c87306a7172c44942cd8c3e19ba163c3af15d90ac657186c508290abe0a18418854704d40a6889085271774143c35315cd0a0e12485c48287050c3588ae0850322f445c824281eb38841b98e2280170a0c2738281050e0aa46598293059a0b1c00582a3055e0ac46498c81192a311c62e80f5188e320460c80d715bd03d66108c3501ea31246418647185503d66218c311882315c63380f518f10b1e1638c5118ba3192166cc5d059a319c63d800b1929139e6688cda850733bc67684e719ba0a0c66f44e7855232bc17882f905bf334466c42a985be139c1658c7b05520b3463444e799220b2c63a8c6d191e320c5928c8085970aa462e8c6485570a5c62642a9852e0b1c62942978596139c27482a90556139414b44e9896a307a273c4a9185d139657384e517de17745f644e595c62fbc02c8bec89c736840038da289bf37740028dde899b2b9c6f5831f1bd9132e751896d1d4913167838a2d1e09130e79884631e5d12e67a8827f1ea50b467ac80091eb50b361638c5705a212a41578c32858f0b3425c84b5058d12e62548c30896b306456f8097183512ae5738dd11b9e0baa254cc290c4230aa24fc83f11f5127635d8726893307440de89a6892f25744ad8af8892b0e0412144939dd211dc7754175935a2e1c4d7416d82da05d4338448f91e22ba20cacae3082a0654392448d95da298c5c78a6a891714ac5764489901619ba243c985130e090a241c70115c111e6029834c88e700144f9848288c72a0429e8aec88c307d40fb824088b729f44bd8a6c851b1ff41468ae088b312bc2598af6836b2b840c08ae10282073c0da445784be05041154455866a091401c80f288a707dc042445184be07d409e822a889f1134225824088872b9c4b683568873228c4568246886f2ba447b8b8711f105ae339816b0cdd01f603e808d08d510d64798ae88867093c12a807d08630984122442b85221f92214cee913ca3baa211c9391276091a20ecae9048e181c1a088f8883728644368a04883308945898228882b1c84571440b8ea61d3c57c44098ea21d5c57c403180622b7a203c86b048510063948b650e4d0fbe49a892f048d0f86436899b14090f6e59581c687ab264c4c8824286a30d4457343d39a1634821e8cd5704ca35621e7c91b16d224521e4c8fb15d10f1e48d8b6b12310f0e352869a87833c641398f1a877f091c41d88fa877b391472d43bb9d5e09a475843b39e760eca1dcc34112290ede57384d506a10ed646288cf07e509f613e8f44876709f47a143b193be277457c43af8a5e2cf429243ad8cea2d9433b43ab95ce133c1a943a98d56091a1d3c7310e6a2be213ecf3f04fa3d021d2c77b0ef2090a1d1c8cd1196090a1d0c175048d0e7e37f8ae0873b2a5454d8af88737) (ReplayFast.packedGroup 6 0x1c867008e148e3f34143a68d068e3b3ba44fa8eea8083167402080e883af34140eb8d068e370d041e7837d10921c6630a82468d3f0a8434f471788d22d1c2364713924a185448b47119d963b7216acae9108a2b5c16a46ed8dda2b8a387cd050e8a341a386c96b12ca2be2385cd4b0e0f34b469a46fb93361bea211ce73084639d2382c11d04891c0e50f8a048e030f240b984348dff260c37ec84114321b2a37dc8350b3d1be618e831704811bde04e80c28deb341439e8d068de736f44218dbe8de3000412046ef9d2e189c74c46ed8d8a28e415881310b451bae35689e3134d1ba66418c810dcf046c09082448dcb160c121469f84861a7c2c145879cd639fa043c0870b0d1b8e02a863a85d30ba416046e18ade04dc2b846df96de120a36ececf1dc23bc236dc4270a091b6630784cb04fa173416f83b305f10536099814d0ce11b5e3e0824687f30fe45a483f48dab34d46a546d3912a2e0c44b46d18d5e269a367c1e712310e8630f891703960e8433a46cd8b96090a365c9a9033e26c22e4c5c905051b2633c8b690ce50efe50c88410293224c0a4889a861f2ba418783410c1a0efa363ca1912f21ac235ec61b0a6d1ade42086af05551ac630886648d472ba4547852a8d3b1fd43f6469b819a033c120469984a62cac12a4697819a033c31846958506090a0f8c6ad13ea269a092c1f115f1048e092812315ed1a4e0c182408d232be41d88a2313591a3e37686f313511a362e582828d0b090423086688893267c57684488d0704fc335c15b0b1919a609f866782fa1632332c9b1135e20f4356824683b726bc0ed89a88cc325f44bf82428cbf20dc2cf465d8086011407746518482118409c461193c2278c12343db8c2216b20e2cae307b60712326ca1b141d18ae18880cf0c55191e14a829b15ed18fe40187f30fcd18ee01980cf02fe00ba31bc2030402090231ac8110fc518ce0ac858c8c63111c2228240835b06b459881ae8c5f073c0e982448c5b2bb453e89830ab918ae01a8189005d18a631c85368c4f257c574432386460c9412046259316263412142f58fea1faa16cc5b70bca358c2de82ad1aea0b6426685eb1a9e0bd470185bf0bde35942718e2d0b860ef46bc8e411caa0bb417b8e051c3238bc7218e570bee39b42fd8e7f0bfa3a3c30083010c1e3b0c13e8ecf05e23b841688ef10766132c2e646239d923b7a30ecec91db50bfe75f8e9b05fd184e73b8e888ba3393c73445c59c9e398a2e1ce271c7917061648e108b7f37f470844e39bfa385a17ac4e305e9133627184cc8b7b35746b845bb9aba35da2dcc50b1a8d16de6988d468b6b34c46a644c5898a3482169c2d319f916ce6718cfc89570b4c67b42fb99c633da177c2ef0b8638a2177c2c90b82384a164c4ab05920bbc17d8dc4895712ac6ff42c98b0a0b242df8d888b0b15842de8d728ac315142dd8d5e8a8b142c2dc8d488a17142c2db8d328a1713142da8d22898b0bcc2d98d0c85e70b4c1798cf885a70b841698ce489731cf40f4850a885f202c31e87e2815710bc05542db8ac20b6a0a3c561028d12162c2854485af161424242bf8b0a0b5a14bc29718e20afc2628c8885c30a5c17084b918e5130e2e284c287830f042e8460f8b8a1742305cee71ded18167728ef68c073b9c77a46019dca3bd22ffcec51da917f67628ed28bf73a4c25445f99cde3a122fbce711d0517d67378e828be7391472e45f19c8e396a2f7ce1d1c6517b670f8e348bd70bf470442ad9afa0ab22f4cd7f0559179e6aa8d688bcb354c6b445e39aaa35aa2f0cd291a79002e0058d188bbf002c68b42978bbe0a5c62745df9896318a168cf4905a10be67a382d085e33d247a642df9e8e3d32065c0cb1a010b160658cfe8017032c0058d0285530b1467340cb8bbe0b7c17c82f101960aa465845df858a33aa2eac2c519d10b467a582d084fb3cf413e44c39e5a130a2e8cf2b098514ee794853a8b9b3c9c29d43c19e060f022e2cf010781139677f84e489973bf427244b59df612d2254cea109510c0674f830087773a741dd84cb1d510eee1dd8eb48b87383c2e0c4ab1bf50bf66e682fc85ef372c17b42f59b920bd226fcdc705e913366e182ee89570bec26684df1b8212ac6e944df89be3782266c4cd1bdd0ab66c882ac85db363c17642d99b1a0b62284cd8b05b1138e6c382c885f716fc17d84e31b0a14246cb44e389c636922dfcd6f0b7b356c2ddcd450b7334bc2dbcd1f0b6b34242d9ccf505e70b4c67042e1990e0afa169c4c50b660bcc1708ca9190a0b4a2d9ccd119a5131663784b99896317a159cbdf05650c0e5ee82b285a30c0c16884b91ead0b461688f5e86070c0c26284b91ea913161688f5c87830f0478b84c51e190f061e08f2089cb139478a84c51e1513961e08f1e896b12d478984c51e1112d61e08f1c895312a42658eac89530eec75c43018602132c755430187763ada17fc2ff09963a9a17fc3bb1d650bf617e82ff0956376a17fc4df1bd10bf62668df685ef0bdc17e84ab1bb10bf626f8de685ef13346fa42f585ea0bdc2558dd685ef137c6f242f5899a37ca177c2ef05ea12ac6ea42f589be378a177c4cd1be10ab615682ef0a12367a177c4e31b590bb618082ed0a123672176c4e31b550b6617f82d90a12366a16cc4e31b510b2617e82c90a123662164c4e31b4d))) (q (ReplayFast.packedGroup 6 0x12a625485fe8a1312a42fe44df8a12137a162c2c51a251bce0658d148bff1f342ff43bb8f9a3b4217ec3bb1cee3a3217bc2f70de60bf4705485f85ee381a3e7c2f71c090eee1dd87ce86033a4418044dd89ba2b9a148c29115bd167e06d859e8ebf22cc3af4815947a20520efc13b03bd1d0655085590f89031e06387408f6f061c3db46fb90da1bea411c7630c1218a2341c17d0d0513de2a884f68a87118c2a143198632221a028c05110bd124e7748eeb0926208a335c4410cd516562ca8ae8859f210c56b82ce8b6713342d9487590ee21d4121489f90822864449489d86362b9a44dcaa10abd22663b2855c912b2bb42278526911f29f45764887887e1caa442ce8f060122061938243034e246a43fcae31472065243ec8b50c360df243cc98314fa158a435c8b31542245a434c8b315d9219e35385828fff2a342b6475f95061d7c3ff43ff884e0ffa432c5b10add03460688ade90c7121c50248618baa17f242fc0c702fe1cda42ec2f3098a0f4c0eb8cf08eaf0cd42ce45dd8a1e2ba20c6cec70319016602c85dd15c5063672a8e6d1cfe3a3c3ab4147828e0632032c06500d2089a42dcadf011e13aa42cce7b108b1f3c74583ba8eaf0c043e68ecf0eae1f3c1dd88451d15215e42987e290ab008400c8431013a1a62039c9eb1dd501b60368073044d01ae035806f044d1c9e39987268aa73414683871f0aa5214e3b7876d048521460d182468def008400f801908621bda3cfc021003e1ba456f47579d8e3b2c771860b0c1e09f43ab83b30b9a1e7c265484f95f22a242b6428d851a21363f38b7f0fc9211673d8e5f1ccd184e71083711c45167e24388390b3d0dc61b88ae685ff184c17f483b900a1faa41bc8851bf1101e438840690631abc50d89a8863f0c7c573482f9a9635820b0cadf18ba058236ec7cd0db906e601b81d30371205640a80088def0cd437b443184be10c2416cadf007a0a2407340a988ca02a4236482b8d5626a2414cae30e5e1ae42d14827946628f4277482595da15440fc852888b72a7422d482388fa2bda20bc41715ed20867478ee10602207e3e68ece903b2b840c181ae9037057438b481989a211b2335c1870cd5205e0a189a690131dc43ffcaa114dd1ff602b83b6812f025c56f41af95c212dc0d747f98e8e000c12247ef93562dc44d841af807a06ba3f0c84b0b3d1f7612b8b1904a51f6e09f828904451f6614882228faf00e412247d5853207023b3c97b153a29ba3aec80505e91bbe56f87f50ff22b8401b80ea83bf05440c1858c8293226c0a481df048d07b6074806b01d507a66828d0703d207b412240818446020411346d9827a05442c642eb95c21abc50d856e80b3016457342e185d62b9a0b0c29705c2058463643958c820e5228ec51d1dc6182c3cf86d885531d746798ae315c2337c0eb82a919f6343a2fdc51d0db1130e28e84c28bab1bbc2fd42ff8ece1bbc17f44b58a3a12d21ddc6ef077513363ae85d485931bcc26642b38eba1bcc15982c91c2d137e37984de8ac31d7415985611aed0bde37982f68bd71bcc2f542c58eba0b123e9c75d05510b4e159875d05a5032e3ae80ca8b830acc3ae86f30b8116e63ae82b30b7115163ae82b30a890bbe159875d0de60bbc71e44ab85661d7425545858eba0acc2c247d185661d742b08d70898b1d7415984c485e71d7415982f285c31d7415982e0852f1d74159829685b31d9c379851d0dde0b62285c75d0566142c6a645e180161782307c51d0c1d0f0628e83c089cb147427244cb8a3a132a2ffc7670bfd17f63b385fc86031bbc18044a98dde3a5425447cf8ece3b023e6c7671d851f2e0ae858c8f9310bc40582430c721f8a3e3cadf081e01023e2c15f04ad1ee657482430f7220d421a47c387a235923dec78f08762bda2cac597170616523dcc8bf1182090a3dbc4d102b607022d0cae10b422dc4241403595be103c01a80e88f6b204440281f906290c4e6ab827b1ab10c36186831304811ece5768771154215923d8c61712291ebe0a186af04551e9608c811708b11e8e3b888070fc51e864bd8611135d1e7e7788ef308523b6476e479b9dd21d1c775479385661d7417983d3098a152c679478f86ba0d7c57b478d860a0b941ab478b812e10d2077cadf01d62c4c07745c78ba6171c14147899dd626847748eeb13461d1c0a585728f0f023c130822a8f0b1f9c3f5863d07491e0e7068ae71c5e38c43c0c3630efb38546fc8e008eef09f42e683b30ead1d4e1fe83f9062e1a6a2efc8391351002e3ae85df0eee33c43b9875300151dde162800a8ee7075c66e47679d76112475e475d994a050c653451d8a3a2b9a159c2b315bd1d5e7a782d08ea70aa4065475180ce01942ce474f899e12b23a6c5d90d191d2e21c83548e9300cc07441d58a96337a025c4cf08c900c60258031005d06f60ea81bd12311d1e4fa89f3048d058664181151901049e0b0812704851d060298737806600ba367c675025e19ba332c1d10d9d07861238665107a078444d46b389a212b21cfcae114561abc1cf469f84861acc34f472b85ce0b0233fc67f0cfa2be2394cae30e5e1ae42d3436986d20912298c5510a610aee570872f0d520aec5b185a0810f026c04347278e5e091a392c16f02d219c2391cd0503ca341a181c54b19e60bea14bcc5d052d0ace181803f0565) (q (ReplayFast.packedGroup 6 0x3ba447f8eea851715dc206828a94cf18c4412416182c20bea532c4871415298e68789929407281c5ca8a028bff2bb44c185fe94c304fc3e544b98972341a52ece2b132d296e133868094ab0bec1e94a5383fa07fc1204a51852a0ad24a7c03f007a224a112c225164e089a29dc3d31a6d12d61e985b6876712d429d83b28b87253c2e14a4f9c063852526ce67149738ac4cb8e52949321044954a479a0a341c0f482510e7929167338858948735d426f4a4187a634dc6a5405b80b2016a145c28b04fd16162c282c8947f210453e870094773ba40c88eea946b133c5734705822e1c124ebc8411432275a513c61506f9289640887e2883f0a3c20f827e944720d42e246a392a621bc4a64173881e286454786a30a2e18244968172942f231c5044a138486284630d8822941b231c49687e09413202c27e8b7d0fcd27e64208a19151e26a2177c5c105de170c4f0c3631bf1276e353892c8a9315244ecc5350b49275e35689b2906b16fc2e147e1906a1f824eac9250b2922665768a831131274e04e824493971afc2c149c192da25a42824541857a2b8c12385d70a81212642483ce937b210424747b1924a1ec24d5c9790c9926961238611033205d24cdccf113362b8a4d1c5d70829268635f88e4933712ac4cd499f89ca1dda4cec61b00d909b6136824491eb22cc47a499b87a607543c9456792d6159a4a8c83f12a11cf639e8745048d266609f88d092cf15642a8856284ef355c13b8d5892c704fc2c6412f825e052c2d4496184a2091a498c8b310961bea42ec61f155201b22e6c5cd0765058649881608be3258c4b385f08f272584498885c831b259c0c6451d92ce1472379c96112621e4a2fdc9670bf5170e4b185c28567258449886f30565158649889610ac117ce4b185f2877b258c1de42d392620b4a2e0c93112c217022dcc93112c216e22a2c93112c21512255c9310955161649889610b091f4649889610fa11316498896109890bce49882f2852f24c414b42d992ce258c16c43d392c20f4a285c9611262142a2f0c9610bc1002e4b0800b1a5234fa13ec96704f90ece4b383b2932f258c720499592c2349a4c9c9611a491efe4b18e428a5f2bb42978b3f0a4d1b5e3df86d685df25844b189311c1a0bba3bbc96707821dda0c8c8ff04a21d1a0bcc179032226a24c4c14313562e5440b4981943628124beca7d15d125de47f846690ef1a9c43b4975848e25ce2e985c88b7716ec26f497180b210524b7ca191306281248ec463108226c20a8c841123904ee0a8813b0b19259e79b85591e71258e5748e37116e38e23fecd510a0d09ee3fe8ae684ef09ec13b824492c3346c0fd8d1c8f87350c6a787c282cf059c0b1859691d33b7473d88e892b3103c49b495790161e124aac81f1dc125464f089b08d270614349494f8b7e25262de82c8928f00e419c49438b8a0bfa4a0c9e10fdd24fe69683d11a6a20ba49ec2890f0d24ee6418c810d161a2457c4939884e03241fb4937884e03241fd43f387160fca49acae709aa0c6c1a6425988620962499c1611263311c0688c4890a334dc6a58850925f1f3c70c492d90da21cc121492b943226c2494c7610ec6090a138c30504e21e3a48ecae912a60f2248dc0970b2d244e0a189a8886f05c421b490d830e06241a1490b884210141fb4909830a060c1a1490395da10f4412490189be35846ba408381060912474c8451d95137e37984de85931bcc16442ed8de60bb22f4c6f30bd10ab637982ac8b831bcc2e042ef8de60bba16cc6f305b11b7640585a888e3057c23845f19c02386c47485ed1c8617c472b85f51cd6218473f8601110a1b742fd48e99c361e0a472c98710cd1c1e6b285070a221c1a0b9c17311d223940a448ff88fe120412248fd945a05d247dcd050eaa341a428c3d11ac11fe624087f88dc31b84428857082d324940b4891884ff14e413f48f9924a05a448b48f790261b143dd40f59c42388c07a836891eb29f43b344d78b4e168c02c84d7069923ce3f987fb15f123c600282468ff311fc3fc40f3811e03ca453c04b099e01fe03f846e8c2f0d04453861706f91bde04786f6910f176444348d7817e036435286bf11ad23be131825d15ed23b600b8011068523ae12f81570fb91fc65738357161e0a1a3b5c7f110021faa3b4c7690ed6090a473ce210872388a46fcae709b6015c1a648dd95be043442d4417883e105a46dc4db07051bce6c182911b01032e37980cb11b233ea065c0cb1a2523666828d0719e62ce467848d78c4a1b9246ac6af1082234e4d38b9313511a063408687048d23460fa84410f950b8e17182c091972b843fa82ea870715441c140c7830a031a464c9ab170a26ba463c6390c7a090a234cae700ae109c1a640c393060e94537406d92222e34489406b8026003c318855102ba11a2032c06b00da01940614045805601140e148c59cd63b8473f8885103d230e66f85b315c2343c68881d719e20bea45ecae10e5e1aac2b848bb92d222e64b683f6915b0b841a648ab854a0702453c341048e212448d48a38b8e18422edc5db06a1221e5718813056117fe53e85fe8bcf201c3f145e38bce178c6ab8d591a9e350c5a0487794fe26a2103c95311762532092c207024907ce4d481f313591f362318a7d104917fe576855d1702158a2fec6390c7a0a822eac5d50bfd) (ReplayFast.packedGroup 6 0x1b844d34935830e0902315c69b07f109ee02a862a816b24d413d8093016a276416745238a4622cc3ce49ab93062022291c9ab0a3e0c6c26a890d143e140c29183870712210c53e8983106226a43f78143055e04e432882610d36092401888ff09ee24c455b49ab83f2160418d8505084210944598843087a15440af853108c614d429c89aa93b312f416d84be9357260c495880909d22bdc23b8819153a24c44dd80c310e626aa4eac69b069526863b287f50fc9266649689aa932b157c5cd855c8fcb1f945b687ea85db358417646ad90e62a420bbc1771351149e07c86ad0a4d23a649988e881d700f420780ea929f38bc2f9493f9292144413648e98b66298a443c88715c5224e4208892835f2b8414481ae9193253c078448f8c1a123a43dc0f504a2239a3a1c61f122d1cae1a0874309dd0c5e18b872a8a5b156c0a442d198da14b213ec27d05a11e763208ab28f07177417f473b951e1b5a39cc4b70e71137e2dd8a8b09bd1ce601e8a9e8daf18344ea41498e0205241e4467d924a181c2ca43019cf60c02305ca2113ba26c22fdcae310162ab22f8c85f1c3106c601b81b087ff19f41234203951a239a062c20301890ac657188050bb20ac2069c0d307fd067e51684b7136226a40cf81488b83060c4cc4439887222422d5c6a71191161612186610d4e26a2035ca3500d5149e3ac86d70f390be62318a7d0a4d0b7e16f82f88a3b1d6440287ec8a0f068c4d344c98b5603a222ecc830d02320221ac7390e762be2160cb570a4d06ee14b82fa831b38bc44e41679022093a0b1c34306ed01ae57384dd0a7a280c4c3892d1422337c3e980cb0016136c6788cfb031a317449982fb0ed234ec2f18adf09ba2b8c5018e5f10de3a1c29e89791db2261c496831f130a11242648b4709b229ac7928ae11082143c77c8d2d1a6a3544283806b09ba280c29e8987125a26143b785e680d7350c3e681f9127e20941388ec705da14e472482f70d4206ec48582c11ada1f2409f806b1486058c0b3893d10be10d449288830ff237e42f841bb99be1f4c06584db19e233ec49982fb0ed234ec69a8d510a0e002c2f182ed05ee392441285391d8e07e413883d10aa2350c70684c909b23c9457088ef0a3606ec1e985b70b76217c70c85ed0f060ef444e85f51cd6218473f8885103e3b8428e860b1ca617ec7788ee908ba1f7463685851ada380c2e08e15132d17c677585f08d6b00f420780e88d43320c0918c808937151c4ec4393930e1db435086b50b05063624d818c80eb3b1c30e404d809a01d216ccd2d1a6a16d453941eb9cda39fa0ddcd0503d6341a0c6c1bb1bf20632136cd2d0a8a25241e8418d89ba14f44c2898715ce136c5718a1709ba35b466f87d30196002c62e89330b66280c57384db19e20bec3b48d3b0bc60bc45718e0d0a7a25e476c8a1907263a1c4c3892d063e26142248adf14d63c945a988410a1e3be46968d351aa2141c53487cf1c3217b40c68a030a7a261c49689850ede179a0c6cd4307a21f3449f8d4b1c92290c76383bd1c021e0c70a889d0bee21843e48163086a14ac43d89371c4631b452e852d031a09b416c41bb9082286426e853d140e11240dd898710e6220c5328ae709b62b8c3e4816311d10cfe101833e91d31f3421a48d796ce16623e8c925123109c62a385350a5109be138826f0f1d10ce010809d08650cfe14c833e831b3c940c644b9897234123dfc8e91dd91dd677487f91dd51cf6682873d1a0d16a62eb85a88a3b3c9428e87d11d951cae1c3872a8bd303743ba88d685ef17a417b42ad855a0bda2f5c5e90bd50bc615685ea84fb09f417842df84fa0b7a2f9c7bf0be5264e3df8e58913b1efc72b42c5858a2652065c0cb13290bb66bd82ec8ed334444c942d98bc20b621fec95312da257c44e83fc8d3f1da434f40ed852203b248ec1f514c122fe51f8ae88a93152457646dd945a24722cfc6dd15c512ee060859e851712ec14546738eb6268207ec059102203f433941df8882077a3dbc7b715c51bee45f86fa8d871db44bf86c3078505160a1814487ab0f5455847538f321e5c2ca434783fe022411142c1819a033c58f869b0df20d0c16083470ea52b2604480c4958f1a9c55a4a479906320452386e8958b050c55a4ac388c614aa560c8070fd1163e452858e957739fc72f8e6a8fa32aec422417f82fe05f412042c98fa20b224acc309081e256432acb531271193e32a880f0c9e13bc1be4abf849e01a412b4abd900a1d643f14aa39ac216ea428caa310a12aee73d8ab99cbe399a55bc3a511e9158612380050861137e2b084de956b286442089a8956725a435142e985d201b2558c92d0fc2090a557c3d30b692ab62ec841485530aa44c948c39186264a555c7eb16da1f924cbce2d132d2a8e5458d60953f103c19c4a9993060e5a136ccdf15c23ba477589f308fe1204374826c8a5b0f4c2968d0694b7320c6408a5b0dd12a4e3ac85e7918e179a411c61910452a461ea853c951b099c07a4a8b8a22350a296ccdf0a5a2b822dec5bd0591291e0028680836f06dc0a189a884db291c177426b9aae3564135826c950f0eec77045bd896a16f2540c30915cd29ee66f8ae115c633cc0eb8a5494ef00cc56f4a7581a21f8a539c3d11ac129ae26e89830a7914b61e987930a5a3412274c29509d129a66bc82ec881b)))) (q (q (ReplayFast.packedGroup 6 0x1f1a04ccaed14fa22cc316887913061de43bd8a9515361fbc1b889eb06e9025625984af08b20d6447780b7055e269a031c5c7147d012615f8333065a0ca4198815f015a2bb4459884309aa09ec02485790afe268403184490132128422087b308c2287c120869b072e29f4125808902861aac35287ef0ac6259c5468207152a2a6c27481b90126102c04a83fb080e017c441824f10221e1432f82e106ad02564b6842107ae0d6422984670c420b8448c409392ba0b3a031ca2b015a2bb453e80490afe15e415f827b065222cc26a8063012613540568aed11660afc13d804914fa018c2bf8579108610840518771130611da049c4f10ef21dec3b88207012a03340b3809306ad025651580ad15da29f426a80af06660cb4194884307f602540b3808900be2a3413c898b0f0a20441a88a03062909e64b384770d3210c408f827889e32bb4459862c88ef057c3f789670e2e13a41acc47d08ee2bda0b3c65102862a62051caed116618b2031caed03f611842af80930b25012615f80ad15da09ec199832d06520cc40af88b31086135446b81670892026422082410d3621f41fc83f714fa017c0318049084a1fbc3d989670d3213a413180e9051e2bdc23b846709e2028c32e843082cf02b446b82bf04f60ccc1968331143e1acc0c380ad15da057c459884309aa29f431688790bfe260c4b389a903f61de42c9814305c2024c32886fb0d36022446383f9151a1f9c02f8166857f0afc2518358840f19044b482068817247c1a085cf0815101e42183c88373057c144893d08ae06e412288ff0146119a103c407040d116e4228a4d1cf50d6605684d51456210c1d742d595da22cc22d40af815e028c43a42bf857e2b7a167ca790ad90afe05688d7015a2bb4459884309aa0b3c02b8299087224e421380c906b2025416a82bf071e0e3404f810b066a099c45142cf943e02b457688b30aae11243d98099108613541cb8a7d0c5a21e435586a5125607ec3bd8559153a2a5454d892d141e057c22081ef09d221f434d852d12da10941678149057e257c4ad8497071e0fe44798803071a017c02487850d321bec13182e1121e02d4233847703222bdc147804086a721c41a948d795da22cc3ce48a392be2bb44598a7d1456145c45f874b151521f6210890b0a0a025434d487990f22bb22abc4d5143e02b442183af95da29f445989830c5a24ac2b187790ef6164c54a8a9b125a0b8432f864d074a231c0f783af0c7e125a0d9c557053606ca43ac15f08d514b64218505012a1a6c29647558fde277c34846818eca23d2337c30f0682235a327c38b09ee0f541248343040204e2323c327142516c63ac88070fd906260c489348b1f1fd43f54279865a0ccc077427584f209d41224523887a126a277c1fd0d0512fe15a877314c5102e205848280e701cc77441ff83fe021225ec54d0a8e116221cc31b0db5107635589e313590dc643a894c815b02b456f42db884a0fda15bc43d0b4a206429c80b30979071642985e6829b0ebc24340b58b9e053436786d3034e231a056c43d13aa28ac0fc85810636148c26a82db0a4607e44ea8a2b108602b440888031016203c05a8389070e0e2c486897903b2118c5478a85151214a42aa82b7135a1a444f189dd12b6259448f871b0c9e163a05aca2b03f2160417c897912562ad430581c513be1a941938497075d02b60fc858113aa210c0568389070e0e2c4868979016a25b40b587cc816b28a42c0831b015a0e241c3897909aa2434256838b0a4607e44ea8843016a118c54785290aaa1c4c09580d901b621f431c861b11c624441708469146a107205ac31b12f213542568a2b10862ad441581430d4a194412480550c762ac443e86390c360d0436784271272104405a42db91b613dc481837902be024c29c8389121a0b3c25682db016612fc25e86e30d090ade26a8143055e194411a8055038107664bc8a2b1256182c4ef84970792247c27788f30ad9071630587ef13be125c51583c9123e13bc479856c80cb023c032416b863628ac55a882b028604e4328869b00aa00bc2ad83b70b621c0421c412b863625e4486838b145613540b58249019e015431d802f156216c43528573056e1c9c09589a482d725e41c58387071228ac1a18651049a050c1ea892d135a18f4451412b8eaa0712056c97913aa28ac514858103f20be4291852f0a720c6c2828421084e25b4163854f0aaa152442184d5135225043f7882b0d4a2a444588327118e172c51a82510c2a05ac036866f0cea04ac34086d3015a0b8414340ad815a0dc41b9843115ee191c122828503b128d651a861095231c6c51a80db01822ac251ac8c70d9e186c121892d0b8d2756514831b04f628d42c08099089a275251ac5810636135451a890d066212b251ac5810a4607e41bc4a29915e1e72348c69114521a4454489a88d1b176c346441d924228ac42186dd135a0abc355841d04be098400186cf146a0912337c05900ae19ba546c29101d12a2e1a08a738b9e2242535ca8f0b0929961708286947f1d1c51f4a618aa2057c1274a3f91c60d0435589a68f8b15443e2482f9a6a20bc521441f896e139a181c4b3083d0ad62d98a6306061da20ecc1d905690b3640382cc86b3028c0568358946b028c05687f094431c4c3fc4a03809e10c2291c52315bd276608181110d56) (q (ReplayFast.packedGroup 6 0x24b44cc85c7136a1c6a057c58101a218f42468661049a0532048c581145621042318a7d05f214a448683430aaa12b4126892d12f20f54195841d029a172c14185c70682016453283ce80c7160400484d5017628ac420830304f6103c024831714a6018c15b8091030e056c3358a110c3612b40a18337059e13dc2a881b30f9a13a440b80af012a11f4107890304320854073409180920c5c26a8581145621043e680910b020344246824d0cd6231c0a189851569024615b824d030e056c33584ad0286205c496832b156a121c2e58283040e01642ec85db10320244210842506b10b3e31c88070ede10ac53a84c8856f160434d848c840f0cac26a85cb050601642ec85db0122108425e416b8d9e0e8205dc1f90b020e2c459837880132b7c0b5800915da29f445982bf040e1dec15b855c801302ec251800883df0b94233409b81361a6205dc0090afe15e40b58aed14fa22cc13c82d51456210416780bb009e01544c1823c81770b3c004816b15da07bc4af857f0af2260c5768a7d116609e4515884109aa22644d485630aba050c2c981fb02720b9c34d83fb06aa0b5426a8aed14fa22cc2b1859305ce21040f380b90176057c4b380a90aba07ec51589a906d6076411e82af001a0e342a18485071d0b3e004857f0af205ac5768a7d116609e416a8841084202ca0f7c16b15da22cc53e8841001215fc2bc827905aa28ac0f7816b15da22cc53e8841001215fc2bc82d504f2108405941ef83de013c02a823d056f260c576426995da157c3f188110e8108f60af8aed09aa26a42b1855d12ce079c0a1859303f602a4202813905ce10c434d82410d32084602f83fa83df2bb453e88b304f20b5442083b71306057c51587ef12ce079c40c836d06d629cc0c841e7847a11da0ecc43106d623ba0b5c581001104ae31781cc816b031c1204009801202ae457879c80c722bc3ce40099082002457682d514fa22cc13c81b300c6015c21380c91272242c20881e70165018e515800915da29f4459827905aa06cc0af82bf108204ac224843f08821fbc415855d0ac6259c34d81fb0ef613a44858063152a2a6c22080a10d3611244598a7d10821354496864d03de05ac4ad849711e6200c3c286fb05c22414487846712360d64147855b145625b41e280b5015505ae5158841029104ae515884109aa0eba059caed14fa18b44c181fb08ed024e3fd8092815701040c8406395da29f445982bf14562104024831900c6112422082cf10561a6c3bd83f9082624b40a440639456210426a83ae801310f40318009084e10e406483f3121a25e4420842707120e1c0fc816b0f990026031897900c62104055838b01660534095863f14fa2a740ec880f12d628dc004412b81560e2c4868389070e07e4420812b12da05ac3e6412b80c6135405580b3121a12b409541f38ede1f8a0a6c639141904ae420890305561b740a189e5138626fc4ce864e816724341c58a2b108203641d486a502561fec3f9817503e6249430a89dd0e1a0df2055c063108228ac20e81f90a0a0be44b6894113521fbc35280ab116622c445a8327058e231c2aa8999125a26dc2e3871900d902ae515884103f20be44d486a5083a02ac47a8a9d12621dec1d2871b118e24b42e340ab83f228ac42082f913521a9420e82c70aaa2a44407880303b1029634d83f480c7135421e8063036613dc0fc855102be029421c80c912721f74486890b082212b405988ee814b10f403187cd09e6012418b8841130607e42a8815f09d210f426a84f7036628ac481827106f214e44868389095a26144c380b3118e2bdc134890b019e1944342898904220adc4f589f10f8a1a6426088110c4202ac3f380a511e600644b586cf0321018e279843d09aa236c27b81f905c213b45008987130a28ac42088c70bce1dbc3d58853029a0f3c3d8806289e7012421e83171456210426a863314fa0e5c45987ef02861abc40481b311b613dc0fc855102720b94240869b121611dc29c828f0a6213cc33b80648c67012421e8317087a28ac42084d50f9a06cc48184f703f226a43f785390d6e0de40a1890d071218cc328869b0062242c47f8359050a1e1a33bc90d006119c638f88fb048d15c63fa86af0ae1197e35589e302e915862b082ae84eb1a44542875484df09d4137465d85c2110a2a7c54f085a0b720f3c40f0826112453e8a2b108216bc45f87ef1056079c123874b14e518ee49982b48bff320c3448c808adb10c402f86988aaf1ccc2b942cf88920c6c282896d08722bb44598a7d0ad6110418c869b07f2103c20985af120e28ac420882b0682173c151889102660b3a296c0df021513c655487b088d30b8423444a186822124123432d951e0cb2246c31b04f60d2a229c8391061102e1728244880f0b8423743a9870e093434d824d0d4a0d0c02a863b10ca00ba1bac611135e25441d442e98a0a0d2c4b682e90d35071e37089ae8123056c3db8091038d012618d8048866728ac3578396865b28ac46a423d83f61572032c43100ca091211ac235047a08a218aca9d09190b3e33b8b6d0ce10afe51586a5131a0e5a13ccaed0ee2226a0eec431023e23ba024c04915bd02b60ee8244809302b416a8048849f013c1a8420f8f4a047c47f41b9895e249449387f90f4a1ef2057ca1b130626a2051c0850d32194410784310416) (ReplayFast.packedGroup 6 0x912262c009083e2b821eac3d5048d0dce04b897d123613141b9406780ce1a62160caed0582122a279c2910fcd073614c80570399137e0c086b2839324cc0e444c98de61e4c57044c595d203dc08183411166165a260c10502061172162c2430bb21a52131c2c51a0a032c3e98cdf19ba2cdc6834211881e098a0b9c17315d1026e00a809a83cf08440f344bf8cde2ba201ac03515bd0a0e26282828673131419c44bd93b22b82259c1110a4d12be4578ab289370344560448d951e275a15bc31b056d12262918aec81d703ac56f441f8616107a242c6b515bd11f6188873888ef126c576446d8cfa2ba2232c6d715d1118639d8ae884e309c4576445f91621f820a8c15115d1116622382010f951106576856917221572190ca6d15d9024e5178092810b25b4042431d863a1b8a0fbc1f71591031e19080c6862f111418b443b916a28421b4c369059d0ad615a88c28873007400c80ac8857008c00f80ac883b00fc074441393060daa01dc35700760d320d6c1ad15c107ce0f98aec880b2a145448af886cb210415541c993360d92041c1c9005a020a1baca1b06e90f9e4ca8aec87b722842c543d79dda3c8c4cf41cf88de2cbc235417b84be073c0bd43d58d561e821e2c5d90c7a12221dbc18115c10ebe01f80ee875301641a643a1915e1e721ccc1f909d108a60fc88ef045100b60e4802d03810e3e3f38b7d0fc50ba61748a06871b2cc40e1427984f22bb201ac69b006a09021bdc98313010b3e16788c284f309e45cb87b286e720ac1cc89b086e318c41b6c2e511b50dae50c8a0486d3298c2a588c286cb33c45718ae119ba152c52a407f80fe11921acc9170cba245219ec55110350b8e16182e286730a0c52143199cfa21120f2c1e503850c561b288ee8103025c04041b18362091212dc15f0532096a05ac0d5016906de51681b686071d9412186250d4e1b9205cc0b915d90ba65cc8a0485b31d6c4e542cf899a2b8c6798cfb097d0b2669a87c31aa21c1a15bc31f12dd0a0e49984cd19f6298c69b850b10a2079a13dc441087e1a6a137ca2d072d09a6265877683a7286c50241b795c2074c01b81b684c7257c0a4423d87b6091a04dc4610862026a108c54509bd083e6a182c8841718e43f1420788262b7a0f4c9690e8502b66828d0703d22b842a58ae30e4602b20f9c7710ac9079e49984cd19f6298c17d83d305b234b42a283d10b7507761708464837324b425d82428367139403ac0751ddd06262e785a082cf1a4c25b84ac80130c6c004411f9456224a05cc551070902ce5768a7d0c4a1572055caed06f60c52053c5810871028e1b9836881330c9c1ea409586a2029c1a6408585c20d32031c8390d1d017e41f89408013002425180a280932b7c14486b48013012403180a300be0f9c18c83f10c8213545768a7d11662b7c004827b040e026202fc06305aa2bb4459815f09aa079c05980851456018c17382e509aa2bb453e88b304f22b7c004827b040e028c2bc81b3081e012422f805f00c62bb453e88b304f2135456f800904f6081c0af80b308be13a45158841014615e40d9809500120cdc19584af00c62bb453e88b304f2135416a8adf04f6081c0af80b308be13a40428a2b10820b9c17282e1014615e40d9840f015602e4257827b081e249c0dc843b102e077409c86510d321a6c10840ab879e246c05580b915be034431e863901de189410787ee815702ac26a820715da047c0ee8189047902ae07780e7019a19440a1820b03120e5a04ac3590da2025202fc167019a0fec02f8699086202ac4a341e788da156443c408580c62bb415f8a2b10820b5417382e505c2135453e88b304f22b7c004827b040e028c2bc81b3081e057c024896d08420f741eb833d03ce262c46381f314562104170815f15da22cc53e845f09d20d644d388170d5e194404a80850672188401c806d086206220f9c46d0ab22444310808502cd062652b8268816713540318aed1166164c43c40a38166018c57688b30f3902665768a7d116609e431f896905aa057c31688790ef21dec2ac859306e2206405480a305c2026431088e1073502ce0318aed14fa22cc13c82d502be2b7c004804909aa103c13d81b301661124220843f12ce09bc230869b048213a4485805f0d320984131825f08b20c1419c8039108210c40f987ee81672b7c004840f00c62bb4459827b09aa286c141806315da29f4459827915be002421080b30842286c26a8aed14fa22cc16a8adf04f6081c0d9840f02be21e44c185590b2613a440c80a905ce062404480cd0f8e15b41fa428387ee033443c89830b260b9c3288143072d02ce0d9828f15da22cc16a8841016509be18c862a8313062432884ad028612cc1ac8174840f2bb40fd84610abe0b9c2c941f391fe07ba0c3ca1b12f2197a0a6c3bd0be9018e0318ade817715d418140af8d4a25fc4d440ab86b60d841374091900e07ca031c43d14562104004827b0b0201240318091049602f406d861b156e02ac0578063012202f406d8ab703f2118c2948550815f02bc4bc89a902861942057c017070e0ba42aa82c6812302ac03184d50b0202ec004827b03f202440578187001202ec03180af09aa09ec2c081f901220e1c282896d0299061e15b824d030e12b40a683d5125a0cac4b6868c829b28ac4208979083a26a43f786a507aa))) (q (ReplayFast.packedGroup 6 0xb662e582d88b1309942c446739a860f4432dcd4b05d90a5e14b8a630ed223640dd464b8fe233ec3b4874319be06ea315cae119ba152c474462995c2232c41886198b96121a2f9c3d30a76337c2a5875b19b917b62f0873a80d321cc03442d38fe20b4a2e3ce31113916de71889928b6b38c42f945b390be17b2291c85f1c3513ee3e785ec84c7098c69c44f384c634ea005c2630015032e0658d3889bf032c69d44cd8196002a264c4c90b69117e26485b687a7132469b4385926616ca1b5c93309990a5e14b85b281bb2b8c05f80dd01b228e424a4369945618aa17dc1030b8d00b60168ae2858b1c8c5764283918e0b1204dc0190135079e14181e6854b28e415242f58f1a2ba2168c31b06d50b3e0c18754856b0e1457642578c321dbc314421b83ea148a0d7c0d109e503ae436845e816724cc26680cb1ada0ad41688c5d126613340598aed01d60b3c461836910161fd417a83950ec61d840d788c3096e16041888a1f125a1b8c26f41af943e24b45738a0705d21b8c4ac84dd06da13dc636855102be0b4c3fa87e50ec61d843ac81fb0dd2296c046848104ae286c3578811071e18f44638487106626b2075cd6d1266133406584fb0eb203ac3fa87e481d724cc26680cb1ada13ec3ac82d101d610bc17d8807035e086c1c780d100910bee55e8673143218e417d42b595c233743fa82b509f61d643f242fb925a218a168cc5d126613340658ae319e233ec1b487c11ada13ec156875914d21d743f48cdf05f60f4c1688ae30eb21d745708ae905122af4068864b0cb623743bb84b8878f248442383c6897f173c4468889097d18ae357861110822a3c4d945c78e4e1aa438444fb8f82202216ccae10fea18aa059c9a1016603aa080c2a919e6098c3f4893314f503ae679826305521f046b682ad14d2171c3f440b3934202cc49988c281670b6466f87d3019635b43e082ad14d220043f480b301a220141c740b395c20a243b28ae9085e1e5c4598311104602cc3b284fa8167103c07581010a2a02ca3cbcae1051231744998cdf05a20bec67881af0436121216cccdf0fa6032c3b28d6d1266230c3e082ad14d2200440287eb0f321e5c3ca8abd0eca10bc2fe863905b224b43dc888b14091cee2f1873a90130ab44008a688e771cec15648019a761f0a3f8c29709991fa669d8d370ff91f8621e84de8fb3350c1e886ce8fab187c55488f68f83002c69d85e28d17098c696800b1a72178a1dbc009076d197614887e4841f1514107451f99061a2c640442d8c4e1672152c2a509ba2b8c0e18b310cb9001e400800685bb25b44a2840f06220fda14fc29f085a0b7228cc1fd0fb5083e49f820e8a2b0fec28c83f687eb145428f83f48f7b23cc55547b18f622b8a3dbc31106951ec651c83808f4b040c07b86168a67285429947a1937226ca3cec31d04811e4e0a180970f221f621c6cae309b6057c11f829900ae0e323c6ca8f137915fe57688b315420c8216dc31b0afe0b6a3c2c5d910161b223bbc60d0f8224942cd47459dd23bac4f9847f1a0a341c21c855f14762b843a2875b83ae2b8a0d1c199034605d20a4c6cb02911c1e4678aec8b7f265c70685be847f2b8c02b84db0e0d08ee421887684630b9c46d420995be02240244007847e08ec11882090e6223cc0034755889a258a2b7cae11456172c2b7474b81a21f8a0e0c38d03811a267068ae70bda17bc4f087ce86d70c7c1b5436786ce0c520e6cae7084e1a22079c10d01e5066e0cd81cc8e872b8c678854b0dfd1cee1648a688e731fd453b8ae08917081c1fc438589162d641c247238c6e0dda2c1c76d0b0507260e485b68e3328e4507403b80760912277c44709dd17b62f68e0d1c311c3649982fa8cfb057c33e470795c6057c3ea46db863e21bc36d8ae68dff33ec53146f3881e0292371c449140a10f2370c8b312cd149e57483c912be149a36bc98f0a7d1b4640387e88d9f353c6b246c793d227bc57c46bd890e074a35bc32b1bf11ad653e86fe8d6724b44b7455f91f6157a2b4c7710ad11a5650d8a0a8d2329f4524468f92f21844123883d1255020e1a08a27048d01a64b986c6805b057c01687c514c201a4041423592c604fc11a468995ce0b9c46f467d8cfa2b8a342c10501fe1b1a33ec4db038119a609080e682c7058c576452382b219a2127cae7060a136c127852289c30c14172828687ff089c115846315890b7627082dc876325444d886cb0762200c36783ff0ce919de49684128cdf2b9c70680f50bdd19ae4378a1905d1159e552880f146e159a0aac15515d9197626e88aa8ca3233435e464f8ab22a842d2464d820a03fc0888aa909410c9621e8324873f2b843fa839e81472b9c12280a30c7f0b94221463385c201fa315c6af0add171e4998a7a8b7723fc4954593900a215a185c02100462b9c185830505ca133c3f8411f8b96047a2c7c9791061162e57185d70e660cea2bcc8b315d1117e4c8845e8adb201c2b6457583f210622b6c7590b1d159630f8969100e190433a455f8e3e2584056455d86120b6a2aac3f712da2172150c1fb0eca0dda0aac9830541020e0418155048906be5708181035d0c9625b830b0e9d0a8653f8440831f0a845764051864a01420bbc18f02ed150e22683428a6326ec76c41db8d5e286c0ed45278b2e025c07442538c42187c12945238f1a) (q (ReplayFast.packedGroup 6 0x286426d8a8f023e081c1df81a5089213dc27681f10421047e574815500a22b9c1d0843b011a0c7419f83f9116e0e241a1863102fe093419e845911b6050c170811e834b1b2c0f0417d8ebe217a089cae70276044c1d08ae88277014418e8155011a18dc0af8551019a034434b869b06e205fc50482ed027609141c78129902220ca089cae9001e0144573840f061205540898b5307f610ec094815982aa11244c2898711b6231c50b8349071e20444244129943227e44ed8a0482272ba40aa8051061210ec18e840f07ee0fe41a5811312da22dc126817d067a116446d814305c2172c08fca8f1432210449681b9013e07c431e89748227111422381da818b0ef42fb408d888a08c2028c00f00a22b844658a1b0fea0ba40948aab125206943bf858e80a3055457384db15c2286c1b787f5018a15440af808d089226144c384f706da07e450b88c700a21f9a046c00f15d22a3c57088cb14361abc3fa81d30252023455540c58ada2b82046c929107226a2028c811157e1f140468245009e0792016c207081e047a007c00f0b020552007c155087a01445748a8f087621040078a190dd625e407581130ace161431e88730b9201a41a0860d0c2a118417a88b712b625741fe83b0801f2ba4420843b018a06042688a1915ce1ddc0aa838309ee08c41b682e1001e1d944c186090df621dc3e4802d02b22892007c1550c6e13b4089884108762a3c4388461049a003c49681b9102e18f42e4874682b318f4463862510ed034e18e85b8818b2ba4570884108762a3c3fa86af0ade28ac24389a8813f20fc4f989a680a3055423a8051053203240ac844b089a150c227809f018a1294573842700ae14b4069415995d2210454780c902b22b9c50c88d301d61a9c21d83a1118e026419f806882b311ec574847500a2060426887e115ce073409586370c120564438447b86362b9a23acae915c20024573433f924a183423082f5116e122a100c47b08ea1ba2095c057053204ac0af833e82570dc42dc815f0aa2136c0be8201025516e63188231048100b633e802d00aa18da176c04f109220441c742698fa613342f285eb070a3834573870d0a76352c1768689125e0ef42fa88610c0209a47788ee1103e221473f8e6b031a203c3098aa30d4216e242bc493022e1dd223dc6e908f61a822c6c0730ed20ae42c6434f869e252238fcee91dd61c742408a46891f1c7c47d848e8837261420d475f817e0304549475580e61da457c4453890e114a340cd5904ca355a333c023004203d207cc0f701f2239a314c1050222239a2e9c019003603d22d0c6250afd044e089815595da1d940aa448f91e202b2089c11303f104ce547871d0f360d04247412d826604b4448458d9dd23bac039879b13e219fa0edc40f0686076a2b8c5d719e5156e2158a46826304c409685a082c70c7c2ad41138ae22ba44208a8f14322b7c55a8a4910621b2c0a186a715c2058c223869715ce0c741a183a108760fe4245892d0225058e0af84ed08c2199c573815f0aa20c740b186810e2e236c3a382e10df6174a2b8c5510892260c2928ae909da11844c3898512f2210456f857115ce0e1c1c4817f151e057c2a8831d0e2e0d0c2c689890e8e174e2e986468c13260c3af457190822a3c50c8ae10fea215c25e8629068218242b84113881e05cc089889e865f0cbc2a8412b957e04aa031c48700c5076e3aa80a4838f2b8450d86af03b6071a381cae119ba1c7c381428185021a8a43ecaaf0fd11b8e2df8e52833733ec371415982b2066c2c648758eca2bb2400cd4310010dd64bc83748ce714ec339487195da10f42c081628227044c19344e78636139a433ce4b0319219652e85b690c72104535485f9432121c502485d8be2203a0e1ce010385215e098812d0905200629d880090a314ec557465b9a6a196a424c15f09b60702423ca2305fd070e29181c2908b35b43f44833900e2afa417c97f10cd20ae5338aec8e8310c43a04433803210ca11fcae3076e08fa40dc8b314dd143657187330a19206628789428b7b350c1e885bc8e131c24765480f831a1e042e3480987a220ba400cd4b0fd30f4448047239a5a1c8a2a3c54d0a8e2bda0c4cae1145622f43938189048d1f462c584a08f9f190450447c195be13ac078842d007e224a3dcc021003e006414887f500ca2b7a1f4c3e91d0d019e03780668f331e7c056479795c21c9c12385cf0ae50aee57087f5057504e610383f6801f003c31b813889c7380c271478d94b21f92235c46716ae11aa3bbc009063a2b8212cc9d304b11da677489f11dd50e8e57683a304f103d607a8ae687eb1a5c1fa4763870a1d0c66f4107820e0d323aec54b0e0706ec25a464b8ef61de4496896e8abf33c4325434f8abe12d20e1c5c71c1a3852021c28716920d3a014c0430052070a37cc2890e062b8200bc2e1097500565738017002a1be40e6475b937e25da1c2c38514c61da446c870c83830704571475586122b9a39dc7590eb91cae2c086948e472abc48083d08e1321142ee8e7a8dc7298c3b982968d5312d43b9845e887f10fc173804a839f133c0e745cb8c2a1f422b8cae9151e165a21ac923086a1caa16ccae114560b621dccaed0a4a2ba41c583b886df15c457041d983b20dbc218431594d21a220ecc31503b111e626f87c281ab2b9c06a84790481) (ReplayFast.packedGroup 6 0x39240e182fb077a111217dce4903861c847248ae90b0e0bec1fe84228dbf2b842e787330dbe155a37ac1bb0ec5155e2ab8ae0823f14ec08f842b0de900ee058803a8deb1bd4523475f898212e2246c9790919155e2e785568e33083c38c42bd95c628e415e47038e1a14ea2adc55f19e22b8c5708cdd0a9606ec52041c98956072225acc6d19ba06ec38181c998da12d42ad81c88c3b24b430e462982f609121a7c6670c521d7c1a7400b8eee002a3bfc4f300151dde22384f28ee7066c279476390a21fa23afc6670ba609da3adcae31472221a3a3ccf104d9130e2c385070a1e130a35fc8850d7d0d161dd823104fa3b1c1a245e39432178a17acd4307a20bd2371cec7018a1b8a35fc4a90d7d0ece2c38e67110a21641d946e390c21d1a32ac861110a14b2200c40115c516d6432833f0b6a218472586010a1e1952271c4e30dc50d161b383448b7f143c2df47478b0e22141e9452d92aa0ec413586a70a590af624e8b6505790f4e763842907a51cfe17f82ef0b89074e1a0873f03a51c8e7068a4e8e33216427186e31ccd0ece4aa87111dda0eca384c74505dd0ece30284cb076516d64328a4b08f6141c22244c39c96292a1d9c3b3098609f21e1c4870785139677684e488f7397c2da43c390a60f0a1e9c60107a50b7e291818d0b0e22142548a4f1496399c42c8a870c0a08c423d82de888b218444284448dd7255435346bf950e1814118827d08f707d423d84ca8cab161c11888850caa09f20eacd2d03a911164aa83b10d521a9c222465592aa0d1635381f48567399c1a2888512aa173411882df03ea132c32a871083cf079c1078e030565111e1b584470b1d066e2af87f103350846779821089973bcc26544e59de61392354cef104211a9e77884ca8c473b2c31145239c06148a1d9cef9076508c677c823084d73be413544c39df2130a19fc94f067d16d62da833e877b0ef419f45f5929e17d22fbc5b50be916fe2da85f6823f047c3fe453b8a761ff22dbc5bf0b6d17ce52e8e54883b107456f42ef85de2b9a0eac5f303a902ae0558aec8c4b17cc312461d92f218722d0c5a115d9072635481c88adf25ac2b7404380862b9a04dc021013517ce08085f28cfb040467984ab0be62b8c55787730275160e3498324886b261c35f858287e722bc1f943d79de20f5a03aced91d9a3b74779807508690f0e1e182428ac72bb45388a950ac5177e3c7835488070c2420185de820304042c746558bba2162312c72303ae17921e1c6bf0785170e51d840d01f20c4c2e1461d94321c620bdc15302f515fe5768a7d0afd18665768a9d12f629f445983208a272ba453e85128c2716a41a0460f930e2812246c9e3091918364398a048a0f2ae41a2417b828205ea0ccc1990a0d18260048cde8c0703d40c645f986361d3a171c2e3048113266968d4307a213244a440ab874a02aa2f5c79f02750c1e00c801b049d0a1e57382e7060e0a1a270cae709c209122f2cd2d19ba04ec48083d08bc724b417445e180b202522efc42107ed12960c6880f0cce174c13b890088970b8414943c190b2112c76584351dba12941e085d3108d168653e85a083673b340d943d7894a10d2134cef107ad06ce76c86051dba3bcc134827d036608d21dfcecd077d112e7788429089507563f4887d03aa04ea2e6c3b10c0a17262148ed88b1f0dac3b1458589e61f0a1ebc3b107ad0c6618c8ecb1dba3bcc134827d046a13941e087828adf2a6c40a456d8b0e0c0229bca1f125a2812296c23504f90f4e4aa8ef907a5142e077885b0fad0ae615c8246888f111c1c244cb9df2132a268c87b14950bae547884105d513364c285de886b139421a44c9896a1e6435444a5947617743df42738d4209cc49d447b9d8e1c42175cae1106218641754435842210d223ac8850256161a17ec5c505f9112e76c8ef31dba1c22223c7730dfd11160fa827c886b07d416f43fd9cce03e45254101852e1dcc08043d384623bc416f84cb03e90d9e765836685fb39ec17e43c18c3a3bba1ddc3bb0c050efe1dd8ee28763207c3014367903e3b8a1a2ce6d1d010cfe73585f885f739ac74042f5899a1792176c5e10bc90b4e26685e28017002c2f142cf8bc2178a135cf230c1d09a679183c0846b3c8c2e642319e4a183a108cf25078107d679285cc83cb025c29b41e1867e2ba20edc5590eb507660fa823483a7247c21a41cd82220bea0d2c67d15c505fe4248ae282fb0d9c0ec409b801a026a0acc11f0a1504ee08f84c8826707f4167412b90ba2b9a08fc38507a5044e4e789d1079d02de184896d07f500b63fb8a1d0ffd003e016800f016e2ba45478979143203ac42088731252191c06c86a7105e1e84356410185a6298a05cc7f50fc902de016800f12f2286450240518caa24da016cae90a1e3b6402881d7001e055477c8c5d15ce0c7426d81131bf22864420808d0c6e10ec1d08e8702fe00b40078ae9087605fc0be402d9a8604ac636811f0aee2d4c2be813b10be28144b78159017e030431e802d12e611247928e5f040e285c66f810106da13dc05c81331c9233cc176826b016e3b1c13441599432055442f8a05018218f4224815907f60e3c46d8811068a212405f8a16823f2ba421d817f023e04ec573417f90e624b424386a713f1047e0898ae902aa014457383a1067e0c7404686371082))))) (q (q (q (ReplayFast.packedGroup 6 0x21e2fe8736808f00340078ae315be011c3138ae9005a2a0c45987650ed6260c29e88270a2d011e573819f0eca003c57181f7141217f4023800d0835011e023842705a21452023c00d0826067c0068765001e2b8c3e4824d141217f429e84dd0fca1b5c0fb8ae715be0c7c0fc8b8b07ea1544023800f15c628242fe823b062d011e043827f001a067c0078ae314121d940fb831f0a2a202c2fe853d12da2e2c31c842f0d3e1f2426e87e500061bbc015804700860b8443b8303107a1c540b68246810f0a440f687390686021c120427f94fe06d42d5426f8aee09fa0fbc0d109f9034e10d80d2836f18544928358836b23fc38b840b08dd06be72f850f1489067e006886f12dd059e207850a822729f44c1881a818f170c2e240a5871207da02fc63b19e235b4386876280671dc440287e280231e8456f400d83f22ba402f8ae10b82160421e855115ce2b7c15a831b1166017c57080c7006600344e08983108229f449586b5156a28640a1801100020b9c04681cf15c6202c4ab80a51166034453a838f14b224f451040a587f2122c29587cf0f2224f2008c31b014a1a6c12085af010e0d040018612801b0c6c2828983108229f4267800d0022033c0da8185063a059c052848b06921d3c57185af117e012c516880b0d6a0d040cf816513fe1482019c05f15c2031c573858113062b7c4208a7d11660c6c2a8843d11da24243a78a2d04de24ac35a814308b20d0c34d81b70066184c49e876510ee19740b981ec818f2b9c2c088f50ef21dec4c1884114fa10f406388f50ef21dec30e40c795c6139c51689b1125a26ec5074093818e0d0a02fc8b315ce0c6c2678a1b00122b8c405878d0126017c54e89250e260f3c08989cd12e20212049c09304a21604573800915c61e344058a1b14fa22cc56f82b506660e5c0a18261127a1e1c20c8291035e140c0c4848b093d024e573800915c610f450d8a7d11662b7c26785510126210415f83d50fde1b2c309800306820dcc2d7834f0b2a256c36387f913e227ac0b8816f000e125c1ce896b11f11e364c683d48d8f154419e846f05c20b9c1e7869b0d8e1e321eac7371316231a02fca7d00be162c1ea473794be13f2009cadf001a004c06687b68b3b15642a8887889eb1ea43d58910893f2ba4490849e89d70e9457642fd850a13aa09ecae91c92143c17e407d899e10f4453813d00fa13d420c41b7830a00c20dac185019e1cda0c0c62f051206040db81b1851206040da81b080e32ba403889270a2e16723e1c43f04810ad61d08ae880cb006400f802100c9089e007828915da16041138895089e1f0a113caed01120e2406681ff044e08dc15a47e995da260c3f448158c3e0d0443541bf84c6066c1648a69038617b427d8ed91cbe06fa204cd071a0a25944b584088fff152c57142b39a5a0aca33dc9690bae187c33d4521825a14840a787fe839331b40e4474d88c62922074c61f0c721dbc0f280e88e7b118c1ba471990e61d320b1c6d302c62242366c3c3017e197e496841c8a270e2c45783f8883b1b341414407923e25941be4401881e0cda1a7c8b30a2506fe0a68ec70b0e142444281be866f2a0445d41e98c3e07a445c89168567292c1a7875c844733c466f81bb0abe2b8c69683d1056506fe4aa85cd046209f40fa86a709961d1438f87190e21066657183a10716210418d81930682246c28b8527008216741fb841d066e25b40cc873d140211b430d8897048e06fc48c4199936226a41ff8191028601bc11184f503321854347860283330df420389188327066436589fd0802065c0c989a68c230d0428b45618c22197c2b08174902728e40ca480f9236118c4be85a48f7f154405487be8fff04dc4484327930e0c9a35dc6fd0f9916263088727048e1aec2c4433b95c61ccc096833a81032ba410180f5124a1c042cc846301011ff62a888ea8fd32bb455081f28ad315a4576420787a2350c69687f101961f641034119881a04642494569954215a23f0c2911075003e0078ade8deb0a5c5718cf10a961bd232dc8050fc5081e14b865a8293081c574884102911f4662e826c8d8f0a440204669870a1b545208d2d0fa21c32079c0c901e517fe01b86688a3f17fc28f893b0d8e279c22e47d7811e04342ce47d1801e33c2159ccdf05662b823e7c841117e1fe44d8473b801e1cec57147c384360d0a272c95509c91efe21882528f43003c3e78ae28f03287c36f46a9949e16da2fbce0d025516de43289e10b6d15ee2fa87810bed153e2bd84d30a9d17ae67885eb15c51396354871109c904be57185d7025e1b223c1c6a909cb13943c147998602397c7334453951e114a031cae1151e232c50d806306dd07ae06281eb10c22214300895504621a9c3c1c1f504f91d7e08e840c8ebb293c27189e114951cf65748841130e2614243892d118e0a0c4b9875c82b333c4571873d08ba05623aec03f0cff0d04293432f95d20cbc232465595c6202c3e844c3807e15ca15cc67f05710ece43083b288f7219423d84c30ca9184e47f86038e2e073c205c15708150e6e2ee885882db18540b6839a8bd72b8466e875c8b53180c2c342b3920217ac15989008ab72b8c39985a8888b350c2ad87e885671d8c3af813a821f2184724812b149e292c159404d821e00e41b0804c88472b8c40988290c250f5e51d83d687fb) (q (ReplayFast.packedGroup 6 0x21ec35c86bb130a27f42c986830bf506f652581af150e18145438ec70e22084413e81f509961a4c09f88d082b32b7c34d84ef15c6033c31880c9100e31b46b68ae901a2210450c819d0a221d64197851d151e1a744808c5d19be1d4c19e892103e205620cecae915c603246368d6d01a2067435d8c5d130a088c04886cc833b0a246368c5d02da320452380d708ad05b66788ae3095607520b5c9550247180411886a7014307d413e4085910a175476c8ae90a1e397c724875d035e399c543860500ea0bfc2e288350ba603e476383d680fb01741c38adf03fa1a6a02ec1150fd1016e56f80a115be016c40381fb0fc5016e01a861f0f562b7c26780c9019e0c4457481f3006a02ec004838b06861d640918ae30e661cbc1f38341079e0d64170808506c20d7c1ad807d00b6091402e825105ae1c9c0ae847308d5048e56f81f315d200d40048ae30716201c188812305c22454211884d0fe61fec413412392da135c3d340a195c2028208ac38b0e0d02ee30f84cf033a2ba4188806d05c202ec06483d907520b3205dcae903e6187c03682e10716072c0508ae100122b8c389872707ce133c0ce80bb100a103c188811504ce1ca435c829309ae0d7c1828427084a023c1d6812301da1f9a08ac1f30622187c1c5891715d20284570800915c6072c3898727084627dc03682e1099e067401a875907120e1c402840f02d6091c2138939061619ec06a8115026a01f40b68482833b07cc6b680a119ba1f4c5708ae900121d0c26f80350eb234b41648a690bda1db42878e5f07162b8c2a58cf11c920d8c207831101a20b7432087df1d0e24e4485855d18da187c46386f518ba0f1c2d9814d033a06f4570800915c6201441489f7117906f622e826d0a4606342c388850baa0ce20cecaa906fd00d60f9838b01422b84574800915c6201420783110766034416e86410c3e18e431e803515521b142aa864d0faa162c3d2837f0c2e06742a089c70dc900d61d981f30c3e034416e838b07120e1c0508ae115d20024571843d10760a4401a81f31cbe2ba42878e491ada0284570800915c6152c66e87d30e86137c6788311081e0ecc320893918da06ec29d8a690efe0bdc39d8d2d0ec616cc0a680d10aba242c74388050e5219247068c830256161c44285d5067100d620f892103960f1c0de864f0bce118c126891b0069107e0f98e5f15d2143c7248d6d01422b840048ae30a9633743e9874309be33c4188840f0c8224e463681bb0a7629a43bf82f70e7634b43b185b3029a3174068855d12163a1c1b1845d04da148c0c68587110a175419ccc5d18da33c419c8ed904da02ec76389550c0a104c7748eeb092611fc24082850a16045c3af441389ca06bc706875c87672ba40508ae100122b8c40287e2856f3b1c0d784e483e72ba405081f307222b840048ae301a2196a0f9cae907c20284570800915c620143d989fd105210042ad850281432ba445b83b3014207cc1c4858283e7112415b81f28767107c5718311081e0ad449c861f15d20ecc209824b019a004c20083c50b41104e18884b70d261d3a1d9c8b7070e0ecc209451599e62b8c007868a846b33cc571800f1a5a098a0fac235001a07d21bbc00d15da10f4576858106ed01160228aec8227044c5764503902a2bb2113c00d044d139600684e4837f00340df403380662bb2280caa115d907ae00681ea89cf00343c1410f801a043a1fec00d07f90f5e00683d6893f003435f4211801a084216fc00d05bd01d60068074846300341184345801a0d121e9c00d07a5122600686e2878300341e044798ade2bb21bdc37b15d911de006887088e3003441543b9801a0ee2226c98315d90b1600682c488331a44576441393562bb2205c67715d90b0600682c087eb15e457642bf857e2bb21f3c00d09110f864598aec87ab003423b43b394fa2bb2138c00d04e10e960068902873b003429743978bd22bb21bcc00d10490dce3d18aec869f1bec5764349872e2bb21a3c00d06ed0b1e00682c6866700342944303801a1692168c00d0a490ade5508aec84ff2e44576423b8ef62bb20fbc98315d907be53f8aec83db1de4576419f801a0de20bfc44d043505b6148850a8253292c0d740c386d611e43ec858f0196021e0078d2c808f2bb43bd88c107cd011600686188053397c2ee833f076500365748ae7010e2b8c014800d009e0114570817f102205b2006c029001a2b7c4c18a190c1a011c37c886d074a1f92023c087008e030c5704045801a287c1f087e514be18341d240298522021c571815f15ce136c0068adf008e2b8450f83e1033e260c30683a5057e231c35986350ca2011401480970251067e0438291008e030c570412981e22c7c07340c3801a287c1f0808715c6057c57384db116615440fc898314fa210430683a501861d9c15f88c70fc618d409487410b7607ba023cae715c6136c2a8804703f22b7c18e86b5130629f450c884112261e1c0cf800d13062864306884114fa2b8c4598adf0006013c01b817f083620441d283410e96149a0cfc5bb02f6091417284710a020d1c318416d801a192c3f54087810e003429e84dd0dae22cc2a8804703f22b9c56f86b50d2229f450c841b056e210455a860d12ae050c1d282910f0e07dc3e482bf15c205b40cf8adf0a020fd43c9852a82db06d400180370cfd) (ReplayFast.packedGroup 6 0x5344308e0d06c6337414b86d5120204ac16f8587129222144aa8123023e317422f404d95be003c0fc8ae71ada38340ff8551060614e47638e4902be13a476c83d11a86143c72f8d2d009a0a44144820d19ba1f143ee87d310220a6c63680cb052e081c03586d5029a240409585870a1209f47438403110a124c0b5404d95ce0db42a881f902be13a41818adf033a097414f82990ffa21543ee8259042601340f1845484bb397c287800f03f239246968c6d0fe2032c3ec8d4307a20bb456f834715ce35b453482f70d120534135862109da0db41c48e0d11b60b840ff8ec71db2103c069840119ba172c48c829712421b5452d89010256161c2848c5d0ea2117c3ba8949024604c412e427d8c821f9a0f1c1e3082d09ae0fc855106062b9c1b6869904261f1c218425d8f3225520ffc4c515cd060612e8a5082c72b7c06681fe81b7058c56f40c195c200640c040638182036c031417382e62b7a016c95d005908c606080db08a50286050823104d504e64a98138801b11ec00685b481d322d407440d381a62b7a0b3c16715bd09de2858ade84eb204c5714149881e05220e4c1c915bd06c60d88ae084df144c434411982322b7a121c00f099108f642b8ade845b1f5c56f41f58af62b9a0f2c3f3076a2bb20e5c62502d906fe2a886e115d902960528ade837b0a742a741a1801e11120cec1f9001a15220acc6a915cd04c63ae8ae6823f1c7c56f410f8d2e2b7a059c38b0e0d01f666e8c6d096a117c67982cb127501ae16485ed0629017602e838707222ba408a862c80bb017402dc11515be016c30f8ae9080e193434d824d00fa0344035811515be016c30f8ae9080e1a6c12680cf00fa0344030844f01662b9c574810f00122b840bf410f95c628e415840b38166047c278884b10a6043a08fc11f0d26247208fcaa915c20af432a406b81d601ac05980bd049a178a035cae300d61b1451c85fb10a5043e2d682428167093400780eb0132214c36885670c3e095c0f28841143225e4059846309fe182c4d889df11e62b8410d40b38fb61e4c57087f304e901ce4bc83fe80d7201c57187d50d8a28e415885a30dda090c0d0823c80b70f9403e80d107d20f341f1806107b204540de8ae700b62b7c067863114323b1c06880c90d363b64573836318da1fc44038ae90a1e397c6b68e491c1a01cc403824d15d2034402c8355065202cc00788230eb22b8c34e85d900d622b40dc40b380b20d541958adf01923b64573835b06ba0d7c1b08e0d15d22104763836318da1fc42878e5f1ada392469680cb18ba02cc66e84ef027e157c16485ed033a29a42f7812b029a161c430888512aa0b7409140b384ee0f547068ed915be032430f8c6d15d2143c72f8d6d01662b7c1ea80590c3e0a441448285051e126c2a3851b06060d34098846305c212f41dc87aa816702cc13782d681673b1c72487f11a5a032c14b85ed0bde053443082c914d204ec480810f0256161c44289550c0a08c413e81f50d4e1d1451d857104d901ce36482cd12d625940398ec706c63b6456f80c9100e31b4574850f1ada3924068800f0eb202cc5718cf10abe1b4462e85ef0d3a1dcc3fb814d15c2337c2c6886102b21c34091811f12aa29a423a40739a5a032c0df84db09de2b8466e8073052e17b416485ef14d20534430812312aa22142c3812b065e072c11684090ec606ec6798807062208b439a8a330e5a1ae462e82f308ba147c1ed41cb91e621320dfcadf019231b43f88d2d0196033c3188ec71db22ba42878d6d1c9203442af85ed059217bc534814d10c206fc039812312aa22142c3812b02b20c2a0dfcec71c922ba42878adf019231b43f88d2d019635b42af85ed0bde053443082c914d233c45708cdf033a04ac0878587110a255409187450e3e1f420decae71bf23b641f28adf019231b43f88ae90a1e397c6b68e4900fa03441f48061022a38340de8ae119ba0a5c26f82d305e2072c69682c914d224bc27d814d037e1bd40048ec710c231742f2879f042106fe1f2811500c20fa403e81bd1c1a06fa197ca9712460f3c1708382862323cc426430b99ba1bd2039c76900e623cc42642dd927a103216bcc8314b61ba435086531242153426c863312310846260871f03fb080c0f9c601031a08c42c3827d110a1bac0fa41bf9cbe3924574850f1bf235b456f80c918da1fc466e829709be0b4c17880d115c2072c69682c914d213ec0a6812b0b0e22142ea87211db231740df854b03fa002476389550c0a077c3cf84c10e3e080c0f941fd9cbe2ba42878e491ada2b7c0648c6d052e1fc426f8d2d059229a40958587110a17540ea41bf95d2143c7248d6d1a5a2b7c5718cf3001206fa0f9c12909c9077e76c8e5f1c922ba42878c6d0fe20a5c26f82d305e20b2453484fb029a04ac2c388850baa25543028cf1041e15143ae8413035e399c03a83c1018f0bfc00180c683ab3b647248ae91d8e2554302823104fa07d435384cb1dd23bac38e8711090213440d741cb8fea16c20decadf019e18c4064880718da1a6c6b680d109de2b8c678855f0ee605640de8a69059234b43ac869d18ba337c0dd811e837b37e46b68c6d09de157c678877f05e22ba42878e5f1c9216cc0a68e0d1bf23b64574850f1cbe392409587210b0e22142ea81bd09de2b8c57485d301f23b1c51d816b03be))) (q (ReplayFast.packedGroup 6 0x39247638539167a118c144808f062635b47438ed91cbe1e7c2ee8c5d020217b41648a6900e21e7c50c8adf011e2ba409d867d19be098438c87af099a10d40e24071920216cc0a688611c1a17c409580fd0b0e37e4070882c80df2ba40328841143239247638b3d08c62b7c144808f062634b402b83a11ada3a1c0238e5f0f3e177462e848506d637e4065807102f21dbc496828f021a01bc08d8c6d07fe04044c284870592231c3c28ae71c1a01ac534867d125e054a038cae9074235b456f808f051212146fc8d2d18ba0dac06582cf05e201947248ec7167a0c4c74380471cbe1e7c2ee8071021a01bc63683ff0202261c4c282c914d213ec5738e0d029a24bc43080fd0f9219f2038cd2d18ba0dac0658adf011e2ba41d08289090a37e40328a191c923b1c59e8463062635b474380471cbe1e7c2ee87c101e221cc5738e0d00e22b7c14481a90f0d01c666f8385059201ac534814d125e218407e813b18da098437b83ff064e01c20a9c14d10c203f67248e5f120212940a9406595be0a2403240ab8ec205dc4724057808e154457483a11ada3a1c2ee8adf011e0a2413081f902fa392456f8289011e103c05580fd090a011c57483a1021e2b7c06680d118da3b1c6b68e871db2397c2ee825115ce38340698ae319e2157c405829d0ee616143648d2d00d629a42eb81ff029a1e6c02b417d9bf2046469683ff0892058c04d80d315cd058e7638e5f1c92030c534836b05ea0bc427d814d10c2011c2c781ff15ce38340e181538e42161c44281d48233003c14e8ae281fb023c010801f0dce20b2079c5c9093d0386184801915be046c08b85651d0e22144aa8123023215f421280e10ab9037e1a18163048102f602c80fd059a0952032c1f900c902ae56f803d0512103c079404795d203ac02340578256062a023c979008e2b8434a8a3700ae14cc5748a19057a18e445a861b080e23cc3f38803092e213a023c05715d2011c573897904960a7c5718adf063a02ac335853d1d0e0b744428e491ada02f414f823515c6003c69680df059229a45748e0d0256143c72f85868217143c55d40af802a13bc12040ab817a02ac14f8ae91c1a2b9c28a82350fb235b453482ad0d1217c405787211bf20d8c03b40bd853e2b8c02b8d6d017a03640078d2d01be07fc42985e681bf33cc2234047911e011a057c25d0b7d02ae02b80bd10a603642f3407d9c1a07d203bce5f04b101b643285be80af015c50c82e880af0a7c571800f1a5a145411a8cf315d22b7c5c5892d0d5a27ec5738a37015635b402b831d15c2337476382bd030e10a442086a50d8602bc0ba8d430fb23174544853107a229a417b84470e1a1a2436a81ff1c9238342f88ae110de35b45738e871a5a2ba456f8e5f0a1e0ff414d8df9106e293c4ac807d1291015e05582070d5a24b403b886f1ada15dc2be8e0d1d0e27ec5c5831f053e2b8c0078d2d046a33cc5748e5f0a1e015c636819b059201ac5348ec708521a94361817503fe14c42f881f510c2048c4aa88850b0e04ac7244057853e2b8c00781f909ba2b9c56f80570192109c14c846906a205f406f810b0c4228dc5188ae9057a1a940ba89b500da19b44b2866311e61f9a03bc86f015635b410385770afa1ab426e8e0d15ce3a1c4fd831f053e2b8c0078d2d046a2ba456f82a9059201ac5348e5f0a1e01dc4ac8057084e37e41a88e49125e053456f829f15c6003c570828915d207e4052829902fa0b741528073110a054c04785a880ef2ba42878e5f10de02ac6b6829f046a2b8c0078d2d05520b24534806b15be2b8414481d719be081c5a985770afa1ab426e8e0d15ce3a1c4fd831f19e631b40dd81f910a221142f881f50582161c44282dd0112058c0398621046608bc0e0804f1392273403b806c85bb2ba4763842910c20ec405086a712aa14c43a68470858304ac72440ab90e602ac574420795ce0a7c571800f1a5a08d46798ae915be25e43358a190bc614f43068e8705d2383416e86db18da397c0cd850f0c3207e41648d6d00d629a416082ed0d8607fc724820685db0a7c11a8ae3001e34b4679819b059219ac57486191ada29a4035850f1c1a3a1c7638ae119be075c0dd87630be207d443083d3110a161c0958e4885830b0457442dd853e33cc05982d7088e0a7c11a8ae3001e34b4164824d1c1a28644bc8ae915be0d0c6b68e5f1c920c740358a690a1e2b8436186a503fe05d4095853109110b5e57484eb0c590af64bc8ae913be0af2165ccf3088d0b06298874d05810af65428a48856304c40d7429f92f214fa070c05d0a09037e5748adf00a2038406f8072853b282431e863915d2106c5478487158e285a14dc4a5029a161c284812312aa0c041598e6683bb15640ee41299c9204a2006c72100190a3e21688c884d7152c6a18d6d0cd2240212ec5c71c91002e0078cf1001509662fa833f0a1e219a109ce4b1cbe0ef2106ccdd0e1907fe6a18808831721840ff414786f607b411d892c828b21ec2ee845a80ef2b9c218817d0c7d009e03b8027028a051c0c54207825612220ffc8c50245078e40888070f8905ae57488af12d21a8a054c55102ba02a2030cae1051204fc40e404d95be013406481f9068e01340308ae71ada07fc7248ed901a60fa40078ec71cbe143c6968c6d0fe2032c3ec8d4307a20bb453482f70d12) (q (ReplayFast.packedGroup 6 0x9408a846115d22a3c21d806112da202c4208ae706360084011801d0b02133c05180950156064c02c8173125a091c45d86d301a204d4364407786162b82030cae7004a019c571880b15d2210408a831b087a133c1728a190aa21f34030897913621b2c4e289bb137e268c38d40618042007457181cf0096184c058816513620a4c4fe8414804b160421e8551058d004e012858100c6004c56f840f15ce0fe4067844f058e1542012cae7004a0d0c2a1807700ce2b8c0128adf0686018408a8ae915ce202c0118021060a0c6c00284cf05ca0a4c221827500f101de26780a8804b0e1c57380630b02004c2c1806715d22b8c57080770d561cbc5738ae31016133c0118021060a0c6c2c0843d05ca0eac1498025032a169c2fc89fd032e23f203bc0630b022b7c5738e5f003a008c2ee8d6d00ce2564636855f19e21dcc03b8d2d059229a47248e0d19ba2b8437a812b0b0e01ac0a68e87110a12a4571854b0636103c06788bb022a2ba44058021081a001452380791db2180462e8ec7041e0ac427240798b16020a03bcae700c61604009806715c601e408a8077070e16042c1407986ee019c5718ae700c62b7c4058581002602740fd802300420c14207831b07f2034434e87ed15c20a4423e82c30de601e440e409d816601dc1c385810b0501de570839f057612fa037ced90c020ada033cadf15d22b9c0048ae1063a07e40bf847680c719040b540578836071201fc109020d009e186802680530e8457440278c620b8a00fc50f01890066574805715c20064447814703ee110200cce0d003237e46b6805719ba1f4c08c8d2d01962b8462e8385059229a4497806b1cbe2b9c00f8e87008e0c4c76385dd0aa207e41308027120207d443080fc804f0e143cf813b18da027412d8ae319e2152c3868850803f0064574884100ae2b8450d817d12a621bc1a9860f12d20a0200cc06f1d0e35b40318b530aee15f456f840f1d8e015c66e87d315c21e7c128802115d20464696808f0196007c06886390c7a1af462e831f070a0fec1648ae71c1a01ac4b6842114d20d8c4ac8c6d05e617942f8807710c2009c02b8ae1090e1cac35e811904c22b7c0478d2d03f235b476385dd04a20064574854b146628f401485bd0786187c45881a7123213d4491891f0f7900a614f8ed910c2397c7068ae1143605642c3888512aa048c0388a3a804f2b8c6798027003e18e431e848715be0464130808f03f22ba414883fe804f1f940138029041e090c2a9876d0f562202014ce5f1c1a3b1c2ee81590b0e22141d880a10d4e25540238ed8804f124c11e82fc803f015c57081f90232098405e8cdd0fa634b40658adf011e01bc6b687e705221ee41c287af18ba118c16485ed1c9229a400f854b0052007c14f805715c2018c0fc8261017a1f9c3dc846314362ba456f808f05221ebc26684f90a6a1f8c037855116a615dc2be840f04a2057c05b80c907d60f7457384db0e2e019c04f8026805333c438687630b660a7c76c805715c2152c7438a1b1d8e33743cf85dd04a22ba456f8ae71c1a25640958c6d041e04c40f58ee90e3a027c3cb402781ce1c9c261401f9ada015c66e87d300c6046469680cb15c207e413080bd0fce0e141648a690bda1e7c62e8adf16a6154403787e315c602dc0648c6d0bca16cc1ee83eb05221e1c00f802702be33cc72487b908c6286c574808f0f5e133427c85351d0e15dc2be840f1d8e094400c8ae71c1a0d8c26d85f10256094c03380e7007e15cc07680590cf2052c0708ed90e2e064404f81750ce2083c3c48131005103b65738ae306aa069414a878e80cf046c08b80670d921e3c2ed8852816f2b7c0478291081e03b4116811b00ce1ea433a80b715cd02f6405815280df018c2bb857d15be103c02b8ae107da0f7c1f881f904c205f44b4806f15ce09840fc808f0aa20a443dc80ed045a1d4429a811b022e02f42ef406f82ee1f9a031c06318da15440fc8261013a096c57187b515be0434207808f019203b413e895915cd018e03180f11ada01ba031c05715c2094457480630fea0b6454781c7130e191a078c05719ba1f4c14b84df1a5a0b246b68a6880df01bc0238ed881c325e4574832d14362b7c39e856080df03c403781871d0e12bc574406f8626015c5708ae900de350c0708e4918ba34b413081f915be023c7638e5f0bba015c66e87d3052e137c16982ad0b66053443082510316397c2ee805719ba1f4c14b84df05a60ab42d9814d15c2286c3cf825101f223ec0388cf3041e383416f418b8f36048c4aa88850bee161a0c3ce8702fb015c57086450c86252c35e4177872a054e0f18ae281e3015c66e8297062624040a9879f00ae03c462e85e482a7350c0d0870a81e3015c5708ae901c3003c03182d90d5e2b8c21a864680e303fc570855703120a443d7406f9c92397c2ee806f110a17dc2c3406f9d8e397c2ee805719ba1f4c14b84df05a60ab42d9814d10c22b843cf825100322ba44aa81230b9a1c7451d80a111ce173c26588cb0e2234b40d78a4b18ba117c4a48e0d149d017e3ff805e80cb088459e822a80af2ba402b886900ca2b7c144862d15be023c57481fb04c207dc1ff406595d221a40078875113210ec571842f031d00362f8800c80af046402b8d2d00ca2b7c57483a100de2c7c06480d115ce31b43f880cb008e) (ReplayFast.packedGroup 6 0x184000880b118e04bc041802115c6001c484858100c20004463839d08c6018c57440618b02001c0c18adf056a2ba44848021014e061431b82d10d261a6c1ce84630512037c0448979143208dc04e807303c21ac202dc581062e0b12020c979008101663e986ff1ada1c343b1404183f22ba400381430b02067c1d2890906ca2b82017c4a70665008600383b715d1004e08886ab0b11001e2c08ae9005e10f42a88007058e0e2400980d315cd004e570800915cd001e2a8843d000a160456f81f9074a0b1c1c480070192004c19183cb08b21b6410a82190ead004e009800700b228645748841074a118c21e858103f213b456f8ae700a2064c3084013800e016450c8ae9087a16042a881f9000a000c21880410b82004c573400780b23a1c0178a1915d22104571880b19e200846968263087a16042a883a508c607e42878e491cbe00146b68adf18da157c1648a69000e10c403080ff01f21c3c52d804115ce17e41928e0d00d637e40a6892f031a161c03281ab0ab624f44fe805b0c05019666f81bb0ec6021462e826c80c3001c6b680211a5a33c41318c6d0abe0b2453480591d0e00bc50c8ae91d8e0e94231843d0b0207e42768551058e143c7248e5f14762b9c26785f91c1a01ac0a6886100c2133c50c843d0b0215441638387074a118c0fc8adf0512170434d819880c32b8466e806115be21040c983410a2e0c6c6b68d2d19e207e4571858115c233742a586f5037604c42de805d03d21eac3f0819880c31bd4733806f025615b202dc8ff1361010607f80f710822b8c40584ed15c2156c0c480710ff61fcc413880e800f35b40108d2d19e2098c636855f059229a402c8e87005e28645748841087a16042a882c7070e0e2476383a508c607e427683d115c63b642878e491cbe001456f8003003610e43748ae70636133c2fc819306823834035880f0792145c2ca8c5d029a25744ad816d10c204ac2c3888512aa173402081311cce06bc03783c100ea1e6c6fc86b705fe05c40b78583036e17145708cdd05de001c6a18aa70ea9010662e84ab087234b42de826d00ba3374144804080b30e845744021887a16042a882c7070e0e942318ae903f213b456f8ae7043e087410b80210f9611dc34d884115c602ac21d819300b205cc3a48ae080b308c432f402f887a00bc5734031877e3b1c21485cd00b500be57480050b022b7c18d897900c207e401784d5001212b45708a2d1082086c18e8343044e0be436e89130182279449e8628805f2b8c40585811472018457480eb108228640178ae312f22ba456f80d1019e032404e8067116a01a457487cc805f0194049802f12da025c1c08495118e0924033402f8b022ba44208a1900ca0e8457181f90636001456f81e50a0a04e41fb809500b2176404c824d068600c4017843101c60394039409783f22b8c2c08ae9108228640328093101625e42ec80990d82168c0d184ed06821c6c1be85590c2a0ccc231868e812b2ba442080eb15c6202c56f887f070212541a0865f0492145c2cc8ae10686118c04b851880cb0e845718adf013a175c213895900ca167a049cae90f9a020e57488b512f201a637e846d0d1d019e57480eb00c207e42c08adf00c6118c17c83330686093432f8ae105120762031ca191082018c05f861c80c702640bc84fc80c325e42b38ae90b022b7c0078011005a10ec547848d0d0a2b8c07588411432218c524860b0c7a01a44ef81e1057203243c2405b8c46139a029c1c91291009676c89551cbe399c28781af078213940638074804310f42c08020804701742078337017500865168a1f0bf22424570401395be024c053400595ce0c6c012858115be04540028ae90042109c064813910821c0423183a4800b2b7c2c08ae70636004c0128389070e00840338ae90192016c031890b00a20454002802300a6131c269806080cb053c0514061848e2b7c2088581084e0c6c0648139108228640968061016a09340b9806480a700140338013004a0e241c38ae900421604573842706362b7c064813900b6008c123806300a210444858115012a016402983430a86093450c8061121212b40b984b1037a0196144813f11de08a403280971585018642082a315c62b840c487270b9e0cec3fd87f30b22203445282a711521014491851680b72b9c213831b099e0b941ab80d5016211ac0ae402380ce2b9c18d8021084e00941c3838915ce2b8c51c84cf05ca025406a805902ba12740998ae080432b9c18d806715c60014405806112da02a4031858115ce397c00e80230bba199c0128e491c1a004c6fc8d6d00ce31b42af8cf10ee6020c69682c914d224bc0c6858700421dfc178866f029a3a1c44284a900c22da44b6831b081a040c2608c5d02da02cc62e83d115d22494260810318da157c7248021003a103467880eb016e2aa4571880b15d20e1c08a805b0d8a1d6c4298139086e1eea05bc0230bba199c6b68c6d0ee60b24534892f031a161c4428d4303fe1c840a283bb0392252441a85c505fe0efc2738ec70c4502ce3908ed9028a180476384e4815302a4033806112da2ba4573831b013a10f426782e506ae02c40e740a9848e02a443f84cf0bc102a64b68ae7063610f426782e506ae02c40e740a3826e036a04ecae30bae202c51c80eb01ba231c0974083802628640338ae3000a)))) (q (q (ReplayFast.packedGroup 6 0xd40188005083635b463680230076152c62e8101004a12ac678800f1a5a00bc0ff403b9ada337c14e8c5d05e6072a018c0051ada00c45708cdf053a00ec66f8384807734b43b1870d15ce2b7c678831d015e029201ac00500523a1c00c842b0e8a03d40f94031800a106c574850f1bf22b9c0148e871ada2b7c2a5802f1a860f440528901053a19a46968cdd02c60c7405740258202072c40087590171008e00280471db22b9c0148e870032084456f40138026164a006ce0d1bf235b400a8a69125e2ba42878e5f00523a1c0fa8861001a00466fc87211cbe00140238ed900523a1c72482fb104200140238ed915ce00a4743812300223ba4775871d0e2212040a2400d800a397c0238ed91bf22b9c0148e870032040c38e8203001900560168035005a00c400a8005003223fc3fc8adf098210e457380231a5a0dac06582c90dfe33c462e8101004a18aa00ac7d9007600542c7862b02f5005662e8ae914322b9c56f803b0b1e0e14315831d09de337c5238101051231b40648015015e037c125808901f61b3443687c0806300b40184035800a1a043678d430726040c50c801915d200c44fa8035000a011c5738adf0b1e0e1431584db063a13bc66f84f70b7211241258536806b0b2401a8d2d0fea08c40e68a8f0a3a049c259403b800a0b2414e8d2c806b0b24696800f19e22b8466f84b90e0500c60028ae9108228640188ae9001e2a3c678858f0b0a20143ac89a70f2a1faa018cd2d0fb20b241c28cdf083600be3668013012100b61b587770196021c678402598da0c7405280ae8047001408c402188de01fc01d8356802718f431c83c28023181426580a0800f00140148e87110a03cc1a2400595ce160421e8551000a045416340058026133c2a8843d0636001c002858115be07e41d282c715d2118c486890915c62b8450d80230042000c218850d02ca012c3df82e1002201743d6891112da0092008c013087a16042a880111c922ba42878e5f1ada34b400382c7121a33c4131890915c233743e98743059229a42f68ae30a96008c0108c5d0e1a1d8c2d9814d1d8e001407f8adf005a296c63685f70b0e1424001843101ee286c0fc83d11db2350c0f38e0d05660bbc7338799027a2554388860509ce10340478070805b00140118021000610c400385510b0210f4163890d15c62424570831b14360e942318ae903f22b7c0648427004b03dc42081390f1601c2011c43d0b0215445748007058e24344848ae114360e942318841032500866b680111a5a001c00985510b0210f4163890d19e2098c4848ae119ba1f4c3a182c914d217b4571854b15d2143c1c383a508c63b1c7248e5f15be0d0401685970e1a1d8c2d9814d004203441f4805d0d3621842de824d00f6383402585f702620b842c3879900de1e6c38c8607037100860088d2d000e004c2a88581087a0b1c4868ae312122b842a58d6d19ba1f4c3a18cf1074a118c574834118ba1c343b18adf0042145c7638539033a0c6c01780250b020c6c56f80130aa200441d28463087a2ba41a08517000e07e4163890d15c60084016802f1176202c724850f1cbe35b46968cf104c624245708cdd0fa61d0c1648a690bda152c38687630b6605342cb8ec7099e008c2de8e0d0062148c0ac81310b0e1e644a985091d0e01ba012cdf912a6257474382db004a07a45538a9704e638340ef40259db216042a88ec7087a3924574850f1cbe35b46968007058e2434678826312122b8466e87d30e860b2453485ed15c6152c3b185b3029a21840e18587110a25543028c6d1a8616f42f584e31c1a0092018c79b147605a439283610895008e01187ab006900be56f83a508c6145c18d815100a100b61d2846300422e0c574402195d20d0442083c8802310f42c08011073a2ba4003890915c210ec3fa82ea80230084231800f15c60044187802f08c60044010830f15d2003c57180130aa210f4003858112120614162805b005a10fc421880b0bae05941e485a7082a28f40e9402f8f022b82010c463001e2b8c009843d000e160415d8909030a0b1402d82e71086073c50c81f08023003c5718011087a001c2c0880b004224241508a75091500860078ae315d2202c5c1895d12b6118c23280130aa210f457082bb143e1b7c1a082470d5e0dbc4d3809f09321cc439a89ed0e2e0f3c1d38165024a081420a89190cb20e3a009c06100422b84017801308c62b8c405858b0105004e0338e4915d2143c72f8d6d00c233743e982b5004233c45718ae10a961bfc27981151016162c0328d2d059229a42f6802f00b216cc0a6861b07a201047438adf0aea004c1328103020a1304492860700f2095c2cd8c5d1a86195c3868e0d18da16f409582ef0262161c2e885c5027a1e6417f84a9006100be1d2806715d200840308ae315c20454405802f0206041403c89250636160456f84630a2e22ec0688062805f0184570802115c6202c2c58ae90026118c1ba401380c200845718ae100ce0454003880b0b1601940fc8ae900822b7c2ba801309421564017406595d210ec230806480cf16040fc819e80cb2b8416c866106d1018600384a70b02001c18d82b500422b7c484850512da2b8c51c839d08c6202c03080d90f620194068809680cb2ba4010806315c501862c08007056a008456f8909014e2b8c51c839d08c6) (q (ReplayFast.packedGroup 6 0xdca020c005069d00f60028348807700143164039800a13aa01ac00504fd00c60028390805f001411d402d800a21a2015c00503ed00a6002888e804f00140f74025800a15aa011c00503d900660028874802b2ba472481c30215004e0948ae8801b397c00640118b7e084a006c5dd0b0d002e570862f0361001e2af8609052d00167248d6d005a00a45738adf001a256463687f11a5a032c00987d914d200442af81ff00322ba40858c5d1d8e00140148e871ada00b45738adf001a256463687f11a5a032c00987d914d2002c17b80110abe07fc2d98e4915d2143c72f814d10c233c400a829f1db20f446a18363110a001c4aa81af0246292c38e811f00a61c8a00cce0d025500460088005002a0a7c087802915ce2b7c006895918da1fc40168d2d0196002c6b680130fb229a417b83d11d8e03340678e4906c63a1c00c8ae906e2034c0568ae119ba143c72f804d0afa09ac62e804b0b660bcc0a685bd10c2148c391818d1496042c0114015802200541ee8ec7000a00a47438ae91ada00b45738adf001a256463687f11a5a032c00987d914d2002c17b8cf3033607fc2d98e0d1c9204ac00f886115c60c2400c810b110a011c76c830712aa10340914015800a2ba4006801315c6004408780470099004e008805d005a07e4087834707ba15f456f80cf019a11c429c8551000a00a4573800d12b23b1c0688e4918da1fc469680cb06123a1c00c8ae91ada383400a802515c633c42af84fd059201ac3b687a714d2004c66f8027000a106a013c1c50bf61374010850f18ba0b9417382231cbe02b434d812b029a161c19e8861000e08040d7826d0261004e002802500262b8a012c0150022017401681f9021e0d1c1ee857d15be033c06684710a7209c4068800515ce003418480190b72034c26d824f049a0cf4570808b01220a3422880d7030224b402b878f0d19005600280468027106c0174011800a2ba456f8ae7001a0c24014850f1cbe39244ac8c6d0fe200b469680cb0016103c74380191ada00545a9857d0aee0fec210802b1db2004c3ec8a6905ee3b1c7068689029a2184008802d1d8e35b4002802915ce2b7c006895918da1fc469680cb0fb229a42a88ed90612103c5a983fb084215dc2be8e8715d202340af83990926048c4aa8885021604ac0ff829700623372008c55f03fe00d40084013800a2b9c006830915be103c0148b5307f600ac76c85770afa2ba42878e5f12b231b43f8802d1a5a032c74380191ada004c1648a69004e35b40168d2d000a00a45738adf001a256463687f101960b245348309081e0fec0158ed908422ba42878e5f1d0e0064706806b029a00d401c800500522b9c56f800d12b2106c0178cf315c6317450c802d1a5a31b400c8d6d07a2240433e84c10096123c22487630c1a015c002804715ce02345748841049a261c35282ab004a33740b040398256042c44284a902463b1c4aa402795c20a24013828908423ba4775840d092611fc240811d02cd009e242803915be02245708289001a00f40028ae70032136c18e84ef004e090418b8331065206b40a08245009e0a1a01cce0d00d63b1c0a68c5d10c2088c008c123025600444aa40359dd23bac206849308fe1204142811d04ed004e56f8ae7001a0c2401489590c3e103c5a983fb12da31b42af819b052e33cc66e8cdf078a0c74277801304121bc2018c31d09de0824120402b800a011a011c1af000d00565738adf001a00a4207895907f231b43f8802d1a5a032c6b68041059229a4011800500522b9c56f800d081e0fe40208ae912b200b46968c6d1ada07fc0158c5d15ce005402a800500522b7c006840f07f2011c01d84db061225640168d2d1ada01040ff861f14321574574826f117631b400c85e51906320426081210d0e07e4025844909fe1384133825f048e0abc3328174802b00140148ae715be003420783f9008e00ec5708cdd09b60c244ac802d1a5a35b402081ff0c3e0e24574826f117631b400c834b0c6209340ad8015091e1d8c0dd8cf3078a015a015c077007a0a24074802b15c6106c366402b98ba088a011ce0d000a011c76c802915ce2b7c0068ae912b2143c72f8e4918da1fc40168d2d0196002c1b18e871ada0ab42d985f10256053408582df110a12a47638005008e3b640068ae715be103c014855d15d20c2413789591176242c2878e5f1c9200b463680191ada25540118031006a048c2e58ee91dd610341708c5d08fe12041b0803901de1c1401584930516010c66e84db0e8d012e57384db15be0de41b684f70a72080201dc38707122b9c01d8ade80830e1c1c4802915ce2b7c006895918da157c14b8cdd007713bc3ce402d800a003c14e8ae28023042c442400d9c1a35b4006823515c6003c696803b059229a47638e49001a2b8c0078d2d1ada37e428a82f1000a2ba42878e5f008e3b640148e8709f624bc0a68861006200d4081801105961d8c2608ae718ba00b201dccf3088d00b667984ab0e1a31b41c68cdc804b003c0fc8ae715be0c7423880df011208e411240158e2607742e5400d9ada37e4016800b05e2005453484fb1d8e0032005c2cf001634b2006cae91cbe143c7068df91ada0054534892f001a39240148e87029a21840124031800a011c76c8ae700523a1c00c877503f9009600280471db2397c574850f1c92) (ReplayFast.packedGroup 5 0x2200bce4b0262141c442895500e61c4442c8e5f1ccd00360038ae310162b840258019099e00ac0ab8025006a0034030805103b624b400b865e801b018c13380151db200642068ec7000e33c4015800b1a5a098c5718d6d15c2163c0358e0d001e0834061854b0ce6337402f85f10b7a293c0ac801110c218046a18c5d004231b41e88e4b0262397c0068e67110a2554039806f0e22171442c809305dd009600c840d00c63b1c0038cf10056002c696826315c635b4570858f00d63834007820d0186152c3398cdd00be17c42de8a4f02b2004443080151db2397c006888512aa01cc3888025005a392c0988e67073500960278ae880430084574401995be001c015800b15c62864130808f04a2016c5748029007a1bf4030803b028607ec0178023127a01c44968ae1048e10740e884ba802b01d4574400f800e2b8c02380428017006401380548013018c76389550c0a117c4a481311cce216403787110b8a1c240394007800e2b84005800915d1002e0038ae115d200b4574808b0105001e02b8adf15d2003c1e88d2d09aa00246b68cdf0052210401287d31a86032c17a86cf14d20bdc032803f005a01d4636800702be07fc2d9800b15be2ba400488410052007401580c08017005402c800b00a60b942ac85bb08cd00560318ae900ea397c2878e49029a3b1c430802d005212dc6fc8015110a00ac524859d0099019656f8ae9004a00a418e802d00ea170403285590056014a032c15f01361f0a02bca1915d200ac0148055004600bc4968a0480732b7c01188c7007217fc3c24043808618f4032404b805e082a020ce5f00f900fe5748021005a00ec011802f00b9008656f831b005a00ec017802300ea08fc015802900fe015c027855903f623ac2678427019224b4025802105c20b940208335075e0a0a010c03f08660082025c02d007600bc011892d005200ac025407f856a2b7c18d84a3127224b40254063856a3a1a026c1b509223b1c026840d1db201fa025cadf14320522012c031010a00a4031804b004902260448ae88127320c640868707dd00ce019809195c2152c6968d6d041a16f2046c5b715cd001600282d6811700140a34045800a0112044c0050225021e0028568806700140194085800a1402041c0050c5901fe002852c80f700142b14079800a06ca03bc0050afd01d6002861880e70014134406f800a0c62034c00508f1019e002815480cb00141d14063800a1132030c00508310176002840a80b700141fa4059800a260c5764057800a09e202ac0050881014e002832080a3001415f404f800a21e2026c00505a9012e00283e0808f00141cb4043800a))) (q (ReplayFast.packedGroup 4 0xa40438d4307a200346b68cf1001613cc2f682c914d216cc00d801d0dd2174c21c8ec7000a2b7c004803705122104001400599ba02442fb801f10c238345278e5f007e042c009850f18da22141b3873f00f1000e014802b0012000c37e802d0cfd000656f800510820a24014800715c600ac004880b00062c7c064874b0dfa170434d8001005a0d0448d8038801b019c696800b1ada07fc04280310111002e003858e800b00ac5748a1908361834016800480130024574802d007600bc011805c80132ba456f80631ada00ac0058d2d000e33c4131802118da066c1648a6915c601ac0048e0d003210341e88069002a3b647638029005a143c03b88410dfa018401d81bf00f6350c0ff861303f617c413d804110c239242fb810b110a25540398711035e0034098895d1292317428f81c8801b2b7c031828915d200b43c5808100921df4009400980c63b1c0038cf10056002c696826315c635b4570858f00d63834007820d0186152c3398cdd00be17c42de8a4f02b200444308019081a005476c85dd002e2b7c0318019001a03d42ee8ec7000e33c4015800b1a5a098c5718d6d15c2163c0358e0d001e0834061854b0ce6337402f85f10b7a293c0ac801110c2350c62e802118da0f4400a8ed900521bf452382ef0be6141c72f88851c92) (q (ReplayFast.packedGroup 2 0x19c6968adf00c600346b6800719e2002c27985ed059229a42d9802b00122b8c00d801d0dd2174c21c8ec707a22ba401480871a8639240228c5d00060324068800118da00cc66e81e70a4602340368a4b1c1a218428381af05de397c4428367103201e2001cadf00c62ba40228009000e2b8c62e8e490056) (ReplayFast.packedGroup 0 0x15ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000820008060000800040090000000000000900850000004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000820008060000800040090000000000000900850000004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000820008060000800040090000000000000900850000004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 84, 86, 91, 100, 103, 156, 159, 170, 187, 205, 206, 215, 229, 235, 250] 0x4000820008060000800040090000000000000900850000004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j9.mp hpred)

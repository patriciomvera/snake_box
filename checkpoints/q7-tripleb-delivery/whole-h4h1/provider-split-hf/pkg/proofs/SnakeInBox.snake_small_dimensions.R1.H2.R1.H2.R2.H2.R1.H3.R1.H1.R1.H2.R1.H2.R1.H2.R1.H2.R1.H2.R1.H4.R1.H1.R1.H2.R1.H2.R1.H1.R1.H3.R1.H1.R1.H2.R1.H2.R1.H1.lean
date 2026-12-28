import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2e45b897)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021fc3783f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xea1a432825) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x10f1ed)) (.fork (leaf 0x1aa2d44a893) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc214426811) (leaf 0xba1540e815)) (.fork (leaf 0x1d22a453889) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1f22e45a839)) (.fork (leaf 0x1be17c2b81f) (leaf 0x11d80a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239454869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x4e01c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1bc33827) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762744d88b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622bc4782f) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 91 [92, 95, 75] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xba1542681d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13623445883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235469895)) (.fork (leaf 0xfa1b43282d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x110a1f)) (.fork (leaf 0x1c22844e891) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c631461883)) (.fork (leaf 0xd219c31847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de33c5786f)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1ea1d432855) (leaf 0x10760740c))) (.fork (.fork (leaf 0xea15422815) (leaf 0xde19c17827)) (.fork (leaf 0x1762bc5588b) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0xe619431823) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d632c5586b)) (.fork (leaf 0x16224446889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee35c63857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21a433849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3945a875)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d2394718a5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622b448831) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2dc53837)) (.fork (leaf 0xfa1742d855) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ce38c63867)) (.fork (leaf 0x18628c41803) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x10e1d1)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x112a23)) (.fork (leaf 0x1c22844f89d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1161bf)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd159b244))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16e2644b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1181dd)) (.fork (leaf 0xf21d439855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x10c151) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e2b45588b) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5589b)) (.fork (leaf 0xd619c32863) (leaf 0x11e88c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3ac5586b)) (.fork (leaf 0x11218f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae34c63857)) (.fork (leaf 0x10a16f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x73066)) (.fork (leaf 0x1171a5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1d232463889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12689c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e43a859) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(filled h 50 (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722dc54839)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15a2744888d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21bc2782f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x2023fc7e881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca354628c3)) (.fork (leaf 0xee1bc33863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1722644a889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21dc33857) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xba15426845)) (.fork (leaf 0x1da2b45582d) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe61ac31843) (leaf 0x120890))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13625c49883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61dc39863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d21c434865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1be2844f81f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d239452865)) (.fork (leaf 0x1021f43d86d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1ee39c5b8a7)) (leaf 0x3d05e0b816a2904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722dc53837)) (.fork (leaf 0xc21742d855) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x14622c41803) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e234467891)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2dc5789f)) (.fork (leaf 0xea19422825) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1171b9)) (.fork (leaf 0x1021842c851) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1101e9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x10116f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x5d03a)) (.fork (leaf 0x10f1a5) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd219c32863)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 27 1 5 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2d857) (leaf 0x11b806))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1962ac45883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba3646a855)) (.fork (leaf 0x1da1b42682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023f4768bd)) (.fork (leaf 0x14e29451883) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023c4768d1)) (.fork (leaf 0x114197) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846f8d1)) (.fork (leaf 0x10a175) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619c31843) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a22c448889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61d439833) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x12222408809)) (.fork (leaf 0x1ce2bc53827) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de3446788f)) (.fork (leaf 0xf21a433829) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2844f897) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x102a03) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x16e29c4b837)) (.fork (leaf 0x1ba1742d84d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15226444809) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023e4748b9)) (.fork (leaf 0x1822844e899) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023045c8a1)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac678af)) (.fork (leaf 0x16e27c4b893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ea1d439865) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe61ac32863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3ac5586b)) (.fork (leaf 0x14224447889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1021c437851) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b234464889)) (.fork (leaf 0xf21a433865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x109145) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021e42c839) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc54831) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822e45a839)) (.fork (leaf 0xfe17c2d81f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239c64869)) (.fork (leaf 0x11218d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1111c5)) (.fork (leaf 0x1ce19c31827) (leaf 0x12581a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1e639c728e3)) (.fork (leaf 0xee1cc33837) (leaf 0x133836))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xee19c2b847)) (.fork (leaf 0x1da2b45282d) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xca18c22825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16a2644a893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61dc39863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1131a7) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21a432849) (leaf 0x128820))) (.fork (.fork (leaf 0x109147) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13e26c4781f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da39452865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13683c))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x1be35c678c7)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2e45b837)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x20220438841) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c234467891)) (.fork (leaf 0x1d61bc35863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17e27c4781f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ca1a432825) (leaf 0xce595242))) (.fork (.fork (leaf 0x104139) (leaf 0x1161ed)) (.fork (leaf 0x1aa2744c895) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe214426811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22a452889) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1141b9)) (.fork (leaf 0x1021842f851) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19e2bc4788b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5a034)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1b235c2c857)) (.fork (leaf 0x15e29c4782f) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 91 [92, 95, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(bitC h 27 1 3 (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1742a81d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15623c45883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1da1b43284d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1822844e821) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c631c61883)) (.fork (leaf 0xde1a433847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023c4778d1)) (.fork (leaf 0x110197) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1141df)) (.fork (leaf 0x103175) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x620bc1682b)) (.fork (leaf 0x1762bc5582b) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd619c31843) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16228448889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d21c434867) (leaf 0x12789e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea39471865)) (.fork (leaf 0xf61cc3585b) (leaf 0x13583a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1101b1) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2dc4b837)) (.fork (leaf 0xfa1742d84d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de39c53867)) (.fork (leaf 0x15224444809) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227c4c821) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045f8b9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16e27c4c897) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c237c6789f)) (.fork (leaf 0xfa1d439855) (leaf 0x105603262))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xce19431843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de3ac7186b)) (.fork (leaf 0x11718f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021c43786d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b232462889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2844e88d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021e434859) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622bc56891) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722dc4c839)) (.fork (leaf 0xbe16c2b81f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x10e18d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x2023e478881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b22844c889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x202384688a1)) (.fork (leaf 0xfe1dc39857) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xea1942a845)) (.fork (leaf 0x1da2b45288d) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd219431825) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1a626c49883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61ec3b873) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13a2340e80d)) (.fork (leaf 0x10d1a7) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21a432829) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x105147) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da394628a5)) (.fork (leaf 0x1021f43d83d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x17e2ec578ab)) (leaf 0x3d05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee2e45b837)) (.fork (leaf 0xc21742d81d) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14624c41803) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61ec35863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1101f7)) (.fork (leaf 0x14227c4e891) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1121bf)) (.fork (leaf 0x1ca1d432825) (leaf 0x122894))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1e23bc678af)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x10e1dd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x104151) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2f45d89b)) (.fork (leaf 0x10218428821) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1de3b4758ab)) (.fork (leaf 0x10d18f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee3646b857)) (.fork (leaf 0x10716f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x6d05a)) (.fork (leaf 0x1131a5) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ce33c63847)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x11719b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021e43b869) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(bitC h 30 1 2 (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 44 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2d81f) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c728a9)) (.fork (leaf 0x13a2444688b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21bc3384f) (leaf 0x12b826))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1c629451883) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce1a433847) (leaf 0x124898))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422644b889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21dc39857) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1c61cc33863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13625449883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61d439863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x15222414809)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d21a433849) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da3a4728a5)) (.fork (leaf 0x10c17b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ba1742d81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1922a444809) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21b43282d) (leaf 0x12a824))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1422744c821) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19631461883)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de39c678af)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21d432855) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x15a29416825)) (.fork (leaf 0x1762bc558a3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd619431823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a224447889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021c436851) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d236464889)) (.fork (leaf 0xd219c32829) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x10d1e3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622bc48831) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f22e45a899)) (.fork (leaf 0xbe15c2781f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19e2444788b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde19c2782f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce324638c3)) (.fork (leaf 0xde19c23827) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4e89b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2b44682d) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda1a432845) (leaf 0x121812))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16a2744a893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61ec39863) (leaf 0x130830))) (.fork (.fork (leaf 0xe214426849) (leaf 0xde13c1780f)) (.fork (leaf 0x1622a453889) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc3b86f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ee39c6b8c7)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c64851)) (.fork (leaf 0xf61bc35863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd219422825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x102139) (leaf 0x1121ed)) (.fork (leaf 0x16a2744c895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23746a89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13a2540e815)) (.fork (leaf 0x1722a452889) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x10aa13) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x19e27c4788b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x5702e)) (.fork (leaf 0x1ca2d452825) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1dc33847) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762744d81b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1d6394718a3)) (.fork (leaf 0xee19c2b837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13623c45883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba35469855)) (.fork (leaf 0xda1942682d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x14227448821) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a631c61883)) (.fork (leaf 0xee1bc34867) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x114a27)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x10d1df)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x132834))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62ec578ab) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe61ac33863) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a224446889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf61dc3a873) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21a433829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da39471865)) (.fork (leaf 0xfe1ec3585b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x14227c4e89b)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xba16c2a81d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ce38c53867)) (.fork (leaf 0x13224444809) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1141f7)) (.fork (leaf 0x14227c4e821) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x118a2f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ae2644b893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfa1d439865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe619c32863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1de3ac718ab)) (.fork (leaf 0x11318f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee35c69857)) (.fork (leaf 0x10c16f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x79072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a232462889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e43a839) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(conC h 11 (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f22e45b899)) (.fork (leaf 0xfe17c2d857) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a473869)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea35462855)) (.fork (leaf 0xde1ac3382f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xda13425845) (leaf 0x2023f470881)) (.fork (leaf 0x16a2a4528a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354648c5)) (.fork (leaf 0xde19c31847) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722844c889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21dc2b837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xda19426845)) (.fork (leaf 0x1da2f4568a5) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe61ac31823) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1a625c49883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1b235c64859)) (.fork (leaf 0xf61dc39833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xba1340e80d)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21a432849) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x101147) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021f43d85d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1da3ac568ab)) (leaf 0x3d05e0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee2e45b897)) (.fork (leaf 0xc21742d84d) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d239c718c7)) (.fork (leaf 0x18622c41803) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e234467851)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x14227c4e899) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1ca1d432845) (leaf 0x122814))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16a2744a815) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xee15c1b817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x1021842c821) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1181e9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3646b897)) (.fork (leaf 0x10616f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x6a054)) (.fork (leaf 0x1111a5) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10f19b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d639c718c3)) (.fork (leaf 0x106a0b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xea1cc32863)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2d84f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c728c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa213425845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15629451883) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c23827) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023c4768b1)) (.fork (leaf 0x115197) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023846e8d9)) (.fork (leaf 0xf21dc39867) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe619c31823) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x12e25449883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d21e434867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x104a07) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1da394568a5)) (.fork (leaf 0x1722d452895) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee2dc53837)) (.fork (leaf 0xfa1742d81d) (leaf 0x11a804))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19226444809) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac2682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1c22844e899) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ea1d439855) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xda19416825)) (.fork (leaf 0x1d62b45588b) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xd619431843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d638c658ab)) (.fork (leaf 0x16224447889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021c437831) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d234464889)) (.fork (leaf 0xd219c32849) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822c457891) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1722d454839)) (.fork (leaf 0xfe17c2b84f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c54869)) (.fork (leaf 0x11518d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12c828))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x85)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19e324638c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12589a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13e2744d893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ce394718c3)) (.fork (leaf 0xee1cc2b837) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xa213c2684b)) (.fork (leaf 0x1da2f45682d) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ca19431845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa2644a893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235464859)) (.fork (leaf 0xf61cc31833) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc214426849) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15229c52889) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21a432829) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ca31452865)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1de39c678c7)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x12622c41803) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1c234467851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xda19422825) (leaf 0xced96242))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1181ed)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722c454889) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1161b9)) (.fork (leaf 0x1021842e821) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x108133) (leaf 0x10e1e9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be3646b857)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x5b036)) (.fork (leaf 0x10e1a5) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x20238440861)) (.fork (leaf 0x17e2bc4782f) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 27 1 4 (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742681d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19626c45883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023f4768dd)) (.fork (leaf 0x1c22844e821) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a632c61883)) (.fork (leaf 0xde1a433827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023c4768e9)) (.fork (leaf 0x111197) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x116a2b)) (.fork (leaf 0x108175) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619c31823) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a228448889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61d439863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc53827) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a233c6588f)) (.fork (leaf 0xf21a433849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ca38c52865)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xba16c2681d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee39c53867)) (.fork (leaf 0x19224444809) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ae35469893)) (.fork (leaf 0xda1ac3284d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x14227c48821) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023045f8a1)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xea1cc32855) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1422741081d)) (.fork (leaf 0x1762b45588b) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xce19431823) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1de3ac658ab)) (.fork (leaf 0x12223c46889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be35c63897)) (.fork (leaf 0x1021c437869) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1d232462889)) (.fork (leaf 0xe21a433865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x107145) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17a2744a88d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021e434839) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc56831) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822e45a8a9)) (.fork (leaf 0xbe16c2781f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a473869)) (.fork (leaf 0x10f18d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023c470881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xee19c31827) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1b22e44c889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1d639c728e3)) (.fork (leaf 0xee1cc33857) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xde19c27847)) (.fork (leaf 0x15a2944682d) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xea19431825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc31833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1341680d)) (.fork (leaf 0x1101a7) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d21e434865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x107147) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1da39462865)) (.fork (leaf 0x1021f43a83d) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1ea3946a8c5)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2dc53897)) (.fork (leaf 0xba16c2a84d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3a473867)) (.fork (leaf 0x18624c41803) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1d61ac3182b) (leaf 0x129822))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1111f7)) (.fork (leaf 0x1822844f89d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1141bf)) (.fork (leaf 0x1ca19422825) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x10213d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13e2644b893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1151dd)) (.fork (leaf 0xf21d439865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x109151) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2ec5589b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1da3ac658ab)) (.fork (leaf 0x11018f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be35c69857)) (.fork (leaf 0x108a0f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x72064)) (.fork (leaf 0x1161a5) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x19231c62889)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12681c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422744d895) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d639c71863)) (.fork (leaf 0x1021e43a869) (leaf 0x134838))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x2023e440879)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2b81f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239c72869)) (.fork (leaf 0x15a2744688b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba35462855)) (.fork (leaf 0xe21bc3382f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c629c51883) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1a433827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722644b889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023846e8a1)) (.fork (leaf 0xf21dc39837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x20230440841)) (.fork (leaf 0x1d62ec5582b) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2d45689d)) (.fork (leaf 0x1c619c31823) (leaf 0x120810))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1a625449883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61d439833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d21a433829) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e2844f81f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3a472865)) (.fork (leaf 0x1021f43d875) (leaf 0x114621440))) (.fork (.fork (leaf 0x109159) (leaf 0x17e2dc578a7)) (leaf 0x1ea2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfa1742a84d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x11e23445883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b42682d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x10ea1b)) (.fork (leaf 0x1822844e891) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a631461883)) (.fork (leaf 0xde1a433863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfa1d432855) (leaf 0x107607262))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62bc558a3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619431843) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d638c5586b)) (.fork (leaf 0x14224446889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee35c63897)) (.fork (leaf 0x1021c434851) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc538a3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a433865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x10f1e3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622b454831) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722d44c839)) (.fork (leaf 0xfe17c2b81f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239464869)) (.fork (leaf 0x19e27c4888f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x87)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1bc33847) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1762744d893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1dc33857) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xea1a432845) (leaf 0x121892))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x10e1ed)) (.fork (leaf 0x1aa2744a893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61ec39833) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x420740c815)) (.fork (leaf 0x1722a453889) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61b435863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021fc3785f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1de3ac678cb)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x67a167c3fd16990b3646288f28597373c13b8dd0854f0a9c5a542c7899e2ee426842c5968e2bdc40e42c18b0e2d4a15ec3170622066215bcb4f0926126c03b84db03390ad60428ad516950ace0c384c885632d4c56a8ac0855f2d0c3b087ca855b069439b87950e61084e1098b42855723dc5fd88fa8553239454888f2854b25ac15242a782ca24f4152c96f033d021604287f285472d1c2dc80a104c904c6097813103390a865a385bb014a0992148c5bb0b050a3e4898917033505965a5893902ca24f2146c37106ee0672145cfdd1fd907d60fa8e3284e707d4718426f83ea38ba131c1f51c5909860fa8e2a8387070c6a3425f8386351212ec1c31a85096e0e18d4084b3070c69f418d831a34e212bc18d1a6d09560c68d3484a30634699424f831a34c20e4c1c91a3509360e48d188497072468b424983923452123c1c91a2509160058d0a848707a465a423983d232ca11ac1e9196108c60f48cae845f072c64941d183a2320a116c1d1190107560ea8c7483d7075463941c798ca07ac0e38c56845707ac6294229967e1dba113cb3b0e89083e59f864a841b2cec319420996720b4a02bcb3d00ad081e20c8b4c84070b4445a8b4e83ef029c21e812083eb389c0008e2883e7083c5a141f18242009c09341d793aa275c0cd4031868200c41a441cf991632340e6c68b1689072668781a51a2106366968d2f0317062c3b38b470319062e5a1818a838b34745ce8d1e838734ec0da8d3c83831b0c5a4410399f633e46678b9681eb040c672400b801633d467281bf001607640f48cf501ea329465a8cc7001607a40e58cf501ea33dc66e8cdf199e330c65981f1194506fe65c8b95197503d66728c9b17123272005c1f301ea07a465b81d91952075c64c81d11912070c0e081c5039207340df800b1fd63fa460c400b8016309a0dfc1bf186907360e68c3e8393072462641c5838a31720e0c1c118d9070e0e78c7a81eb07a40ec81cb03a207546658ccd197232ec65a8ca5194e326c64a8c8318ea07d40e381c318aa315c6288c4501ea310a0facc650222317a0f9c1e903b2072c6708ce3199e07b46638cb5194e07c66498c8b170632320f6cccf19722e4465d41eb83d631040d08c4283d7070c62241e9995606c465641d98396075c64b41cb83b207a40e581c70386319c6348c6118aa315c6288c4501e6310a0f4c1d518ed07660e88c8483af075c0ea81cf18f1075e0e88c8683ab31bc0018c7083a331f40d18c7e839f07040e58c6a838307140e08c5a838b07240e28c4a839307340e48c3c839b07340e78fe91fce305a0e7c00b184907360df8c32839707040e38c58838307140e08c48838b07240e28c3a839307240e58fe71fca30520e5c00b184507260df8c30838f07040e18c46838307140e08c38838b07140e38fe51fc6304a0e3c00b184107160df8c2e8387070461b81c3038a3f847ef8c0e838b002c60e41c3837e30aa0e0c1c103863f8c7f08c108387002c60f41c1985a06fe59e8c2880172ce460d400980122f4c00541bd80122f4400541bb80122f3c00541b980122f3400541b780122f1c005400780122ebc0054005800a2dbc00341b5800a2db400341b1800a2dac0034003800a2da4003400180022d9c00141a580022d9400141a380022d8c00141a180022d84001419f967e2cec5ad419d967a2ce45ac419b96762cfc5ab419996722cf45aa4197965a002a0cacb270015064e58b800a83232aac005418f9552002a0c4c9b5001505de4d8800a82e726a4005417191b6001a0b7c8d9000d059646a800682bf234c003415d91a2001a0adc8a900050566453800282af229400141559142000a0a9c8950015053e3c48006829b1e14003414b8f06001a0a4c77d000d04de3bd8006823f1cbc001411d8e5a000a08dc72b000504663948002822f1acc00341158d62001a089c6750005043e3348006821b199c003410b8cca001a084c663000d041e3308006820b197c00341018cb2001a07ec657000d03ee313800281f3189400140f78c46000a07ac621000503ce30f800281e3001c30e800481df001c30d800481db001c30c800481d7001c30b800481cf001c30a800481cb001c309800481bf000c308800081b7000c307800081b3000c306800081af000c305800081ab000c304800081a3000c3038000819b17ec00440c38bde002205fc5d9001102f62ea80088177174400440b98abe002205bc55d001102d62ac80088167155c00440b188960022057c449001102b62238008815711140044099861a001204ac30b0009024e184800481230c14002408f86060012046c3010009022e17f800481130bf4002408785f60012041c2af00010206155800880f7069400240798342001203bc19f000901d60cc800480e7065c002406f832a0012036c15b000101ae0ab800080d305540004067817a0012032c0bb0009018e05c800480c302c4002405f815e001202ec0ad0009016e03d800080a301bc002404580da001201cc06b000900c60348004805b019c002402b80c60012014c0610009009e02f8004804b01740024023804e0002010c0250001007e0028023000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0xae2004c00905e50f161e18bb9078914161e38b870781140e36f8bdd0dc914065a287fb17be1fe20d3c1b509ba05f410e816b034d13fe2c38b5285fb0bf409444fd90b62d2227bc7cd168513ce2c18b5289e3162c5a944eb90462d1a274c81f168d139e3fb8b4489cb1fd45a244e38ff62d12270c7cf1685134e00088aa837306e455644cf94022d3a0dec1bd0bf110162028b4c8973100c5a6440188022d3225bc857169112d642a8b48896724fc5a544b192762d2a251c001057112860548b3f0d41127e49e8b4a8927124c5a7449d834a05820d0c1a300f900be0d0802e842b08545a1449b89362d3a248c491169d125e24b8b4e892b12545a7449989322d3a246c1b5034d08461088b4280e3000c038448b834a1cc2134c269168d09ae1358b4684cf099c5a3426d84da2d1a243ca03169d12065028b4e88f7281c5a74477837a2caa23acac316a511ce5638b5288e30024597446f90b22d22233c7f3168911964fe8b4e88bb2b145a9445b95822d4a219c58516a5092e0d18676846b216c5a441d590a62d220dfc0090c0504de5a7816d026e046411340c78496031c681810319f233ec682871319ca33a466a81d51972070465d40c7886608d467281bf0866031c0ea8cd7197a08c41d281cf045a07ac1dc822b189e2dd462841bf999e33540df81d4818f32e40638cba88b32d2442a8bf510ad113e5a98af706e9113606980cf0331112e43286890dc111265a1817b043a0862223c299009a0482222cd7d0fae35fa1dcc3b918c508d611a8cec86470c8c7d8443b86463eba219c23519dd073e0e78c8e874b0e9464f442d951229aa215c31b063e2a645314427968e029c14c8264884b2d143438423968a20ac3fb4421951629b40c788f8883f14e42968b5c86f33a641bc8e9a883b373c4178dd088333ba44b88eea882707c40ce408f8682023c1a144118fba08ec0cf840f800a0672206ce0d03da382a204cddd1bbe373c6e88dc3175a36ea1ffc97916bd0ff640e8b4687f3158c1de43eb9102214a1f4c2ed09a50f9e0c384d087cb0d245b9834487a729dc1cd43d1968a2d4c56288030fed085e10b8b42879f07b443d8b430a7a014c0f943cd830a060c5a3887b16850f2e2008bbd07f90efe54c835914c50d9e4b6896916bd0a7e5a782c909b6125a122c5c304c908e63ca879b033508be58f863483db2d2414f8885168507a65a18765066d07663d587ad0335072e29e83668393068431541c58f4e1e7c0cd41c3968a1fec5f687f6831b2d14569812b8e721fca07fcb470eba20a440f40f5824a2e1c095400b838a0efc0e1818d03a234ac0e48239045e002c0e581d903d2342c67c8d0d197207b407a8cbb19f6323436740f59926329c07a8cb919f203fc64d40f5996a328c6598cc919ba03d4678422f845e330c122810319b108e6122810304723374679800b1a190efe1d68d54838b359c6b283bf038a355a1dfc1d11a4e095c12f824d875a354a0e8c24d077e08d467981d10472337a1dfcd09046a33b46728d0719f62e6467c423583a2336c66c81ed03ab071c65f41d1838e08bc66241c7846a0efc1e581d103aa0ee40e343cb839e32421dfc3a519410ee662f805518c10ede70c80071c350ed672a80051cad0ece7318e65063e2d321d8cf1f08823c721adcf810a523e0a191c3231f5a0d6c7d5432386462d4a1d7cfcd037a3f3a121cfd500123f5a11cc22f1992090c1d281d9194908be11c83af039e08ba1d7c3a519450eb66a48b490f5e352a1d5ce4905de391a132c265168d0ea63a087f2874f05f410e821684272d0c110804704250e9664d80a919390e8e67c8cfb0e461c740cf43a19d263a9c7548e991d363a345e18e84858b2d1c3b2887b05890e7e0cf81b103390e7600083190739057647e88f702ba18fc0cf439d85860ae21cdca6b17fe29921ccc7f916890e5e7b284f11ecd0e565a58b450d0e1fca1c9c91b0cfe19da170c6850346246c34782e087232d2c1c68c03127d0e3e5a78a0317ee28121c6c93716950e2e3f88b4482932d0c19b81490f990e161c4837f03390df67748eeb12fe2d2a114cb43066e1f340c5814904510dd65a98abf18062b1a1adc59906b62d3a1b9c58916a50dae5a98af513922afa045c3bd01160f0a1b3c2ed09910d964e089c303350d8620b8b4c86b72b845a240778e1a067a018c34900622d3c24d8493012a01dc0ce435991c2238c0cd40558c9201545a1435789b613740ce435388e611c40cc4351969624f45fb893e869f24e45a5434d93fe2d3a1a5cf65145e3d9a19ec97b1302067a19cc97b12f226040cf87db16bd0cde3e58b4286672d3c26e816b092d0cc65a784dd02d61262197c2e509b60cb62698ba109990ca65a3817f04f6099a193cdcf04fe3742191cfab1f5a2b5c5a5431790d6215218ac9cd1396066a187cd831b2d0c36387871105e90c2e4a08b4a86131d7c40e4307886a2d32169cae905a50c1627b8b5c86072d0c10c8ba104250c067ca81b91f2d0bfe14c812a85fb2e1409242fb9d763b420dbcf29036e3caa17bcfb705ed0be61fe8b4c837706ec7e042f783763efa17acaef15ca2d7a179caef110e2cba178c79914d50b8635d867685b30ffc5a642d59eca137c7b341bb9f7606ec7de42d1923e0b42169caf316bd044e089819a85a324740cd421984322d0a08bc1170296)) (q (ReplayFast.packedGroup 6 0x19567af8579049a194e7b682d48ca322b426942c782fa137416341eb9b9e20c46e841c7968a13945f484e68207071c08181ea8c9f39e4746464b9afa1f7c6bf46499eca29047b3463b9afa08946bf46359dd20f8c77546338b860bb41de8bc50791183e0eb860e8c6313345db84d08c573d1c7ac4629814e0482313cd7d0fba35fa312c5c50b6e1172311cda51b5918866e788351ba10cf6774833d1dd5187e17584c88b6314fc5a143258b6213642664321864a0c840cc461d91ee2fe447c461b8e6e066a30ccd7d0fb235fa26bc4d909ad185e6e7883b1ba1185605483bc8c1b209c30644eb968e20a427546138916066a308c2eb065905360a683988c1f066c399848a8c1b20b45af460b9dc23bda03fc07f0341182677b8f088c0f38d42f78e368c0b29cc53c8b5e8c073d2c7ae8f6c8c03232c54888fc84bf3e2c29f8f8c849b0ee41d881bb0a6a093417b825e89af135c5ae45ff9056067a2fec681049517ee26b852f09a117e633e824a8bef2d1c2e18187084d17d65718b4a822b119c08a83988be7242c4838b5e8be3032406581988bdf080c5a545ed951629c453645eb84d22e7c13545e98192032c2d944eb8eba13aa238ca9708e1179e17789610779178e0ef8b9b03c9177e3d0879d0335101e21a80c5080d176e3cb87930335115e22b8455033111b64ec8b5308d917660c1849c8baf1e8c54c8a6286870d0c5d983468bab1cfc27245d385ca16822e8ca2b145a067a2e7c1ed096d0a6e149829b16b91736054869b0781172e01980cb035600ba035c2eb094501a6035806909e517265a985bb09e6171e120823f0331170643c885f096d16fe161819902ce118411f85bd830212722d9c46b08d206622d5c1db174a07722d0c21d044206722cfc03b044207821e9c79907a51676362824a8b3727144e3819a8b33231426945979df23b7475f8ec88b2b3d147ad45919e8a3d5a131cf391e2a098a2c6ceef1e01162e7628ede8b133b1476c45879d3e3aca2c2ce751d110ede73a8e8e87670edc1d945319baa37a2296cdd51bdd147628e8dbe8a5736a46df440d9b5237121d6c3ad1b2d0ed66ad8d74848f091c6b743ab9ab635ba130c251081a3a82128c22d076a3a2a116c3ab045a09441308e3c87570eac73b422d8a5608b42988e008a5714942968dea8a4b147c2958dd68a3f14742928dc08a3b147428f8daa8a3b0eb428e8d98875b09641d68d8484b3091c12c8d70848f093c1238d5c873f0e24481890d06fe0e7a208c7d9046610422c1c79d137a06943b087390e6116064d386aa8a9f2a8c3a6454196221d2a221cb2116190fbe5908776875f2c84327435b963e1d1a191c44307dd0b5e2a782d6850b17ac14242838bd20a0a0e3c1c70a8107ae0e38ce903d60ebc680424f838e093c1ad8cea86030c041914537860214da1dcc3b90a6d15e67b18f728aef3d847b945739ec63dc22b8cf611ee115be79f8f508adb3cfc7a745679e1a09ca2b2cee71df915867728efc8abf3b9c77d455d9d763b4a2adce951d55156674b8eaa8aaf3a5475645559d2e3ab22a9c25d1d0107d66fa81f48aa337dc0fa454d9b9a37822a5cdcb1bc115266e68de28a8f367c6da45459b4236da005c00b1b21150e0058d8e8a8333a412741c78a82071c6604541997a335a121cfc50485097e7e1824284af3f147e4424d9f863f22063c0c71af108ae0638d768017031c0058d7a83a308ac6af40c78a82093412f8257018e074469445418456358a29cc22b1ac1090e7e3824283773ee40dd43239f520c8a29bcfa7064510ee7d2843a8a6b3e8c21d43019efe0c021dccf7d06010ec67bc83b8874b3ddc1d242739e3609ca137cf1904dd06de78b81b707623c8a0dbc1b71e5d103674383b5875639ca12ece4504b9096e721825a84ab38fc12a43b39c7609421d5c26107660ed471c83ab1c950ed61da8e5887670ecc73341f59c1207d2124ce07049108c67018230876f37fc11642618a6209841db8dfd081a383a1dbc3b71c3914c66f3852d9ba614ae6de85259b4e147e6ca851d9b020eb66b68259848e3562127ccff03d5091e1d783ad04b2093c6908cfd048d0eb61d68d4c875f339c1adccbd19a5073e62881ce8517313c0e742438516090c1d78fd28487090c7ed428b85160d6c1d78fd086b7090c7ec430186023e4c1ad8f8886030c047ce43b987723e441ad8f8687730c047cd43a5874a3e3c1ad8f84874b0c047cc427384e60ec47934273836e3cca137c26f07623c92137c1b71e61098e13183b11e41098e0db8f2c84bb097413183ab1ca5098e1da8e6084bb0ecc737425b84b609741d58e5084bb0ed472f425b876639b212ac25504b60eac727425b876a397212ac3b31cd5094612882550756393212ac3b51cb509461d98e6883eb07d4128840d1c2d09461db8e24849309cc124840d1c2909261db8e22846309bc118840d1c2508c61db8e20845b098c116840d1c2108b61db8e1e845708ac12e80c71a4a0952115c3ad1aa107ae0f5825b04a2092469141eb875a353a0e7c231074a073c11681eb04560ee2288c7431689143e78982071e210ce64bf833887ff3ba4775837d07fd142e0d1867b0ced0fa65a68435079505862db83e88183069422b816702c101f60d180c1014201f21c9c1a3072514260d186bb07250bce0d180a500f90ae600082c308aa) (ReplayFast.packedGroup 6 0x2d7233fc9bf1595092e33f824a8edb2d7c4168adb09cd1dae008800d0b6616e40c284cc8ed329b45f98a628ecf2d1456a81c68ecb10d40f8475b839614f41768bc909951d665a28ad510de1c9a3a9c7b90f76119a3a8cef70e4a1bc23a7cd57076a361c6c4863b1ad20eaa24fc207093d1d360a5819e838b2d0c0e283368e97076443e86bd10b91d1e7798ef508323b542c447459166097a3a1c41516b91cf633d866a86f33a8c1bc86aa8a9b21f40ea45498a9a15246e78dd11b8e36ec5d68db8822b2d1456981148d4b0b9c21883bc8adf1b1436381d68adb070425a4413886a022c209402d969e125c0f181dd005a0d5a139c2730add0956139856c846308c412a422b8456362a303c0c71b1915be352856e84bb1a947a6425b84b6181c12e8e828e6f096c73f473184b639f2137cf0b04dd16c655085b08e5f2d14439466b81b619aa37cc0d90df11bb606f89d506b217bc269448189022d3a33ec6bd0cf919e648a86ec85172d24440828a8cbf2d342188313097106ce0d986788bab17545a245e78b8a179a2e0c5c116911676340859c87cf16e41f345a38bea168a156c0df05590c2e4818385121a06d20b7c15f169605bc185865e88ab1154175839c8e5b1cdc3c9848a841317bc10443b587660ed2395c09b024d1ca656a845c8e4f1cdc23347259e1209ba158cb5313ae0ac2390c647066d19865a9891515aa198238dc9150e351c7e39c848a88ef2b7423b471b83ae1bb656a86ec8e33117c2308198855b036406a82ac8e2b049c5bc81288a1f143c2b6438387061c545ae43ad84b20eb4187863b1ad11a9e77981b78d4e3c140db45eb8bd62d1a371c6e117aa1b8a38bccfb027a33e21a5cb4f1e823d1c7af8579077206ec33482f70a6a0d2c1d846098c1209ba38ace99070e3a6a335c3651162134a1c1ce9b07063a622c6ce9917863a6a131c58d04c516567a48f5f0ca615e47a083b90b2a06ec7b783b10cd51c265a484b708b207b443e8b4300a6048a383c7ab139a298a37fc8cb05511bf65a481d517ca11ba2fac5f516891bee3cf8a93139a29aa37cc28f0bf91bde049819c8c432d1c6dc841d0c07370c6ec43a79e1214d413783b10d4a180a193c3a716850b2e19382cb16b91346264808d09a10f3e1e683ce8813377c2048db91b850e5e31781c883d707ac310819e860b3d947b3839706091bd66e7868b1ba11bce05181a08de31a947a546ef85da1412288c121171a048a232cb4f0a221192376caf915951ba6177850482d3059c0b484ce8daf035c06886d716911b9e05383c28dbf21945a246d990ca1a2436e46658cca000c0ce46d790c6176c25a46d595aa2b2a368caf715951b3e00183dd03391b360c184c88d972b5423342c58152029c16246c99192134a361cb4704da2e141344215968608545bc82168d7721945a246b983da21ec35c8b46816f02bc05b8b5c8d73029c13246b7853207ca35ac459096e07b410c46b3968a05a40b3846715a62d3a358c15903c11abe431886903bd1ab6053812282db049402e812082b305b42888b4e822708ec0f8808b033903ee07d815902251aae7428ea51ce21612024c12705fa026c0248356847704bc04e8126846735f46bf82330476067232ec43d026b029c1de40778e1601da099c133026a2d7232ac0990339159e5a1817d043a08520dac1b5033d14e65a58ad50405097e5a5830b09610936126825f0ca909365a7825f1ebe15e41a5824c85171af411a41d1851635ac5a18d570c7607446b98d868a1f143c2b342638cba143c13143a584be0e920dbc50f036d0ece1458538845b181c1d941cf8516181c0e7822d1d1d0956303825484b7181c12d45538c0e154a115c28b04551aa614581d0818f0a2c06342518516181c0e782508a3b0a2c0e7851c8a3f0a2c0e7851e84c3073c145860704c23aca123c1cf0516091a292c1cf051614946f443ad8516073c1d642598516073c12c424f8516073c12741038516073c08145478016151a2a2c00b0a890ee612f83b88603097c180453784be14da1d8c25f076115be32e856e8adb19742b6426f8a1e09ba139c50f1e1e09ca353c65d1e751a9632e8f3c8d471afc360819a8d431afc36081d68d3f061424e469783321a5617583bc8cfb219433e43eb87d62d22348cb4f033a0d5c16484948d1f10246d18dac8d1b29c453a8b5e8d1720fc41d819e8d0f2d1441581c28cfb22043d1885c8cf7246448d819a8cf314cc0c181f28cef0f5c048819c8ceb3a641cf8e9a87bf297c25a43d787ae0f7c5ae467386320c740cc43cb87962d32338ccfb0e2633e2337cb470b86061c133448193721744240434b9eda3dbc1a58f551eb1194e12f8f5f0ca615e429b83b10cdb06ec335c53505ee19a22a1c1d914c5002e1458543001618ec6b4400b8456002a32ecf3508da3cda145cd1d051634740b68d1e85172d3c2888d1e84bf3e3412f865c839f0a2c02081ce8cd33f2c1214667888a355a332ca41147e067a331caf713922b2a29fc53f0a6629b2156c19b062a1d8c156466196a62be422e42039696080c344834e86172f74185465f82de057c25845d587322f6c2ea465d95322d0a2eacb45105217521cccb4510521cfc1cc465b9196289232cca990c8e23ca307c19b038a1d4c307414b88ce052c2734657930e2d2a04bc10d02121b6a03fc09700fd))) (q (q (ReplayFast.packedGroup 6 0x22145a648c187560c3a18fc31f169922fe05183bc8303060421344f989f23d9a45ec435117711341e548b9861e36ba436c7ab10da0762390c8810e4122de187852a916b01d413446359dd23bac31a81b4889f113c5a948af88760bda0dac981036922ae29587dc91533a8c41a8ec8900f36bc40348a796921dd643d877491431bc47d088a0900f36e43108dc3100d228e76a8ecf114522966f682308cab0c3c6d78dc286ef0f1c0308654807700ec1bb834491473b842b285970a1e1c942b886f111433d747b68537876214da44fc14716b92276053844691370b9c251434981520e4a1a3c34916ee0d1a44cc52914d913ee06780a3024113e627c84fb0339225e7658edd0e8e3afa44ac28703bd1c7e3b1871e907b027438a47e58d8a066c32181c88eaf139c272872f10791cce3998757091518de11f87e4875f0ebc31b466395aa198a449c0a70a2122464318b448e5b1d84396488f95ba2b6c5af488d8d8a0faa445c19b0d371a6c2ce488993922bd436a48878b0a161a442c417068121ce5a98ad508b516b61ac85ac87532d1456f83a88db7373c3f78dd08217042c36d486d86b22152434c1450db51d065a48799096917ce74c85f31d35194645e8650880f105c203472b8936125c2fa872a8dc31d042334105820a1b820c6cb450d120632433c68902572b7c095479f8cae0b623afc79f0ebe1e6a2ccc3590b311a7634e824a8b3322c44e0859890b722c42cc48598a1e15c242bc7ef03391b3e7748eeb0c6a1b3c19e4481969e039c076873f09011f7e5a788b30fbd215645888c709a5214e458834e909f373c6ec484b886a18a2424cad51689203e40786e09083040436d483d82b2078a41dc8f917ae23f241ccc01071920de481819e8fe320ac414860d1202067a29ac53505ed1f662c7859316b91f362fa8adf092509861308b4c80af015402b46699b261f62329c7f10cd10eb66c987cd075916563f8859486971fc41a5424d8fe20932303c7f10ca5161e7578586839f364c3e68607039d1576757855c85f73abc17d451d8f9a364c28e451f8f9a364c28f42478f9a091a292c7cd1b26149212cc7cd04b1040e3e68102861f364c18745479b26151a005cd930016367c6db41bb8fe206ea17bc7f105ed20d67578eb69063364c6ce48259b26366a411ceaf1d7120865a683dd16ba10a4202481f8136099a3edc7db069120761ac866a8b5b266432188f2806b070c01a415f96a6163c2d684f0812f025c152819f02be12ca219cb5309e22eac219416582ca1fa240dc2d9172610123edc6570fb520660b28116902b09dc13347718c821dc22ffc8290bfd204e04d812290231a2443286bd00ee1b942258041101f195c1a04787838212da01ac4e70a0217d43c3402f806a00ba395c15908cd19b614a81390e550be64cc865884c310d417c42519b263abc3e682510b0e1fd413045378fe214dc336446582b2133c6048464900f376c6d2852a89ef2d0c3238a9909ed113e4e4844e8ff72d4c569845a8073026403d819c804f009c01c83028ff3019402286f682f305e40b1849c8fef148c19f47f58b1a3a123f8cfb30b8a3ed22a2cd931b3a15120a7cdc9081105360a7814c8fdf20bc13e8b468f532d3418f81c1086a0b3a08bc7eb08961b7408281168c5f1ea40d78b428c3718bc30d47e988ce045c27347e582ce16f2347cb471b76371c34747e396a616ec1b944f381aa19143e8437396a60dcc27947d5969a105c3ea47e18de23d723efcb4f145611ea3eec53104591f6e02086dc8fb31f34119871707591f5e6e7827b1ba1180e13e8da31ba236b430147d5969a10dc3e9c0c509711f461ac861c8f9f16ec213424f849e1f3665c81c119751f2e6d78dc30f151f263988e90874f3bdc1d34401818a10023a1c1990ce302941de437397960dca127c24f020619c467246cd8b660bb43664029807600a40f0448b8f56122a1eec40b0e850d8e04e8362836b0f744bd81b4826b170c09a47c585da170c32e47c39692219422c47c19d320e1474d47bf814e0ef23ddcea707423a6474d878d1cf2240c37a87b7846237646f647b59d320c2c74d436387c60f121aec36306ba0d123d9c3b706f10d7e02a835f11e51d36211874c8463181c118422d8c0e08b2124c60704911546303855083eb181c0fa42518c0e0942130c60704c11ec639f80768f5f170c04f83c0836b06d40ce47a785ba128a3acc9c9152229b2026cb450d121d62017c0d3009a00ba264c2ed02c201d42644061878e01841de47a58b6e1714239447596a62b5448a84748f431af4432885c8f37270c38f46699d923b8c2b2850f0ae20ee40dd866905ee14d41d88f6d1eba1bc439287979dee165c3cac4191da9188e6ee8409083a188a3c9c9c307a51e4602980f489db13b4277819c8d171a2c5a241499686191c44081488f1b3a644868e9a8f17376c6d1852a8ccb13bc332478989523d523c3c15909251e165a2868108cd199627686648f071cbc2334745969625ac3a246938a462d3a285c6930a151e063b1848a8eff14f4159477d814e10d41de46079bf61cbc6fc40c78c0e031c3bd8d72818f031c6c5477b9afa35fc6b58ba91ad11de65a28ad50d12056443284668eef2d243bac7a30df91dce4df8b4e85bf0b7c25142b38b720aca3b8ca8d121223d2362c6c50d8e066a3b7c223043e) (ReplayFast.packedGroup 6 0x156c7538e8d10463a8c2ae88351dfe248c7d087790b3e10d41bb406b968a21943448b4f12761cac252877c80d32d3c5a18523066616dc7ba8eff12463e843bc859f086a0dda028cb4d0b6e2d142d88399082e00f4169816300d6058c1698b4516922d341cc803d097a105c56f85b70b621e8c31787ad168614bc5d0853b11de109402880c9063a02dc220842907ea01a418c831d17422d1456f85b70b62068c33985b3047e16f42e48159137e2264223406983b20d94458866b14da0bbc294833f10ca02fc33985b3047e16f40bc816900d205641cf814d022a057205bc319063a1e8c5a187ad0c5e00f420b85b70796177406589c10cd6215453682ef0a520f1c03087430ed60cfc04980bd0b4202bc05b81de81971e8c5a188ef0f5616dc0ec86c50346167433980a9047e09942e7886481932d245a6839905a6058c2128051082e10d425c406b91b2232418f88e308da0d9403580c9086a12e2064c1c111d217c42fe81ed030a09e205fc0a504820f04150826903de02fc0ef8289053502de1438b5c80a31e8c5a18ba111de14ec29787ad0c5e2d1401e841715be16dc2d885e90196032405b83190ce60fec31b823f0b7a05e42e48159137e29b4294833f088e21b40ec88b10cd6119417784cd07ee2d1456f806100a219943578394816f03244778417168a2b7c44283470a52149c53683650d02167405480b6888f2d142ce8785015224343574425969a0b4c1cc8b490f462d0c0b18b45007a2e84477853b0a5e1eac317841715be0c7c4618359068e149c0d186810b3a02a405b843509710a4e2e781c304ce09fc13b8b5c816f16dc2f480cb00d6066411f85bd04ca09a40ac829309ca09fc05b4279815208fc1324163969a0e6420b85b10cbe2d245a6839905a6105c2db87a30dd22d0c2978ba10a76029c062843508021df414c87150116044c22385dd094a08ec09985a104f21234138816304821a5a169cb4d0732105c2d8865f1ce2368c6dc8b45168e16c45a48b4d073212f47428eff082e16dc3d181d1104a36b431086e919ca031421a810309720c7c5a2841d15be368c34488650baa119c0e18425104e1ecc169465f91b2031418f8435097112f620b80c50cbd0e665a28adf169a16dc5a485b10d1221941cc84bd168a2d2443286bd096a2d245a683990b6e1ba43d1862f16862e8405384350f9e08fc12086970ce600ba25ec77d05de12f446988ef16861e8c46c88e10f86119c39c86a291df16dc3be82eb086a029c3e7823f04821134223869691a72d14432868915be119c0e1873911de234c40ec7ad103a0762451c9f913ce29b205bcb5d016e10a41e246e9927a2d121ccceff1b46333c127874f104a36b45a288650d122b7c2db8e710b622d1c6dc8621083a0e64343846703861ce441386e90a7a1dd45a146e99d0a1ecc469835911de0b4e4698d570d52031c2a288311b6215243a788251b5a053c2a885530ab637cc12487311d223a9c411855d1eea1e8c3d688c10a5614b41188e791d1a3a8c41a88f103b20d947aa88b10cd629b42f686e914ea27e44f68f411ece228c7d08acb05a6260c4bc8942927b21f435e83e28c2f21ec37e453196a6075c43943799d460de433a822d0c2e14c2494c4d7125124ee236845310e524e62d08302926f2d3c22987d9056d24d673c88ea8187030c499c0bb16b9014602883c68ff31fe4497813092630a7c0ce492f85ca1412495c381033924a63ec849a8c070c3c00286030465249e67d814319f110ee18083a5037610ec12b82f70485249621e88be92472d3c7a182d51145126e24d8b4e8dbb077c35886dc8937126c5cd84948a4321e425b441b8bea0d3a0dec5210b26106c14481bc9243219435184b48a9b1b142a64637819618da34cc6990b39227e67c8145113d247e125819a8edb1db45a2434d8bc6079456f8b4e83cb178c0f2815906990e7e5a2839f02961a2231bc5f10e3218da48ec29916852446052867290af09ec42b47519b9e374430b8f6d04f61d447ae490f835218da436c9b710da23223e9c4350fa524360f7826492130a6409046279b7637643c586270de9241e1168531120b373c6e886f504fa09ec207411b8236119a480c7250de2181a200c4350801232653588c911b1225610f889491f709747ae48f7838210d41e5420f80aa083a477c8d311dd23c64db88d310d923be1ac88d891a71afc1258801096d20de74c89071d351b7639784668923125c5e584908cd3333c6ab88d3061e0014334430b8e320e72076cd570dba0c2c11680ed01de14c41d183ad0a550c2e6ab86dd1d4608b474c8e9b0a620c2c295871707591ece74c8e9b0f1a20da313c627061d1b7673887b2820b041436e48c19aae2d0c6b5863b11811aae41a858d0d5523ae74688ce91d307040ea43e1886a22fa1ecc3d907c22d723a8c6cf0ea1082e6b5820b1ad1239e6f8824891cb3d942768f6687c7219425b41b587c606d2442c03d1109237e21a84b891bb07641b28a6a8d2b16dc34a81988def1414028c06100a21bda46dcd87104923665338c0914c5235e29485230ee629aa46ac67300d5234e6678d57061e0eb430c83a28c933d0476a8ee10aca143c5a78ec90b2e3b743928f410ca61bc47b28f670c920d2c27786cf0d4d23462088d7e91870c7c46148cf9d4620d2466c29903ed232618f85291187)) (q (ReplayFast.packedGroup 6 0x37946ab86a9018e368c6d88d6b1ae62d0c31d88db0d1e239c398800b0a92095c29e8e851d2215542ae8dbb1b5a370c2978eff168e177406680ab110a0b2c1aa80b706d90d566678dd906aa093c45288c11cf214ac74687dd0c4d18de5a382990545189e2c2806a8c0715ac260c77909250d562978ba1169e114c5a385b90bba033431b84ff0f1217d42c787d9060a0a6c0ac835504d9107e7428da3168e16e46dd85c90d1e36b44738dc30e623a44753841f1b76368c6d68dc31d0a2d3c229886507e2229473c8e8d119e18dc3c4872a883f373c3618dd9098222947aa8e7911d618da1f8cdbb168e189c301878a87171a8422c436d969e114c5a385b90bba03342b48241047e1bf4395803503da129425384d704ee128c1338199013600c415b435d969e148c229868910ca2d1c2dc8de50bba39c427f858f00863a14746835d016702cc395435d8bea2d3c5a385b9019a0b2c3ec87dd0b0a01ac31b8f550f12130418286c302b20d5613b838a808722142ee835506da0d7420f828905fa01044344031806204fc02183f105f91b36344886511b22384204c12b124102ae20584b901560d1a0f7cde51ce22d2402884190b623dd46ab86a9018e002c3358b4510ca1a24034841d19ca040c1da87751686230429e863b1d0a236c6d98daf1dfe15246e4840904ae239c3988e910aaa368c20687bb1bb215744528e791d1a07bc34488650cd6234c09588c50d9907be5a78f4308a6148c16a872b006a0ccc3c488290cea233c2f4855f0a1e15c40f787ad0e3618da0f7c41d10ca379420c86fd096a20143608db90e3614ac7d087dd077216140dd858703dd1b360ec89208d3b1ffc3fe466b8d7e1a721aac31306aa0fc41a3465f969e148c3fb80b5126d051e4688d7c828b33ec67c8717028e051449b4637969e0b547a185e90c6e157c42c463785aa3e841dc81bb048614d41d88f6d1eba1bc43928ef71dc63b2475f453784ba0d2c7ae82d51eda15e429b463396961f9c40c428985122d32304c011001a1b32300c0d701be1cf22a8c9cd0e65096e2a8825a83eb07d412d45538aa2154a12bc1f50aa506ee0dd82568abb208c2ae45e990463b3a2eac8231d9908ae1158830818f031c41842499be609222e4cd891049025e04b8b4a822f1f9c08b45bd917a2d322d6c8ef168d15362a68b488a8b22345a441c7838e1d5a296c8df169908ee11d8b48819303245a4440188022d321f1c3e31691149e4dd88548a4b244c42d44f381a213ca27cc0d70cd512f606886f88923036c376448d88da276a1e8c3d116990e66438839880d301a45a4446188c2243a0dec5dd037911de4de871e88cb206c5a641b383662d0a113c159044d111e44b8b4a8073019c01c439f8de20d2a116c1590d3d064e0c9822c860b12445a742db90f612da13ac2db094508c60988124840b1874300805508820482017c31d005d03b67488b47053236ec6728eff1ce23dd406685dd1bca37b43dd8231104639e42ae8e8d01da20d476785bb11be10d405387650816048475f82050ca6099c1cf8275060904ae0958b44888708fc12086728877068c0178198884b06ac201c1a903310fde292822c87a30c4c3ea402f835600ba1d3c1ed0df90e7e27c8f648733261423b4395827a204a1bcc73f0fe50c3e6f288a485ef21ec42e42d384ca017c1364289840e100a13cc401169908ee43d81d483fb1f6c1a241ef84863b2c17b8ee3074d078e771860883bf22b425941d1919616b2076cccf01da1f5c1bc4197861e10320c9cda30a4905e63788f471eba3d647b68f69076210ea0b4c9b7169d058e0f18b7103c105760e88824822b10c431940bf8e9e209205bc46f17ce12d2035cea5106901a635e887d07c501465a48115169a2d245a28051169e24ec03480b7169201445a7852300d200f45a68417110a0cfc5a2862f007a2d3c291893b066616dc34488650e56129421a83e10dee01ac33940b7968a02dc5a380be829b2194237411596a62d1443989bf08da2d3c291833315aa11744e489d50c4a0ac434488650d421de401a846702960a7c11381930e92110c08a885d07a2065c58441158f4618bc0ec8b430b3e17f40ce80a910161fbc2e7866e81970e1441d40bd83da11ba05bcb4f0a46221420b803d067e0ccc2db80c5017a1fe40658b43016e07fc0fe80f48197219443d846e817b21f43d040b7807a2d3c29180c5086a02f40f781e102ce19cc1f080a305ca02da05ec435018a2d3c29181130476028c33981670b3e24c205bc1310e2901ae0b381e080d301445a78b45169224ec5a680bf00d639c46ab86a9018e15144188da31b621524667824f0e9e20946d6814f0aa2154c5a28b4910ca1a240288b4f0a4624ec5a684550b6e2d1c6dc8621083a37cc395803504921e24252882b10521cc405b8b43118214f42958e850a5a1ecc74882310ab63a9c73c88231d1a15747518835017a01a2064c6bd07d502fe5a288650d122d3c29185b70e5612943be40bd835606a41f08198816f21ec37e406b969201445a78523169a16dc0358b490f462d0c29e8e85199e093c460862f1ce2355c35480c70a8a20c46d18db10a921d3c4128dad029e15442a98b4510ca1a240288b4f0a4624ec1998b4d0b6e3dd45a38db90c4210742958df30e5600d429682490f121294415882904621cc43d98e791d22) (q (ReplayFast.packedGroup 6 0x1d0e39784b4859f070416743c98b860f2239fc199089a013c0b6473d86b21f92030c2ed00c10dde1bb83570ee61e9239dc09d078a0194091473586ee0cb209ac2eb0269185e2ef86168e67076425a43d99686085c26885a0800f25e41ec897f000d04be097883c87ef36ec1fb472981422422381c0a90e06048238fc07b00ea099a213cb4702f6109a16ccaf70b8a2d1c053808a80f30b645a6406f80de01e4133429786ae135c0238297027e049229bcf550a6d1be62dc82c0848b2d1c0c382448def195c23246a5814a1a92261c4c31ea91bd6171837106dd1bb60bd819c8437168410d42d98be20b621c0c9bb0701117639d83a487531a241d444318862014c0538299089a04b21cacb5315aa11720a1c39502851ba643582a18d4612d2146c72916a502f605e812080970674146804b06dd07ee5a3824103f207ec15046e7851e222a366c86308dd1b0e5a382990d4913262db84c8873f21d4237415182a201c212acecb1e82111c76e81b71df21c9412a839e8d4b2d1c2dc869d830e0992304c5bb058109be2db860882f33b542238597036e09bc0bc469380a616ec46680a70d4a1132338c8630aad117622e8c0d08b519b656f87390d1221943f94113818a0a6405384350225155e25a8be708dd0e2e1c58b4483d73a142ad85571d323a6c3c68e9112061cc40f582499bb20922334c7630f0227b4512465f95be1ce434e879a83a71b3c0e941698a52148c0b48a6c8c6f23540cc46278206339403443af875e083a1bdc0e70e7e0dea310c91b0e95050e0a1819c8c271af41f14603923624640ec8abd14c517f6753855c8b331cbc3a645958fba10745a2459196a6114c2db82c08a4b2d1428e841d0fb9141e2f186b10f05140647f87f0894f1a8c1f144a583820fa2251cdad0c41126e27d819884871a8c3e1422d9b7208b45a341bb8376090a094c09d0251078e76481e287f70fec5a244718bea2b54219443b913e33ea20fc2ef11961df21fdc68910ca052a0f4c1e916850fce2ef8612800f001c5af43f18b761b9a0c0cb470b7608fc0c043a58bfe14021c5c68910ca119a1c1c0af126507a62ef819b0c8a21ec0f4438191621b221bdc5ff0ff90db63588466846b2d2443d823486bb16ec338435587e2213a1a3c62111490c065a2886510cd0be64e085248517219414542cb82060eaa14dcea70ba909de35187c284bb270c39a8755091508de467806b0f1a161437a87dc845b2d146d1841d1155008e283802284173d247ac8f6f07620c040dd8243115e0e947b48f6b05aa3d042c841d384ba098c2ca414592522d3a088cee31ded03b65a1888105f2191c4628337023e1512066cd7d046e35fa05ac6a10f8502ce5a3802f0332026e120863680b71fbc40f8b4680632bfc238402396920144066803103822d145a685dd07f60fcc1a380ed0f462d0c5d08145168e16e404d857b0ad2016c11f802310ca1e8c5a18b470b9e2e8405a868900020b7c25181d9094a17f424d80a9038602cc133827b070207ba011c1990876008c021820a813700c45a48051168a03b45a687a316862e840a28b470b7218bc1fd83f3068e02d42ee80cd05320994088809b06061684110821f06f602cc32f81d3126d082e349834083df09f40ce41458c5e19ac0ec804300022d3c06780d30332114c29180c102ce15a424940ed90ca070425a40ab8bea097a018cb4900a22d340f78b47168a219434480310c5e1e8c5a18ba10156110c0a28b4f08c218dc33940ab9ce22d346f28d570d52031c0288b4903de2d146d18db100621e8c6b58d73168618ec46d868f11ce1cc4005854904ae14f47428e910aaa36ec6d68dc30a5e2e8431787ab0d1221945a385b90bba16c406680ab059637640598b4f1e86114c29184610c0622147d08ccf049e2304295872b094a13643c484a305361dbc076843b060626640ec835900aa0b320a2c443063a2b7c02181a30ce616cc116846681671a244328b4700861afc2fe80a90525010e3d5859903b100c65a480511ce22d346f28d570d52031c0f78b451b4636c43448865168e36ec20c85b11eea1b345a783550b622d245a68b4500a207bc3668b4f1dfe39c46f28d570d52031c0058da31b62152412b868910ca2d1c20c8f750192339408183b500620c4c1fa842b08863a140218b47088635a41058ba108c20a8c33940438756172434788e70e623a442aa838b169e114c2918333168e16e46f285dd1ce2033427f858f1d7e0bec20f8e991d360e0c336838480632d145a680c90b622d240f786cd169e148c34488650156010c5a784530d1221945a385b90bba033447086fd12421cac01a81ed034a129425384d7094609dc36182670ad2090404d819900620d5a021c5d706da0e2c5a7852308a62d143448b4910ca02cc5a68b4f0a46221466780ab19ca07bc6dd8d570d52031c6d18db11b8e2d1c6f285dd1ce203341658ddd11ce1cc4021825919f633e40a1814480872d3c5a6845303de2d1c2dc84ff1d7e39c46f28d570d52031c005805116922d146d18db10a92095c43286890a4602ac2c780431d0a3a442aa82fb110a339408183b51dfe36ec20c8f750b9219a46d687cb0a56370c45287bb1cf20d721aacb431ad62e8429e863b08c235cc74288db0d1e36b44738dc30e623a443dd8355088618dc3394355969e114c29186031ce2) (ReplayFast.packedGroup 6 0x6fe14e85b50bc206fa033c717124e103c1d1401d9392019c5a5801d12322124368401d80ce1aac5a18b4d16961a4454889c900ce180c21a8b4b0d222a444e48067003a070429186bd0d7e1304351854303b215f42ba856b0bc217743b1848b063e29ac0ac89f90f0a126420586b7122a005414b46b793921b545a24603969e2b44368860301f611dc5a246ab90f61e8c37e46918d96130647b8b4c884f162c3a341e996862a740f4406780ce1b2c0e08b4d06360982039c04705fd019e0338b4315222d1c0e08b4d086a17dc2bf87a90e0e1af4351889d0002171a033ca9113922d1c05385bb003a07043d1880f14d60c7c4708b4d04c210d420f857f0afa15ac35e86bf17ca1bf4351807303da1ae41f9876104d61d940ac8a25098e0f2403389ed0d2100765a58b4d003a1b2c47b401d8982007457a86bd15ee2d1c2e28b4d0efa0bbc0538be50d7e2aec60681c1152201cc2a1881f101e1da42488b4300a206bc5a185bb05321d542094073968e029c3d488e10afe0764213846f168607b403986b889832bd435e8af7168e17145a6877d05de029c21a808b17ca1afc55d81c111ee1b2c2bf857d0ad62d2c26088e103b211bc0f681f100be0672260c5430eb213e4248852909810d4e5a7801902d60c1401c88b485fb11b44e487b085232d0c29e81870d6e0a640298788808b1aac467402b8056011417e4015813a1d2438a4011968a2d4c026836a801b0054006801116a60d4c148406b919e01ac3fa85848d6f2d0c029853d0d6d01c603886ec85d30ba43bf463d944e06e228ac31b0bca1452316c62d0c7913360bf84dd0999225e1458b448e3b33ec67c87170e3a1ed2448cb4510c9223621a8126911703c434548898b6214cc46c428d96a624541464883805e06623e6c78903e50f5e5a48865168908f611e83d68f4f26fc1cd4721968635a4222886c8ab3188c47345558e422d0a282cb4f08a20cca02fcb47013e017c1354217842e2d0a259c27b10490b762aa85590fea3a42048c2dd0f4e024428243ab849e0eaa1bdc7cd096503d6432868915be0dea074c0e901e91f362f787cc90ef17742f08b5c859b1a6c1ac82cc90e3003400a830e8ebf21ec3af84a688fb11f424181628d6f2d0c0c386b686ab0d5445244a38f862d12187c4a3061d021e0438091078d128e2e384a290db35cc46d4079969a19cc20b807890d33794473447b88f62d3a433c87f0c1921663588b4515be0e2a166c999059a1b9a148cb530bca171c148426f8a7a09ba11bc3b7046d1ffe6e38ddc846f216411b405f80be019c1e146e583b2216a0bac17504310e3e346838e83bb1b943ff81dc88e717142dd8472842f05ec10e82168f630a445a94119969e270c08c84ce890f2d0c0c1853d03e511ee23d8bed090d11de3d58476871f2d3c56f87df0f620e3a22dc45b16a5216e1ac881e901f1e8c5498a62804b2d0c11085e3004a0c0a302c60505e1145e294851714d50afe372880e84eb0afc13a47278e4e2d1229bcef30e4a06dc1398536882335fc6be8dcf1ba21b6c41f8410862f2d243cc83168d4b1a945a348598fea233a40dce8d119e206c74d440d9b462d146e1840d1b76189e31388c08d2f170c34b4855910207b443d81f7168d213e38c8199108f0b0c44d483d8d1207f241acb4910ca12d2418c4c71ea920a65a7845309ae126210bcb43042e2df410c482796921e6443e86cc80c72d24448855680bb01740318266887310e409944a3968a368c251445b937e116a150c2a1169120965a28ad50d12139a051c0a30ec9116e569845a8d072d14341868683cf08740b581e68c7b18f40e448238fe619d240fc9c91522298a068c0d701a2150e4e48a910a85206e467823712063a6240cc0a901fd0be647082f89027062c0c383fc8f9f21942e7464790ca1a243e7844a855f2d0c3238a9d055d002654d899f00111b9602086e48fdb05ac10e816286d72d4c33d887285a32d4c168836a85270a4c5a3422b845635f406386a91aae2e9c6bf420d80820832076c0ed169119a64de86688c671fb431943f381aa0fca0a1c71302851cf60ec873c8c2f185c5a447338e662d22374c6e91691129e2538b488c1318245a9437b81e20dea1d2c3a51689090e1218b48901722f45a641d181a2074216ccaf505b11d563aa8b428ce319c45a4428b85162d220b4c51b02d102d605a8b488eeb1dd45a447ff8a36235a3fcc91511111a7e235823f0d3d116e5a98473180a116a15cc31105711c0e0f687028aaf155c5a4466b922e19aa34dc9170d35005e00d801704651fce00f801d04651fc65a488650aad09960f6887d04c91f9e14c87d88fb7170c19745818b02211a3ecc0a70ec91f564df87fa8f9f04140b242bb85761e9a3e5c24316911cfe21b873e8f371e6c5a247bb886e014c0b6479b8d06108a0e8ca9103a1184e3098b488f172d2443285568f132e941084785838212e215cc2e905710b8e2d982e30efd1e0e5a486bd0f851b2e2f28b4c85bf0aec16f42b7969e067416482b682f315c40bc43e58d962d120fec3e503f91dce5a185a1033a05f410a476b830e0a641384757805606723aac21d02f6085a039c07304d51cd610e82210b420b9439a436790ee220c1b343f38ec20fca37cc6f916a51d3e2dd865c8e93019402e83c28c4736b43478dc90c451b865a2886f0dc1))))) (q (q (q (ReplayFast.packedGroup 6 0xcda048c0a1007a1c5439480e1026208040484559929e18244a385f5096111e62fa846682c717bc5488a630ed2175c0ec862f1686231c2d084d302c600e424484790c11123e01e85230ce62d2c189831b1522110c18c85f100fe068c18f8417136e29b453b89f714c6175c0ec862f1686231c3f684d30b7215641fa82f90226029441d808b070a067419f848f0b3d15661b980391695154e31d88da8a8f18ec45b452b85321ab21edc5a1125e0f562d083d507b61dba28fcb470b8e1b0a289c5b705da2492286c3d90d1d140628085fe866f1ae419b4295968e0a5440a43fd8b8e0ff2203cb45169a101c130846503822d2c32b864687fb2d245a3887b07f9142e5a2868915be1b8224ac49917661252276cb43168e246c17384ed047e17da276cb43005e2d1c0d1819909da2d0c48d82e7034619cc569867f0d02246c35f83930152252c361857f08ca127a276c435026913a6359869e8207040c46d85c90ef60b2a267c1e71ae617243908d57059512960f3849b99ca01ba0fcc54703f1082e1de83d90a92082a0ffc3bd07b2152408c81fe892f0ef41ec85490d1e07fa08dc11b169111ae75485d488d33aa42f4443f9d521572216cea70bd10b7639b82dc88071cdc74944018e620b721ffcddb114908ae1158db087e708ac6d9400b8456002a063c0c71b610f660638db2877b031c00543ad875a14aa1dac3ad1b5d093e12783b48767093c1d9410382060ed21d4c9190c410e863f5863287031d7c5a443778d9a2d2215ec2bd109d037e06f83f2835706ac5a4433b87522d12193c9cb0ae90c463d1842c837f10fc0df43098622211a173c7d516a503060d480c084c716545a4425d922e142a0e8c0d503a108c64898380845b039c4454211882e10020fac1a30629072e73880be83571b0436b40a39ad608ac0ae80a31bca07d447381ab0c4e072a0fcc54903f1082e0fa8da30ab107fe47381f483f315640fa41ab9b661a3a05fc1ab1aae1aa406380bf1bca095a0d5c1ab018e08ac1d98d6b020633945a4878f0d7a220443584fc83cf040c1d941cb9b6636bc0a741ab9bca02fc12b4179830e1d6a08ccb471b7210743ff40bf801615246d18db08147002c6d985488123148c0f3408786d62d2a041cb4900df21f4309405f9e8227e47a1404d809a22043bb404d9236246430b8b470b862d3402689151232246c30b8b47014e2d242ef86fd03da300c0458b4510ca1a243e187cb0ada1c9c09584670f0a1f6409381590e920674037871f169e14642868513092e0cec283404d859e1f0c5a2403980722d2448d89190d962d3421a831b059e1b7c39940399692185448a8b4d0a3e10d455d8abd1806246c48c81d90f4a017c48c891b1806245455e87a503b218545a68abb00720efc0d2802f05ce0bac40581990afe1a9430b40399232246c0ec8039003a12d44328b448073246448d81d9122a2d3428f84350072072c00a40399232246c0ec80a30c2a060c01c857d08d216f201cc91b0c2a24640ec80a3030601346ab86a9018e147c6728103017e36cc4608daf029e002c2a48abd073639c42a989151bca239c39882dd169a00bc5388a751eaa02447428f75086a2aec77f8ed518060c240438ba1111207fc2d6835909f6097431b81990d2a17bc041813508aa184405483c71d7e36e44038f4105f6229473c83a11d1a175477085650a1e00e40018019067a1f0477b88cf0e4a3b243788edd1eba3bcc2bc81b70416098c2c48587045a161201cc8e509da00e426781191b9e1ce41fe84e91b4a21fc43a852b0fba01142c281790b0e17cc41987b2810f2d3421a87350d52031c6d98daf029e379447387311d22002c2a4855305ba3d546b5863b1eea339477f8ed5010e006400d8927008e06ac3e08211026a11543088ea7168e36e44038f410c063afc2ae85d5114a21fc43a8ee11cf20ffc2b28ef71d1a143c39288cf0de23b247ae8edd0af23bcc0db820b04c616242c385850a4a333c0628230810f2d340178435064e05f40fc819d09f6021c31b4327969a00bc30f85ad0396202c0cc857f0de6073437e8b451242219432f4309922a2d3421a87350c2a028c6018303008e0c2448c891b03b222241ac830086130c9c3b982e506ee0cb202fcb43077e069417382eb05ca202c226857f0dfa185c35c8b4700be05fc3ec819c85cf10d43be83bd168e02a443d8308830706940c181a908d60d6444483d881472af448c891b03b20e6c2948615122a2d3428f8435169e114c017845503960f2c00a856b0e6a0cc415b80470146100c18141cb838212d435d41ab886a084c02381a90356126a048c51f169a245448d891903b21aac3498b47086a1854029869109f62af41cd8abb062600bc0cc884f05ce2d3c252857d0122072c0ec854315221b9447686688397072c29e86b6894b246c48c81d9094a21945a246b782fa012a355c1a510b609ba348c09d0e92048a30acb4903da246448d81d90df9180e25586151025176e3978556855f2d0c3ce82ae82372d143f8868910ca046a28fcb451692246448d81d90f150abe5a18881055d03060c180c087cb2d1434483e4894b129425a404d809a246448d8b490bb61ba21fbc51f07ed16d67428e8d008916564318740881f10dc207457591c21b22245c0fd108110b643d86fc87ef16541fb440f80a61ca214eca730859) (ReplayFast.packedGroup 6 0x8a03ec5a102a20672038c00708da110c33983190be201d45a4821107ea015c02c8b450b7201fc0d182f3039a01c43cc87ad03ae0d9401e862f0e6a13fc5a785f50a460242038c443030e16e40528265168a0532003c4430ce60c642f88b4904220fd402b8059168a02142218673063217c403882f3039a01d403e80070b72015c5a482110a462d141fa807f0f3200f431787350d5e1ac405785f50db902be15a86f8810b219405b407196920c6c10880070a4601f403a85b900ae061c2fd867316960c7c22183190be217842ee83f500b201fc0d1841700e2148c1e982f903b200f444483e7090a176c2d5407180e21e643d687ab03b20a3c46284d3007a18bc2f788950fda1fdc011814509a224aa038cb490422015c2218673063217c41fa8059168a219405b400780fa110c189831b0ce60c642f88075169208442f085dd07ea015c02c81870b72068c20b8b4f007a2d2c0038b4b169e08441fa8b490ce6068c18f803900e20764021860105de0d72038cb450422110c33983190be20fd402b80590fe1001e27f800705f20764052826503aa1af2003cb4b063e2d3c2f6807f06ba029417283c50176168c2d385a90b4a0b5c19182850412001c05283c501760bcc0e68b4f07a601fc2dc8735168a2b7c0d1831f03b218bc4588085015e18bc2948a4d112a01c419f8387070502be29f847b03ca0f9c33284ef050e1a1c06585ea800f222446c839b07ce2a5c2948a75067e02bc05c800707d9032e41f8280810b1cbc3578529069901f65a484430ce60c642f88057014a06840e68453169e2d142dc876b0d86219403e40819d7e2d2c7aa865280fb20bc0e1405980fa028438a80e280af08441fa831b169216e43398443063217c403f8313063e2d0c54c85d70f462364533846d169e14a45a580cb00fa02840e6805700b2015c2218673063e0c6c5a482111686175c03e81cd0ad602140ad815508361b4a02cc0d70df1015e339831f08860c4c18d831d063217c45a4821107ea2d0c2eb87a31532299c46c8b4f1696032c050852908da16e403f823b03aa07b413581f1024e1444151808100aa015c0c5817f00b213840988413056e0a0c002861d0b1e0a04087868a81af2acc06b81ed10f6213413581f109ce09ec15b40d788de224206ac331056d02161898b4308860c6c33983190be201d42dc8b4904220c7c2eb87a3153223645a783f5168a299c5a580cb00fa035c32280d5039a0284294846d034613fc24685f513be27741f7835b01c207b443d884d04d6049c273808504f6056414f813081c32d0c3d18b45038a08a41bb8809026e139206bc46d168a068c0eb819b09fe04742fa808510c9032e5a187a31532068c44083eb0aaa052407684f70ade1b1c08f835d032216440cd80a505e60bbc2fa815b02aa0f140e686590962106c4cf81950671030e3e68b42817f368c5a287b707fe10746dd88b681231abc1b6407b8a46141a03acb4906360c7c03a8b4300562d3c4db85d680eb0c6c0158b4f136e2a443398443063217c403f81a3063e01d42f085dd07ea298c3b48a6d16920764294803d0c5e2d142dd80a505e62d2c0e68adf05f20f0c1ea86dc80eb0c642de402b80562d22038c31f06ba0bbc41d88f900aa175c03a402b807a148c189831b152219cc22183190be201fc0d1831f082e123c038833f005616ec05282f3012211b44e489cb139a0c5417e84ff03b217841fa83f90bea299c1e182ef015e01ec1c2838702d60d4c06181e90a9a087c19b4091805616ec291803d082e01c419f831306362a443398443063217c403f81a3063e0244291831306362a4418f844107ea1f8c2a185d714c61da44638b430c5e23f43f6838481230d741778a630ed2175c3178b430fda032c089407b907623e402a864500eb1ca45a1402b8a4600f420b8071067e123c3398b4b06260c6c5488443063217c403f81a3063e02fc291803d082e01c419f81bd06260c6c548867303460c642f88443063e035406b81d10dca028401581d111962a4418f844107ea1bfc47e835f06e619141c385af01222d0a015c02b06fe13cc48e820480570c6c18981d10f5a148c01e841700e20cfc24781bd0ce62a4422183190be201fc18f802b033a05ac18280b900f601d427a8a630ce60c4c0e880a101ae03540d183190be2110c236849305fa17842b1813304d21c540f440bf862a02fc465852310760e141c4816b060a0d5a05fc0bf07ea2d143fc83730b7102fe291802b014202fc1c2816b060a0d5a05fca91040a0a642eb8b42812310e417f4071891e3d0c73885230ce62d2c189831b1522110c18c85f103463dd4742831f0bde0b24195855d08da27244e5831503b20bf41fa8a671dfe01c4465807f007a148c0e8807d0142073404886450ab20aa2048c1cd168a2d0c2d0871501c204c40b581db10c61ee423c860880e3068c4e581d913923e8418a89cd08da3a6475f82c9007a148c548807f1daa0d742dd80a505e618245a28da30bea122423f8f6500e2379405f855b05f6068c2a28645012233946b481e90456133c6dd86231b5a370c47387c905363b842b2850f040215c432983b9119e06ec74685351cf20ec43a887b680e32d0c2d083370fca153436287bd03aa16ac0f0826501c207ec038455d80fe068c18f8162866f073438a80e10ea6076a100c8311426)) (q (ReplayFast.packedGroup 6 0x1eac16841b9968e054c42b88428187131425d80c28367070425a41918636076a0c1c857038505fe180892082f30f4c3c9831713821a8a0bace7902bd059e2fa8159092901c63cc84b50dd21afc4e5807082bf39c40af41639cf202da038ca9100e101ce74c8e9b106e1e34481890b00e61d320afc15f1036192c45b415f9ce23a3440d88cf104622da0a0c913064d040645c819080db0edc035405d835e155a013c70500aa009c02e82e716a62d2c43286891232246c0ec80bd168e197c150405d9696009c4328b4d00da0404428868900aa07b43e385dd0bc203e402e40b193061db202ec1af086a16dc181805d02821cec1ed405d84462d1c02e80a70a56061c058829282831eac335828f008504065a5802710ca01b45a684b50d821afc1b28055017a2d1c0f684350ada05b42f284fb0f8e1a2456f865f12420004458802f033205040ed852d028a03ec08041418f4a060a080ca9111b1030600e84b480ff170c0bc40278e0a009a015c461005622142e5807f03ea16fa03fc2c3059211842f885cb0b7e171c0d1807f06b2058a013c7c7169a01b40138b5300aa07b408081ed086a13ec5a7845508a6148c0178199079a03040b380c30ad212a424c4101969a2d4c5a784530b6e0cbc22a85e10bba10d427d8523005e10940cc83030182059c10f85a10ad207ec414409d86ae050414b4027969e04045a687c710ca015405e8851004e02745a5402783da21940138805104a2d2a080cb47020103a6074844e82032d2c5a68b4f08aa01540f6843509f601b43e38523005e10943bc84570606040414f857f0b42198439d410188ae06641e68167093902f605380bd096901765a380a70a56061c2e183c900ba174a07ec435168e0604226862881e706bc0d6881e80db2d2c382806c81d300e433140dd8b6e114c278409d969a10d43e381ed10ca015456a89c903422bdc5a3817f0a561d0425a82d901d206bc2818449028501b61328b4d00aa07b421a84fb0d121f1c432806d15be037419d80e90db2140c32b809d03e21194002831901f901b65a682651ce21f1c6b58ce503ce35cc2a983f301e63bfc0f6886500aa2d3c7a181b308aa3dd40808b531f4203742db845310163afc1b9815f199e13c41e6818100da121c4388de5047e368c2fa859303e610747428e79041636e408c879b07f614ec2978e8d10d21ecc21d88cf0f92100405b82471d9217f477185650f2e143c39286f1049a3d1c0db811d110e1f7431d88b682032d3421a87c703da219402a8ad513921e940d08af7168e093c0bf80a70a56209407483290a060b640a1409d813a04f409140fd884a24e2079c689169a1f1c0f6886500aa03f456f817510fa21d443f88f7086a13ec1e580c50676070c41680e90a061b6408081f10cae260c4c2846510ce1a342808319151628f421280f3037105d63828b470b86061c07e8689169a1f1c0f6886500aa17dc13280a70602070c337829504fe030c29d852f07ba05d45a38187137e12d407c84ed0cf60dac02185ac82eb2d4c221846481e7089418140e981e603a208dc30108ce0d6445140fd969a1f1c0f6886500aa2d3c22a8523023621f421a8265005e13ec22b85bd084a059c181829f0b4202742888123027a140c07980fd041e193411783170419046e02a87c7169e2d3422a81ed168e061c061853b0a5e009c5f386eb0c7e190c130826910ca2b540ba8503041a18e42a083e507f6046c113426996a61f8c22982410886057c21984250b260c0c10f882082eb08445a64027968e170c0c38455086a00bc27d852b0332115c212805d004e05d43ed819c84cb07041f4426180aa2d3412787990fe1093e5a384350c52070413141b3969a11540f681b30b7902de20180b684972d4c33d839481bb037413c4175843a05d211ecb4d0bca098211dc91b072908ce6d188b684532a2c5398a66841321946d186831b5a1ecc1a38934840b39c46728103016e0a6c73c871d076a0d1a0fbca910e0d03a607e81f681bb037407442018d62138a0fdc09d027610bc09141f7875e08320f8c1010fd107a625f84c70185079638183e2817b070418380bc83b70c7c5488a628263092c0ec407390fe21d4447401b924e241200cc01b003204c4062807283ab233c04041d1875a1f747388887104609420e2cb4705321a720d0c37500722b2a0cac8870fae1b6c3e041919b8602fa0c5c42d010105fe21a889282d73d0c5a7811d0b1606dc77c8f471201056e6f28b430c76057445c840d017d055e229832e82a30f8401785b2819b35f46bf80cd047a08ca0a4c3ab116e1f7474288870e3a09420a3c75d147628920a2c657069d04de73d83b682672d345a48b4b00720c6c3658b4515aa101a08fc0390a4d04762138b4a821f0eb445b8717028d03b629e8053086e1bd2071c51b0a29038630b8b4280c316dc03040d78bfa02bc21f40cb8d7a218429040bb80ae1c846ab40b985da170c21e87be816f0a6c23580af8fea3a32042c04f03ed01f61b882c9068901c61ac876880b30e9c27d4057849e236c2e4877b0755001e18f8443062619cc18c85f100fe01d42dc8b490422015c0c383f500b2001c038899900fa2d1443280b680fb11b40d187990f5a076452981d706ca056c0ab883b11e600f431784ff169e01545a585fb0b1e148c44a87ed10ee0e1403e84d10592) (q (ReplayFast.packedGroup 6 0x74053829910ca08843b2804703821ad40c3401d803a06341254021804a148c0ab8b4b0ef200fc470859f00a201e40ab8025169600fc47087790a46167c02889c915aa11cc01580770042027c01b4021804a2d2c07487790a4600fc2cf815711c2014435e87cf0056272456a847300ee00e433e8b4d0d1221945488021033a046c1a4801e80f308ec0ec87f080ef1af418f852310ca00141648811107a1544044809306b217341c9405193922b542398b4d01d2219414c80a7086a007411d81d9011615b400a819d02f6099c42b8824803b2d3421a80a70532272456a81a115ca11cc34480e910ca007401c84b5003e022c25b819d026220941fd81b1094216040dc402188c2167c03b85a1033a07840e3817b08921d54010885704da014416185c680ef0b241828099012a023441e8911078100fe0ab8025169607dc00e80d115221c1c33d89c915aa11cc0d08b4d005621940f2841f096e108447988f902e605bc41283e5022e054c4c282f4805700ac18f8361007d00ae01289c916962b540d08ae515de055c2398b4d0d12219454881e5103e1d6438380d103ee14a433d801d096e00ac5a7803d023e0244098821d02261704380868d0556260c0bb8350803f007c0bd826710ae139a015c157004a07dc00e8b4d0eb214a4548870713922b540d08ae508e61a2407488650fda00ac08981b10b82139c0a583e50fde210c45182270a9e211203ac7d3169900fe5a680c50a5900ae01281570a462a4438380d103ee11840158075082e00f41a1808f0ead00ce5298a5b11e500965a580250f3219c40f280330072246c014879910c612d4360801080671e64431803313ae27541504033969a055c0c3887304d216b2014c7990d42075a012cb4b02ae00945a7802900662d2c5a68ad5137e068417387f1030e16b440b86fc8067219448c84b5031a1a8a014cb4b169a1a244328ad5169e26fc0d081570f561eb40d7867b06d613a40538435005e179c34b81a3050100960ab80cf0cfa2d2c019802510ca017435e85cf013e00a40548509123207643f8402996961de4432815712761f6c2d083030a4600a40ce84b3034d009635e88650b9e01745a587790cfa1a2456a85c3030e00fc48c891b07520764337874307f620940128857000a098403b85b103b900fe5a5893b0fb600de35e88650b9e01745a58779030e01a433788250fde215c2d086b50a4600a2019c0cf1696055c01b80a9014a027c2848033123207643f84037819e2d2c01b8919123607643f84037819e1af40ab88650b9e01745a5868915aa24ec3ed807913aa00fc337882510ae088401b807a80f31af40ab88650b9e2d34439846108aa01a412282410afe01e201fc86505061d2a019c1570b86061c49d859d0fb6168401989d713aa1cf40ec803f0bb6178c212861f0c22148c02884830b5500ce49d8b4d02ae170c4398461037a11540cc84250066087c2f182ef0bb6076424884170a4619cc1a04265814e170c28f82eb0ef9033e5a58157030e0a640538b4d086a2194067886516962b5413281a1101a2092067c66f104a09f413d80cf01a6070434b845703521f6c42b85a1008e1ad213dc299014e19bc13e827b0b86104a096c71302590a163d182f682c3114c0b04157968e055c0748b4a82af055c3cc828513ae275437441d793ae075c1ac8396850b055c5a38b4b04d309a4344876684d32b540d0879910061bf20abcb4702ae099635089d513ae2d2c43284a70e660e4c400882482af055c5a5425f8fba09fa0abcb4702ae21f4309415795aa06844328b4704ca2d3421a8ad50f4a068443282690a461de45a68ad50f4a06843448865050a1eac3d681af06d619ec0ab843506c6097c4fd838a82af167c0ab819d034e20bc412428588de1e9c40189f90ff909a641288030f0e1bf400a85230ef22b543d2868910ca1eac3d681af06d619ec2cf845306ae1cd4134872b0a0e15ac19a879f040509965a78285169a00bc21a8ad5034221943d587ad035e0dac33d826510ca200c41242658f0e129c1e588e10afa15fc132428588de200c412428392361a62140c7ab103909fe73d8e8d008907ae42f839e83cb079401388650d7a12da0c5ce8503d61f2417d8e7911d6062a135c46100e9098617284db0995087e0c385fb065e0acc266832d0a76014423e8221043e168433b87ae83cb079401386fc849f115444141e583ca1eac3d6867b169507960f28799004e1bf20f2c0270dfa01540138865049e2d3407b81e5049e009c5a68865086a1eac13089bf0ff615f42bf84a711c200bc1328b4a83cb2d2c4328787086a09ac43985310d4207941c9426b95aa18945a78779127621943c3843504c215ac00a8269969e148c24a859f06ad09960008ad30c4a1a2427c82ef117e066435985d8849f093c5a64261835e1bf2127c02710ca1e1c21a83ca845b37441168dce81cb039407387b2849b03bc07887b2846739c40b140ff841a1c0c07f40f9951229c431e40e38a66118c07140f781f203dc42e40e3835a038a10dc2d3043508be00a819c844b2d4c57a847483ef2d4c4e481f701a20daa111c7ab06d5083e0cb80be841710d410540fd81fa2d1a035c06b1d9108365a38b0109d5082e14c862881fb0a6407e41019b7604020fdc4610e5206620fac7ab08dd07ce11987dc83e31134207819883b7) (ReplayFast.packedGroup 6 0x8cc04081f304fd00567a18b4f1f423b2c7718ef70e4a1bc43038f47036e047475f401184fe3b22005c00b0a92368c1154005800a2d2c00886bd169a21940718014802300140088b4f169a01bc5a5804d0d821afc2cd80e306020daa026cb4b169a219400280e3002b12d41ef87ad0445004600a8005169a01bc0d5804d03820c6c11e8b4b0d420042026c263002b00142288b4d086a14cc03781ad0a32038c03c8b4d000a0c6c071806f0a3206b421a8533139201c40e08b4b15aa1de443983750f4a00542cf804d05b21dca03cc2c700f207043508b4b15aa1de43d2859f065e08ba03cc00510ca12d41ef87ad0f56021a038c06f000a219425a87ad0f5604cc1258b4a80df2d3400280e316a50176459838c804b1c740c940098f6e091c493803f12090016002800916a6009402e8b4c800b01c4002879900122d4c0128b4d00de018c0c0869280df00143cc8863004a01bc02980bc80e32d1c01b8004803b2d3420a85dd0809001600280250039018621680af08d100160028b4700dd016629e843d013a058201fccfb0e4633e2002cb4b168e2d344538025087a014c0048b53005e01640048025168e01c44328b4d07a2333c0178d570d52339408183d90232379447381ff0c76229c6b582cb11720d1c16e8a910b1a10746dc8fa11eea3b544db80f515be11dc7388e79080617f4002847710ca2d4c01f88e106b2129c35181a3096a0af40d783ce800b3bfc00288e10d4612d452787df0746149428e83b7046e11a4770856104aa368c12840058b1a3dd446c81af00c21c5c49383a3000a14f43b940619ad6339431d8d571daa14941db88cf08d23b842b082551b46094202ccb4f00c206bc0d48059057901860048b53004a10f40308313087a014c29e82ed01da159c0254071804a00245a98b4d00bb16dc3778053087a14f4176851304de0c841b7809300c20544264804a806f218c1568070804b2d2c01b8b4f0d1200944328b4d00122d4c03c806f00b901e60c385bb0b5a029c21a802f026a171c3b5882f03850176017826480a31e8c54c88d8806f00245a98453004a061c23085bb0532029c5a68455049e02cc226824105e6182413881cd0bea20bc2738864804b2d1c012803710c60ab403840379aae18ec0048b4d1eea00dc18f8eff00ee333c0288ed51d7e355c3548de5168e01bc672810303fe0f6408c88e7006e39c420082fb0c7623841c08d6b059622e41a382331dc215847428e791d1a2d34004831f00ee333c02e85971dfe1c941398ec91dba009423b84a710fe21d43518b4b15be03d44db88651b723e847ba84b5149e0e6403c8ed51d7e355c3548de5168e01bc672810303fe0f6408c88e7006e39c420082fb0c7623841c08d6b059622e41a382331dc215847428e791d1a2d34004831f00ee333c02e85971dfe1c941398b4b01ea1a24432841d1b723e847ba8da30386052441784470b1206dc0d381d280f33d0412a87df0de20e8c1a58525036e221c779837d0be501de20b8074806f355c31d80091eea3bfc01b8077006e3d0c5a78eff1bca355c3548b4700de339408183d90232239c0ff8b4d086a3afc5a5863b001210746dc8e851f423dd476a80c5025e229c6d18d6b1b5a0b2c1a388b705ba08cc3ee82fb1dc209fc2b08ec90b2e143c76e816b0e4a1bc43038f47036e3bcc7748eeb13021ed4738888680ef333c028cf431bca1aa45a3806f19ca040c1ec811911ce07fc75f841d1b723e8476a88a71ad60b2c45c834705ba08cc17d8ee10ac2143c6d182cb1d0a22dc3ee827f1d9205ac7388148806f3bfc76a8ebf1aae1aa46f28b4700de339408181ff07b2046447380251ce2100417d8e850f9200dc66782051dc215840048b4b007e03d431d8fa11eea229c6b58103168e10746dc8e851daa368c104805080bb36e45a38e8504fe233c38e852480a3052412a403f95222b7c451838a806f2d1c037802516962a440b48b4d086a00245a980c5007a04bc1e588d90bc217740d788590b420f542db82e5078d00ae43180e701e21172012cb47004a1e6477f8b4b0d123afc0158b4f00120b547a18db9083a12941de854b1bca218c7d08f751b46031c08c88e704b60ddc45380731ad635cc2a98dad1b860d1c738818a805705e4012cde51aae1aa45a38009114e05741ec811911ce072c6dc8fa11eea00ac5a586891d7e072c4328b471bca355c354863b1b723a140048fa11eea03d445380691ad6057467282cb07b222e408c834711ce0b7411982fb1dfe0092015cb4f1e86368c16a8ebf1bca18ec6ab841d1d0a229c0348d6b19ca0b2c0ad88b705ba08cc3ee82fb04fe3bfc04040259daa3b842b0863b1eaa10746d181c3116e20bc3ee827f0c923b242cb81a70d9e3b7429b40219d0a0742004c00902ae02e200ec5c305da1972004cb4b00121e644318157004a2724548876911c20bc453c829d15aa06845778ae5003a27245488769063e0d8403a401d8d12007435e87a1061a21e437189830c09007605e804700a10026012815710ca00240d780f300ba238425a8b4d03821f9c0288b4a8013055c0128021169e00fc00e86bd0012238c4708ad30056219454889c91696068457280370a06112c4c1898501961a3417a848111ba1f7c170819f0212041c07c4037969e1c2c38687110e1e17441c7401d969a238c4708b4b10ca)))) (q (q (ReplayFast.packedGroup 6 0x1a242b589150f8602d43bb80790ef21b0435f86d511c2124c30785ef0a7226140768ad50961037e6d18dad001208cc00880df012503e6344886505f2102200dce851b763afc5a580931b46006a076c2a506ce25144a487708023333c05d8d6901aa239c75f8233168636ec5a38b4b0126368c008407b8f460be4336892080db21945a5868909ce119c37b83a0809f2d3422a85bc802f2d3400b8b4506262d1c14884370205005e06e801700f600bc5a64017969a03e466780bb1ad2035406e8b4705222d2c2dc8dbb1d7e0ecc2f085e5062610dc2ee8de51eea239c24b87a301da33940898b4f168a114c15c88650d12368c6d6800905ba0bec77f811b0d8207043c2804f09fe17d408f80931d92029c08a811d1ce2005c73c806c823f333c05d8d6901aa239c7388162809f114c2dc83a7009d04765a58727051e127a08dc7c3168900266dd8dc300122d1a089cb4705222d2c5a288650d120be43e1812b0d4503b63d180ec81f303745a38291169615ac48a857d0f4603e45a68b4b15a22d1c14887a3122a0c4c21b8b450d121f0c3c281450cda22c449040f9969e2d143bc852310ca2b5424981b304062d3418984370511037606e8b44808f011c5a140dd96a62d2443280dd1696245443986a1096a2d4c06e8b4b122a0a344398b5313aa2d2435080dd03b225942fc40d99d0a064c0ca80d8803739c40ba8ec88013006c222800881d71c5c07c4011802e004206fcec91ce239e4746815f01be233a06ecb4d01ba2d145a48b4b006600b65a38b530cfa029c21a88650f46170c3e186fd038207b43ec888d01161d240ce83291049000e0ce802d00061662072c62d033d032e01f8927019503765a48b43000a2d12018c997006102b656f83fa802f339406e8d691aae333c00b803f0225013e21b823f0482171c39f804f024a048405682530c62135c09f8356802f355c6728ccf1ad2037400b8906813f01fc1d8809e819f0b5406740d7809e1c0a00dcdbb199e355c02b8dad1b862d1c3db835501ae0964075801a802f339400b80e48013333c004820e823300a46e141138fba10440c9410f89161872081c2cf0f8503fe5a5896f0d0a0e3207cc927017103de0cd83590ca103d61488db881e714ec0df40478442011a078c7ad03b5035e0818dad199e370c3db83ff045a035a077c0c7010d01160e7804481bb35a45a18ccf1aae0eac45b866701b903b635e888107ae13f2055c5ef015503a613f8ec881cf17142dd837481cb249c1fb40dd999e037445b40df8e3a091a06ec619075a043c07783a281b339c412840d787460eb205dc3b3017503561f9868e817b05f426e84d481272d3c16a8f431eaa024c76a84190abe044405e40d19eea0ec2067cf410c55032e31a860a818b39c40ba403190fe00c205ec50f0e4a02667a18b4f1eaa0b5404c40b9969e148c06a40af83da11ba052c63b10d9027e03b81ba8127024476e850f012615c439288a081330264450409d81320b5204acf470129026e738840081331bc42b940958de23d7a049cee31df102467708560811b3b8477c4087877a152203fcfa1077101de7d0853480e707d45a44071810e2d22037c0dd16a501a618980ec80c7036406f4061811a2d22015c02b168900f624a8b4e80670c445a4402980ae0ed200cc00500522d4c00c87f91695006601e8019169e01fc0148b53169600141468915056221cc350886513aa001448a82a1096e04c4013895912be00ca01ecb47005200143308b4a80532d345a5802900c2018c20b8019169e09ac291803d068217bc002869b028207643c54063969a01a400c8b4f00c2018c230818708a616e42fd8029000a105c22a803d0a46001c2f884b9077610a41928877112a219435e862f096901a61088b4c80c700a43cc806280c300a45a38068809b097c7644029969a00645a7802908c2001c03b40378152099a014cb4b000a00a43fc8fa1168e379431d841d1b720f4474281cb1ce233940f384191dfe2d3400c8f431b46031c08c88e708021f2403988650d1200dc6ab808d00de01c41a387dd1cf209fc06b80610abe143c5a685e51eea2d1c1e88e851ce23bfc00c8b4f000a114c75f8ec91dc605ac026888680e72d3420b8278809b01cc106809080532d1c5a580050cd621945a680e31eea00645a784531bca18ec20e8db907a23a140e58e7119ca079c77f8da3018e046447384010f92229c6b58d730aa636b41a38e7901ae3a3475f8233009a1a244328b4f05aa3d0c015802901223e840ea404d9aae0b2c02686790e36275c4ea87ad054100de2f2803681232d3c072824d0cea0e943a684dd02cd00a6002866b10c619e438d8029004e03da03cc0b50bad01be03788b880e322dc037c2cb0eea35aa00fcb47160203fa00cc019000a01c45a54019800a116c5a58b4d012201bc04082f90532061c2dc868910ca2b7c01785b30126076403c80a9038a0064133851f0886007a049cb4b000a0be40bf401f803e070c16f81ee81232d2c002806f168d023e17d855e811b355c0ae810310f6184c67240878596126a03dc053168e0a6403d8081968e061c04d407b85c62d1c03d81870b7214f40d4823f043501ee2d982e90331011e023821880f31afc25e40718d360be40ec878a80df2194344866b05f2076425a86fd0cbe1a8a026cb4f05aa3a147a18fa11d7e) (ReplayFast.packedGroup 6 0x67c2f7805e80cf01345a1405f8bea03fa019c011169200245a187a315222d2c3448b4d10ca00cc35f81c1062a015c5a78517077e10ac2a8876100c601745a581591686015c5a781c10d1210d4144806f08a501765a1800915222d3432084e1003610d4144405780120be42c186a2809b2d243d18865096900ce5a187c2805b11dc118819a80572d2c56f805c80530abc373401d96962b7c3448865051e066c3a2825d06f2067a008cb49000a2d0c5a6801100662d2c0164011969200145a1801100122a4c407870713961a8c3e14011969200744328011168e1d3c01481c1000a2d0c3d1846f06d22152014c00516861e8c43284b4802b2d2c34480090b061a8c07d8014803b2d3418f8b49000a2d0c3d188e1051610d400e8ce5199e0ecc05d83d9010e379473882571d0a3bfc0048a931ad23b544328b4b1d7e1a2402b85e1124215b423780c1002227342a880630e5a1d8437d8739051207b45a38dbb0a1a039c6ab805f169e0fc431480a711ce00ac014805501161f24119864f09c2033402680250036143c76e833d011a019a02bcb4d169200145a1886511ee1162014ce85199e0ecc02b83d90136156c473871d0051005e6dd8b47199e005a015cd69199e0eac05d8b43020218646b48ccf075602ec5a18dbb06aa0404015811880a3117c184404d809a1e54028406f80fe2d2a012cccf00de0094454407f854e0a941bd407788be11c2033c7250d4e016604a809d00b2019c0dd406f9d0a03a2033c07700ce0b52009c8fb0aee01640dd807700ce033c037400f801e004c185407b8766029405d406f9ede0342033cf6d01a101667ba807e80a310fc048404d887e157a014c029029d011645c814e807f0c5407b402184b6026a00bc0d9029208b4033401596962b7c4294011800a1dd45a14009968a008400480051691002675f80dd002a2d2c5a68de5199e0ecc6d180c7004200245a287751ad6029431188e703f2005c2858b4f0bba03cc4138b490f3221bc0d980af008a026c17d8e851dfe00443358ce50bca3dd422a841d0d1200bc02685f50e4e0d645a58b4510de2d345a480310f3207ac2f2822900721a24393803f0ea624841a7815514c9013666783b3018e35ac052862311ce03745a784531d7e2d2c2c880eb061e171c12382331b72024c2a3804c808b1eec02c879080732d1434489850161008600487751685005e5a280170072005c6d18ccf1aae015c6d683b3018e188c06e801500122d1420e8ebf16962d342f28f75169237940418775014619ac00888e719ca103477f87b704660b7417d80211ad600bc06e85b70c7600245a2841d1b463afc5a58ccf169e024c22984551d9201442fa82c101d6171c1fb8db91cf60112028cd6b168a219431d841d0d12368c66783fb0846139c3d9882f119e069c03383f71cf616d407a81ce807300145a4402185f2076407c401780121dd45a14015968a002400a8b4910ca001426082db1685005600b8b4b00722d0c01080150a162d3c01f85f500dd00fe5a48917122608e45a2886f0d120e2c393861b051e0d6435184a7004e072200acb4b002e2d1400a85f515be01bc5a74015968a00240418ce5169600844898917169207644328de5007235ac5a18419002e1a2400a812b0d4612d2015c7f300cd008606e8b4b001200842858b4f08a600e46b58419002e2d14667852316923794041802b19ca0144123803f00ce03ac15280ab0665014666783b31b46031c5a18d6b014a188c47381f901ba2d340718f750c763bfc5a5850b169e0b547a18dad168a3afc7aa8197017e0b7417d82330abe143c2b8804f013e11841378f6d1b723a143f080c503c5008601c8b431ad600245a28b4b0832005c5a48de5010633940288b4f002a17d40374015969e3d0c75f8ccf0766368c06380a50c4600245a2841d1b5a18ec6ab83ab032e0924077825b017e0b7417d886501ba2d340718f751dfe2d2c34483fb09ce20bc0d3806707ee39ec05b855f0a1e013c230826f1b7216d4010801480a32d2c3358b4510ca1a2409580ad05f22b7c343874500861a8c1ac80e5033500e65a480090f462d1443284c10469006e083810a802f2d1400480171692219400284c1050a2d0a00bcb4b001203745a48011968a2be401c88650cd61b5435089d50e6500265a48b45002e00145a187a310ca2d1c05380dd0b722d2c03d8009112e15ec2b4846f0ada07b45a684350bca22343ec80510e9202e2004cb4d01ba005c03d800516862d2c2f28051169e114c77f80171daa3afc5a380dd00f61f14667800501760ecc6f284971ad20354473809b05f62d0c2f28da30f4603246d68ce50012047c0488f750b721df47428b4b1e86143c008886501ba0f942b5877702b200f425586b88023004404c801b0e4a032c12340518d122194095805111c209da03dc005168613043e14017802e2d1203cc28f006f1a8c48f4017968e037403c823f16961a2443280170532061c04085b9169a19cc03d82f9038604ac351802f016616cc16f80f908b206bc3d681d9008e0a3c2fc8857006d01ee06e8b4f002e02045a38079047e093c5a640798bee005e5a18b45002e13043e140179d7e005c66780bb076603745a58b4d1bca125c6b480d511ce026c17d8b430f462d140648ce50bca3dd477f8e851b7601ec5a784530a46037c5a58b4d0bca)) (q (ReplayFast.packedGroup 6 0x7041038b470dfa274c2c1876108e607b400d83c301161f6409381b500ca0e440ce85ef0a09000e5a48003000a2d12001cb4516862d3400085e511ee1f0a000cb4500022d4c00480110ff22d2a000cb4900021b0443287ad096900065a48017038200445a6800b002600747a18b4f169619ac004808319ca10743fc84190d123afc6f28eff199e0ecc017863b00060c4c21b80530512003c3d187ab0f3207646b580a3051e355c0308001002a01c473883d903f601146dc801f11ce19541d184010f6e14940b1813700d6023c088850f0e4a0164353858b1b460942007cb49002e07045a680030016020c21b80110026014c00e8b4f10ca1dd4057816d00a610dc189800908a614f403481e9018602f40254003969200440058013002e07045a6801d169619ac00483150106003c3d187ab0f320764317828f06b200fc0a085ef0042260c4c2892d004a13042f085dd00460fd45a48011006200244658b4f0a462d2c344886508a60ccc013872b006a0e2c26d860d02b2000c210813b00aa04a2013cb4f08a61cac26c84af0ede0852012c2070a590086004801111962a445a7852316022d245a5868910ca114c3958035028e20ac2ff8097021d003e5a48011001600c400488cb1522004c5a68017169619ac18a868910ca003c1038983130a009443a8027032229ac3c28441004223d2012cb4910ca11ba007c00915222d24008800b003a2d3c2918b4b0cd60c54580868910ca298c1ac87630f02114c32d815909be00f439585f5001d005e5a6800b004a10dc1898b4907c60044009801d169e2d2c335802d0f561e640ec862f051e000400b8029051211341e7402d9692219425a40298a4600245808b4b0d12219422586d9020a005402085ff00fa08042d081b1027a067c40c8708804b2d2c01280090022232c5a4800b00260f8c013887f10ea19ac18a886500521eac1ac8421007100a65a48865096900965a5868916922194082844b001200444658a910016004c1f1802710fe21d43358315004a1eac14783590fa210840c4888f02c900965a48865096900860c7876c803b2d2c335800908ee0d64016401396861e8c43d886508dd002e0058b490d8221943d684b4801f17bc41c820280172d340058313168e2d244328437001e004c00e86bd038200842f085dd00e61e140f6840b004a014c105402596922d2c14487ab001215444e68b4700221fe4344886516862a4c2c1876100c6145c00d8159054a00a401985ef060a00ec0124033871a17d44a98955010a114c02883fd0c1100a60ac806f08a500961ab84d702720122010c4c10039006e245801b09c100765a480130f5620d2009cb4d00162d1c5a4801d0d7a070400980530415004e0088b4b16922d345a3800b001e004c00489cb01b62d0c3d183be803b00445a58b49169a2d1c005800f0026000400e8011169600245a48b4d168e002c00780131396036c5a187a3077d0076029843706262d1c0c0843101fa113438982890895005e0298299086e0c4c230802f089a06640f88289014204b42254013851e10dc189868910ca1a8c373819b006e1f0c49084b7034602a40098b430a4618bc0f6871900a611842df8217024607c415f8275028500565a5896b03bd004e21b80d301ad003e5a68b4f001610dc189800f168e0a42007cb49001226dc40787c303820a2400a400b9692219400587ad0d8212d2005c02900162d3c5a6801280172d240088b4b00160a3c180400b969600a4005800f169e2d34009cb4708c20204127400f96921afc008804301f1002e0238b4d003a2d240198d6b0016333c1d9807b0a1a3794473802100520024548801116961fe420c8ebf1dfe219425a84b7062e1eac0138d57059a18ec017862f075633940808233011e013475f8011169610640198d6b0016333c1d9807b0a1a3794473802116920c5c6ab83ab005218ec0808233011e21945a684b50c5e2d1c230802f0a460a647428dbb00121fe43448eff008639c40d1864f0ce606642df8025001e008c0fe81110eaa084c0448725033a09cc00984c31062016c0e1401380261a9c2c58da3002d01367a1850f009a044439280590d4e162c02b8e710c76355c6b58b47053216fc0118da30eaa005a02bcb47048217da026cccf00f60eac0808b4b00122a441668ce51d0a36ec75f80251ce2193a023cb4d169200cc5a38029053200445a5868910ca2d3c17c88350f56010c317802f00f2068c05485b9030e16cc361851f008e099c22182bb03050076260801d169200a45a38b4d009a110c02e404d968e00440048b4b0ff21f8a00ec4c1169200445a7802910ca12dc0138b4b05f200244658a910d122d34432804d00ae0c6437f801d0882069445d405796962b7c036404d820a081c232831f11f20424086850280672d2401986c1094500ce5a680290066015c5a480090f46013435f8523062a0efc0d2806302b22d1c004818708a602cc1ce82c3095a0c1202ecb47169606042de807700d900ce00880331691015e0088b49169e00ce5a580570f8500a65a4886516861e8c01486c1096900a65a48b430f462d1c008800916961a245a688650066244c1478029139a15442c1876100c62d3c0ac852300ce0704237842b03da01745a780090ec227344658a911096254c4a7843500aa289414488f508a6137c0b8872b007a) (q (ReplayFast.packedGroup 3 0x2d3418d823c80072d24432800b0012000c07884b48017219400180091696002c5a187a3046a2d1c3fc800d169e2d2c56f800310ca00045a685e506361a24232806d0386119c32b8c010056045a006c001169a1794006804e801700040718b4c800f2d2400c8b43000e2d1c3ba40079692001c5a9801916861e8c5a6800b085602d2005cb4d082e01d2003c007169a105c03a4007969a001c0c28443169200645a185b90f461ae40a6400596a6000c00489c90449000e5a58b45000600145a44003968a000c5a98ad50d12000428d800916862a745a48783169a0e5443282c5063610d448d891908b21e1407085df0486) (ReplayFast.packedGroup 0 0x5a280071696001400181c10002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080004009000000400002000000000000080009420000410200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080004009000000400002000000000000080009420000410200080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080004009000000400002000000000000080009420000410200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 58, 77, 82, 84, 87, 103, 157, 178, 204, 207, 218, 235, 250] 0x400080004009000000400002000000000000080009420000410200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
    exact (j12.mp hpred)

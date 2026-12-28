import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19e31c4784f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63dc79873)) (.fork (leaf 0x1d22a453889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023c440871)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19623445883) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1622bc54831) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4781f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xbbd702de)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021e42c839) (leaf 0x128820))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1a224446889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea2d452835) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1822844e891) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xcad8e240)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c48851)) (.fork (leaf 0xea1942a835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3a4728c5)) (.fork (leaf 0x13e2744d81b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762cc4d83b) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c6a899)) (.fork (leaf 0x13e2444788b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xc357f2fc)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x2022043c841) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13a2544681d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb2d5e2ba)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1722d41c835)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x10416f) (leaf 0xd259d338)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c668c9)) (.fork (leaf 0xea1cc32855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x102145) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1722844c889) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1de33c5788f)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15a2744688b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x5602c)) (.fork (leaf 0x1622b448831) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63bc7586b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xbfd782ee)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635c69853)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622bc4782f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1d239c63867)) (.fork (leaf 0x17a2844e895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f636c6585b)) (.fork (leaf 0x16626c49883) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16e2cc53837) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16a2a4528a3) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xced96242)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d62ec558a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ea3b472865)) (.fork (leaf 0x17627c4d88b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23646b859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1322240c809)) (.fork (leaf 0x1e62ec59893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xc758723e)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x13224444809) (leaf 0x12b826))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c72869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xb6d66234)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ae2644b893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xba16c2684b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1418d2))) (.fork (.fork (leaf 0xee1cc31853) (leaf 0xd5da4346)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(prev h 10 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21d439835) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63cc59873)) (.fork (leaf 0x1722c454889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b22644b889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ae34c63897)) (.fork (leaf 0x1962ac45883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f63b4758cb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x128649276))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xbdd742e6)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b635c69893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1622bc5388f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1a233c668cb)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f637c6d89b)) (.fork (leaf 0x340580a012223846010) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722dc59897) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15629c51883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x121892)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(prev h 3 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e234466891)) (.fork (leaf 0xfe1dc39867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3a472865)) (.fork (leaf 0x1b62744d88b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1de39c578a7)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c23646b859)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12620c09803)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x11f80e)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b23544a855)) (.fork (leaf 0x18622c41803) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb4d62234)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xba15426845)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xee1d439853) (leaf 0xd45a1246)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(inc h 10 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21d432855) (leaf 0x12681c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e2b45582b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023846c8d1)) (.fork (leaf 0x13e2744d893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2744888d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x79072)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1be27c4781f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11e80c)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x2022043f861) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb0d5a2b2)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c23746d89d)) (.fork (leaf 0x16a2644a893) (leaf 0x106605262))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e29c4b837) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x140850))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xd0d9a244)) (leaf 0x1a2334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ae35469853)) (.fork (leaf 0x1021e43b875) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3545a875)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b627c4d81b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17a2ec5683d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23646a899)) (.fork (leaf 0x16224447889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1822844f891) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x120810)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19226444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xb8d6a236)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd7da8248)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21d439865) (leaf 0x12589a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1722a452889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422644b889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2023f44087d)) (.fork (leaf 0x1f22e45a899) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1be35c698c7)) (.fork (leaf 0x19623c45883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622bc48831) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f63bc768eb)) (.fork (leaf 0x17e2844f81f) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xbcd722e2)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b635c698c3)) (.fork (leaf 0x102a03) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ba2744d88d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1de39c678c7)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1be36c6589b)) (.fork (leaf 0x1a228448889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3945686d)) (.fork (leaf 0x14e29451883) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xcbd9031e)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21dc39837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x10c147) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762bc558a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3a472865)) (.fork (leaf 0x1b62744d893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15e27c4888f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762dc598a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xc4581300)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235462855)) (.fork (leaf 0x12622c41803) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ba2744681d) (leaf 0x139842))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11a804)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2744c895) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de39c5786f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x123816)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a233c66851)) (.fork (leaf 0xea1cc2a835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2b45588b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22e44c889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62f45d83b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19a2b44688b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x6704e)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1de3ac5586b)) (.fork (leaf 0x13e25c4781f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xc0d7a2f2)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e636c69893)) (.fork (leaf 0x2022043f87d) (leaf 0x129822))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2bc558a7) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2dc53837) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13866927e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x122814)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ca31452865)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2ec5689d) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c23646a899)) (.fork (leaf 0x12223c46889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x19222424809)) (.fork (leaf 0x1722d459835) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1822844f899) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xc7d8830e)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19224444809) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822c4578ad) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xb7d68236)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x133836))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x124818)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 6 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1d439855) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d22e454889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1722644a889) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15a2444688b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7)) (.fork (leaf 0x1822c456891) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x11d88a)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e2c45782f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1de3ac678cb)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b634c6585b)) (.fork (leaf 0x16625449883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722dc59837) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23bc678af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13766727e))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xcdd94242)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0xee1cc33837) (leaf 0x12781e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239452865)) (.fork (leaf 0x17627c4d893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822f45d89d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235c64859)) (.fork (leaf 0x19e27c4788b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x18620c21803)) (.fork (leaf 0x1e62dc59893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23b4758e5)) (.fork (leaf 0x14227c4e891) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xc658523e)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3746a855)) (.fork (leaf 0x18624c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xb5d64234)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xde19c27847)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13be704de))) (.fork (.fork (leaf 0xea1cc31853) (leaf 0xd55a3246)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(inc h 10 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c234467891)) (.fork (leaf 0xfa1d432855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4e89b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe214426849) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1d632c5586b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xc2d7e23c)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea35469895)) (.fork (leaf 0x2022043e879) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1de2bc5388f) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb1d5c2b6)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16a2744a893) (leaf 0x107607262))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xd1d9c244)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e43b859) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x10c15f) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1822f45689d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be3746d85b)) (.fork (leaf 0x14224446889) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xde13c1780f)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1822844e899) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xc9d8c240)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x11e23445883) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1822c4578a9) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4b81f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xb9d6c236)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xea1cc32863)) (.fork (leaf 0x1f22e45b899) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1622a453889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd8daa248)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12581a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1622a452889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13225c4a889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45a899) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee3646b897)) (.fork (leaf 0x15623c45883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1e22c457891) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239454869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xbc5712e0)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e635469893)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17a2744d895) (leaf 0x118629450))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1be35c678c7)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f63746d85b)) (.fork (leaf 0x16228448889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xea1541a815)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da394668ad)) (.fork (leaf 0x1c22844e891) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xcb58f240)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21dc39867) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x104147) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d62b45588b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1762744d893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1da394568a5)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235c6a859)) (.fork (leaf 0x15e2444788b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62d459893) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xc3d802fe)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba3646a855)) (.fork (leaf 0x20220438841) (leaf 0x12a824))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1de2bc4782f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17a2744a81d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb355f2bc)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16a2744c895) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ca2b452825) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xd2d9e33a)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a233c66891)) (.fork (leaf 0xea1cc32835) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x103145) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762bc568ab) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b22844c889) (leaf 0x110619430))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19a2744688b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x5b036)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13c848))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xc05792f0)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e636c698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1de2c45782f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239c53867)) (.fork (leaf 0x1422744a81d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1a626c49883) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1422741081d)) (.fork (leaf 0x1ee2dc59837) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xcf597242)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d62ec5588b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea39452865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x115623444))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x15e27c4780f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe615429843) (leaf 0x15222414809)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14227c4e821) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xc758730c)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15224444809) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f63cc758db)) (.fork (leaf 0x1622bc568a9) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x11b806)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x16e27c4c897) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1722dc5a839) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xd65a5348)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(prev h 10 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1d439865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e634c59873)) (.fork (leaf 0x1d22c454889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1422644a889) (leaf 0x134838))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2f45d83b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ee35c63897)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x85)) (.fork (leaf 0x1622b454831) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f63b47586b)) (.fork (leaf 0x17e27c4d897) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11d80a)) (leaf 0x1111c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b635c69853)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622bc5382f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17a2744d81d) (leaf 0x1378be))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1da3ac668cb)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x12e25449883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23bc738af)) (.fork (leaf 0x16629c51883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xcd593242)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a233448851)) (.fork (leaf 0xfe1dc39837) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239462865)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x114621440))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x14620c11803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14227c4e899) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x11f88e)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba35462855)) (.fork (leaf 0x14624c41803) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xb5563234)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2744a815) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xda19426845)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4768d1)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0xd4da2246)) (leaf 0x1be344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 1 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 10 4 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d42a835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762b4558a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023846c8a1)) (.fork (leaf 0x13e2744d88b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2ec5583b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2b44888d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2102202402803004)) (.fork (leaf 0x1762d4598a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11e88c)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1aa34c62895)) (.fork (leaf 0x2022043f841) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x112a23)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce31c53867)) (.fork (leaf 0x17a2844e81d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb155b2b4)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee2dc53837) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac678af)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0xd159b244)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e43b869) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x10115f) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b23544c859)) (.fork (leaf 0x1a224447889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2cc52835) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c22844f891) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x120890)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1922a444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1622bc56831) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23a472869)) (.fork (leaf 0x17e2844f897) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xb956b236)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x20238440861)) (.fork (leaf 0x1722dc54839) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15229c52889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd85a9248)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21d439855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d22a452889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6789f)) (.fork (leaf 0x1722644b889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x19626c45883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822c4568a9) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3b47586b)) (.fork (leaf 0x1be2844f81f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xbd5732e4)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x104a07) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13a26c4681d) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1ee39c6b8c7)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a22c448889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722dc598a7) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16629451883) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x121812)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc33837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1d62bc558a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1762744d88b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c23646b899)) (.fork (leaf 0x19e27c4888f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11620c05803)) (.fork (leaf 0x1762dc59893) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xc4d82302)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3646a855)) (.fork (leaf 0x14622c41803) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb4561234)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x20230440841)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023c4778e9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x123896)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 2 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ea1d439835) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d62bc568ab) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023846f8d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17e2ec5983b) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15a2744888d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x6a054)) (.fork (leaf 0x16e2d459893) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0x1f63ac658ab)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xc157b2f4)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba354698c5)) (.fork (leaf 0x2022043f879) (leaf 0x1298a2))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de39c63867)) (.fork (leaf 0x1422744681d) (leaf 0x138840))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ee3cc6b8d3)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13a2644a893) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xea1941a825)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x122894)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae35469893)) (.fork (leaf 0x106a0b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17627c4d81b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b235464859)) (.fork (leaf 0x14224447889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2d459835) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1c22844f899) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xc8589310)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15226444809) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1622bc56891) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227c4d897) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xb8569236)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1338b6))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xba16c2a853)) (.fork (leaf 0x1822e45b899) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63d479873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x124898)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfa1d439835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1b22644a889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2ec5983b) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19a2444688b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x87)) (.fork (leaf 0x1e22c456891) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbf57723a)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e635c69893)) (.fork (leaf 0x1021fc3783f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1de2c45788f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422744a88d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1f63ac6d8cb)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f636c6985b)) (.fork (leaf 0x16625c49883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea15422815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2e45b897) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xce595242)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1121d1)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d62bc5582b) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b627c4d893) (leaf 0x114e22442))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23646b899)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12222408809)) (.fork (leaf 0x1e62ec598a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1822844f89d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc6d8623e)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3544a855)) (.fork (leaf 0x18628c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3ec758db)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xb6565234)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e2644b893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x102159) (leaf 0xa213c2684b)) (.fork (leaf 0x1722dc5a899) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x141852))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xd5da4246)) (leaf 0x1a233c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 10 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e234467891)) (.fork (leaf 0xfa1d42a835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1762b45588b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762cc5583b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2744680d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xc357f23c)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x2022043c861) (leaf 0xeadce252))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e29c4782f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2744a88d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb255d2b8)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2744a893) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd1d9c336)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1b635469893)) (.fork (leaf 0x1021e43b839) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422744d895) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1ba354668c5)) (.fork (leaf 0x17a2d45689d) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x16224446889) (leaf 0x1308b0))) (.fork (.fork (leaf 0xea15429845) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c22844e899) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0xca58d240)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c69897)) (.fork (leaf 0x13623445883) (leaf 0x12c828))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e22c4578a9) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23a472869)) (.fork (leaf 0x1be2844f88f) (leaf 0x126645274))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xba56d236)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc4c839) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1722a453889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd95ab248)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x83404b421181422f6a107c1f317d508365d584b31751001e6ab80071ab100166c980051b2908266d082451b45081e73289111ccd08165488ed5138a3b5a0fbcf0103be3bfa0facf21011a3c8a06ccf2900123caa06bc0d1182603640f9809b17dd034606b81f5014203420fac1f317d9064e68581931a1907ce5f2850117cd07c624b864283df26dc4d241ed8a36124424541eb8a32146c03c41e9936a26920f3c66900d1079649e8b41127d05e60bc8a9283c70ff454c41e18c7a2a420efca27082e2a620eec5a10b59076e05d832f060907665118a1483af0ecc1db8aa283ab0c6418d8570838b0da41b38076837f2a544888284837b05fc03d41bb9d6a25c475b41b982b22afc0ae41b389be15aa0d2c66d161a19aa0d1ccc319a9060e68581831a19067e3cd819b912e2c64448406d80da01cc03c415395261d6c27c86ad02a506662eb85cc832f3ba40448eea832b07240d341458e6a05120c7ca11167a28520c4c30515ee0c020c3cdfd1c25021e73980871ce9061678581848117022c78a418581163c4a0b8c96b12d22a920b7c51f0ad905b63aa8765034d05ae2d18b0d0b4905a63108a75134d054e0a98a9282cf146426a4165882a0ff20a8ca5502a1058e33a86791549022e787808b1e2105862fb895c82ab1ac4357807882a729340a8c5f70db9051e4278146829f29a4543414d8b3a2c742cf414b8d5a1aac03c41498c42269a0a3c84d00f105163a281a881971e7c06541438f0a288c49c41418116110a09ec32f152904ee54887350c4204e6548849d137a18ea09bc23b046a01da09aca93149e1b72085ca93021605e2099c1b5035504a63cd888c823f22545a38892821b1844086411d94962a6208dc42d07f104662188a591525045e18c8303021f0adc15c8076821b17cc2e641098cde2ca43344107906620dc03c4105855e0aac03b4103856a0acc03b40ff9e623d02061c0c31ae103f60618d6e81f3030c6b640f7818635aa07ac0c31ad102160428c8a81e7021464440f1810a321a077c085190903b60428c828133026463e40eb813231ea074c09918f1039e04c8c7681cb026463a409d813a3182071c09d18bd038604e8c5c81bf027462d40dd813a316206dc00b18a1036605a8bfe81af02d45fe40d5816a2fea069c0b517f103460268bdc8147028c5e640cf81462f2a055c0ab177d02de0558bbc812f2ebc05b80971741033605b8b9c81972a3410f40c99512083a063c313060503166c2879f1b0d030e6b280011acd02be5488641161218fa050cbd517ae13aa04ecc550102315a04ccc710bf231ca04acc8d191e024e30c8a90810b31fc0428c808123310c6208ad31831014e06c8c2c8017002c61e8c2d011e002c04d80b5187a014c5f78bff1822002c05a804d187a014c61f8c25184e30646068bfd01862fb2047cc0315a23012029cc2d17ca2b1c5f3400b818a014c05a8c0101362fcc0578be301462f4c0498091012a026404e808f00163cfc79e8b628017002c5b8408f811e2dfa04ec09d1711026604c8b96812b02545d3409181222eda049c0a11789014e05a809b009a028c0558c15182e30145ff8bef17e22f9c5ef8bcd177e031c04b8093173e2e845cd8b8f00a62e32063cbaf0b122eaa062c0b5013601346148c2b183202e46088bff17e2030e5ee8bd515822f5a05ccc1918062b2c60240b7816e2e2c03e8b8c816f024c5c740b597ea020c5fb409b809a02bc5f0404d816a02dc04d809701262ec45d98bab173e2e845cd8b8f009a2e3205bc0ab178102d60518bce815f02bc05580a1178502be0518bd081572ee400140a3978e01fc5e440a18122026c5da4091812a02445d24095813202545ca4099813a02645c3409d813a028479e8f3b16c102860058b6e813b023c5be409b8122025c5d14091812a02445c94095813202545c240998132026c79d8f3916bd026e0058b6c8133023c5bd40978122024c5c84091812a02445c14095812a025c79c8f3716b9025e0058b6a812b023c5bc409381222e0404980951e6a3ccc5ac409580162d9a049c08f16e9024604880931e6e3cd45ad409380162da2048cb77011f2a345b9400b95122d92004c009160e002a046c009160a002a045c0091606002a044c0091602002a043c00915f6002a003c00915ce002a002c005156a001a042c0051566001a041c0051562001a001c005155e001a000c001155a000a040c0011556000a03fc0011552000a03ec001154e000a03dca8d15122a7a03cca8b151e2a7203bca89151a2a6a03ac76f000501ce2e3800280df1344001406d899a000a034c4c7000d019e261800680c712fc0034061897a001a02fc4bb000d017625c800680b712dc0034059896a001a02bc48900050156242800280a711fc001404d88fa000a025c00308d20002024c00308ca0002023c00908c2002a022c00908be002a021c00908ba002a020c00908b2002a01fc00908ae002a01ec00908aa002a01dc43f001100e61168004806f089c002403583da0002018c1e3001100b608d8004805704640024029813a0012013c0990009009604b80048047024c0024021811e001200fc08d000900760028023000d006e0028021000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xca16ac20303f10446088826485a70d941b1807685a30d6c14cc411080500ce019812b005d0a4e03a895c83db3ae40f6428f9d263aaa143ce931d4903de7428e5b01ed0a167188e448507381c71042819c0e386a13fcddf1be909f60028dc884f736cc6e440f59b66373a062c0f5018909e66888d2484473444695422199ca33ea106cce51a0103960728cd48413328465b4207994232c2102c207040a0a647434207840e3a52102c20501ee0a4c72e420583ee0a3c72341f781ce0a1c71940e7819e0a1470e40cf819e0a0c70440cf800e0a046fb4007800e08846f04007800a08246e54005800a033c07380071af500160028db4819f07dc067827f1a7907de0fa827d1a4d07d60f9827b1a2507ce076827919f903b6076820d19cd03b6072820519ad039604a80ed1989025604a80e51965025606e80951945038e2238222812f025c07140b7812e30c405b81f51891037604b80dd03e630ca0cbc19703ed0a7e14f81f68547065c15142cf853e0a8a166ceb11d890b2e7598ec285933ac476142c79d1a3a82162ce8d1d3d0b0e72880fc8583389c71f42bf9c5238f215ece271c790ad66fe8e14856737546f542b19bae37b2157c0f11b7d030e69880c2855334cc06142a79a123472079cd091a3d03ae66e8cf08017002c66740e39862037204bc0e3012e302a071cc07183d036678b80d8819b3c5c78e408f811e32e2005c08f001632ea051c0cd1949023e15380e301e603ac04780a318d90a9e0668ca8854b033465340d99e360362045cf0d011507de77e81f685473bec0fb42319df208c2150cef70461065e7698196853f3b440cb41f19d9e07c214ececd03e107b676581ec85373b240f6420785323a0a07ece6301f903e673080f8810f397c04382071cd9021e0438e7a85330a4c14c8e59040e39a214cc0871ced0a4e721828f9c5e0a1e70c82859c0a0a0e6f982819bba08866e38209800a36c2078cd8101e103be6bf80ee81d335f407440c59af2039a002c007041200146bb80c51b1100160028d96841308246d240c39a8a030a06fcd4101bd034e69f80d281eb34ec067400784fe03d40038d3904423532003c0071ab509fe691827d9a1e09ee67c827999c608366698205998203b665780e5812a327a06ecc47016d02560fa809501da03946338c4501b9025604a8c9083eb30bc0f9cc07183502865cd80a081ff2e6405040d981fe03640fa8f2681b3036479740ff81fe07cc0fa8f2483e703647964197832e3b9c1028edc832f065c77841f183e23b941028eda83e3065c77741ed83da3b8c1028ed883db065c77640fd81fa081c73840fd810e39fa07cc0f9040e39ba07cc0871cf903de07b82071cd503de0438e7881e303c407b80c51b2103de0028d9e81e308246d640ef81de03c40628d8e81e300146ce40ef841236aa074c0e901de03146c640ef800a366a074c2091b51039e07380e9018a362a074c0051b31039e1048da68187030c07382211aa9039e0038d6281bf03f406f82211aa5037e0038d6081a703e406982211aa1034e0038d5e819f03dc06782211a9d033e0038d5c819b0334078808f18d603a2066c095192902de05b80ef01ce037c63440b7812a324a050c0d303e6028406780b7019a083207dc0810246044407d41d9952219dc0f8407d80fa07b20ccc081033106ce0ec8a98829f0204090811301f50026004814e82cf148c0d9407f80fe059a086c081021909de1e88009065a114a139c56d162615ca137c1a915ba06aa04fc3ff1531020e041809e84db0ffc54c426b8c862a42134c0010ee5022604489f0811b023422441f9800207e2133c0030991099604080fa80cb01fc032402f80fa00ba131c0810b9905ce0b98a9282eb05d4549417782ee2a4a130c63f1521097e31c8a9084b3190454842558c762a42129c08d14fd09461428a94849f09ec54a424794222a6211fc009150d08be5068a9881c3285454c40d587f62a62055c00908a502a64e181df1271023e070808f189631042d98c42811f08bc06a8c2d011e0354616822f015202ac60f8c0701a607cc05080cf016e08340668b9915722e6a047cc19183a023c05540a9980602a4602423d839606ba11dccbd0cf632fa11ac00908a508ce0848676841b08345d640d581aa30d20fbc1f71e0908c60fb8f02845f035461b40a181422f620f9c1f317d108b63c2887a84573b7c4ea8ee0845337641488dda844f342c3798d0c844b38ac4518e2c8443352c0688d48843f346468d8d0b1a1a33fc5718cf684331b74549421786022b241844211860e2bc4180420f913e226c552411b82362a620e7c30d026b0ca418440db952613fc09a40d78c3a188c03c40d1839e1d8454940b989fe167205ac3f9153102762fb8664813712cc04cc2811529021603e848a80a718b43138078809b178c548400b841e08440428099014631bc04e80d701a2002c026809b016a31446208c53180602e40298c05188614fc5eb405397ba2fc40298c05188615dc5f3405397fe2fb45fe8c13184a014c61c40d181a2303406d80911841035e06d809101ae309461d800b18a5084604a8c98841f326c65540e3812a325a051c0e3041e035461d80a301ae309a107cc4f01aa30d46168c4d18862b5462040d58146308c61080b90157025c60440a3812e0344607409781aa083c10880a30156) (ReplayFast.packedGroup 6 0x334466c4407832237ea202c32f01760c021d2ca550749001e6688191066e37140034401830633d2039c07312710ffe68b8ce10441088e11180d287fb3c1c52b8f08832337bc41c8df0831b06440c6807a86772a4c67b8d0306750fee54c8411055a03521fcc0b306320c0a1facebb1c3e0fce75483d79c6a0f5a1f8c36b1d590fbe13c80c487db0cbc053830487d30aec18043e7820203ea1f2c1bd02f1037619b80dc879f33ac67f83ce87c70d046e843e18f7e1f1403c415789d6055a06ec33901b90b6609382d887bf269c5a789a485a7034438b81a6829f0b4c0a743dd824604ac087417595261d6c0ba43a3861e0e8a1edc0d31a2a34a21ebc1731d2d034e19f80d2818b0cfc06240df867e037a154c33f0551030e19f80c284fb0cfc13e4007867e001a1e9c8d501820c0a1b1c1c9034d0bf64238362843f346410f822705f90f3e0c18d148793150c2a0826a811b103c04643c794460a7a1e0c6770bc202ba1dfc15d02b20c54275856a877b12ac04e4017830205ec5514011802e004408742638bea098a19fcd37062a34d2047c33f011e0ee465a408f811e332a1dcccbd197e2b7c65643b789fe0c8a041c52d0a6201e2028ca9500a20cbc1274023911a2d44447401f80f606f40388023004a007c041439d846e0e7216bca750ea6147416b43b1909a04a21d6c2251c690eae4e986770c2e19c21d4c90512220c121d2c5f713a625721d1c31715450e7e0da80b303510e761898308813b1d6c04e415f82ba2b0c0af431d81760c721c4c7d30faa052a153c1a9159a06b2079c2a701e6342c6868d0319ee2b8c67a42c7836a06ba162c101029d0b0e16182c681fb03f416340e981fa0b12069c0d301d10cfe0478ccc858f0cfc16340f1867e3a72043c0871c62392a077c0ef04b203c46e0436d81de36f21a0c0ef1b75021e043834081f3393c07c4361817a0e2218ac745152109260da80b3024e0b62101c2490556080a004c9d900110a361468a988497092c18a42df8f8a0b7a190c4ab06d9044e1b08112812f0c8404b40c98f0e0322104c2a504110e6e3ea87d300f10e6652580e0872f2a640e280d4872b02fc181435f94462a62123ca99106a292c123431586be0c521c9ce4d01f10e4605f82d2805f013c017438f836e06c455142d585aa01da14cc299017e0bca1c4c0bf00ed0d6e196830886b320d454c42df89560b7a02dc06700b619ba168c35906b601da14cc29905a20d6403b4387865e0c2a010c2c30589007e00f802102b50e1671a817386823924043402982e20792013c17315250096012802902b5008e011802702b50e0e2b78b090ae10e06100827086ff1a9c352807884a728c41294285850a03da1bec7e31b5d0dee46f88d686ef17844db893886eb2a4c67a822719fe3452004c763001106f60be81bc86e70ab420a840286e302cc137409f953210b404f415182a22a4a10fcd1b043e33d467f436f949606ca1b6c61500f90dae19f8e9a8227048c08943658d520d8e5278a1684331d4c10c434992ca2ca44af4347944624ec591894086571aa45268a1684d31e6c1344297852e2a8a14fca4b142d08be526822e845708ac14f420586563a0407f80a104b2081475242c386560b0a07bce81065603da0f6c22b03d90a6e115829a868b03fc740832b014209641028eaa810f0cac04342a581fe0a92062c2590189001607f8259014200146e740e984b203a20fac0ff014207d469540ef84b203ba157c259055d023e07f808e819f028412c80ff019e386a13ec0a101fe096413e41f381fe02840f940e78142096407f80e6800f028407f8259000e37d21a1c0a101fe07d469240e581fe0284072409581fe028404a40dd81fe028406e409181fe028404840ed81fe02840768d0081d7002c07542cf84560b3a0cbc22b032d0a8e11582a283e308ac0f8429d84560a72163ce81058d0b1674082c481f30cac07c40fd8656394c07e43419d023a2219fce811d15099608a8264824b0484092807685bf146c31682de867b04b409780768677060c68c42db894a07720ecca9103b2125c33b833a85271a9435387510bee0a4c03c82db00aa0272123ca23048d09ae548826b06772c8c0f0426f836a09ba19ccc430b66310219bcc030a42301219ac127039206b2199c0a101fe025411d81a2851b29cc070428b85160a345514085894212340424331816606d413740a38f3e06fa005c0ff1936028c00540ff98c6013463240a19522028424f80fe8657395c4798e548147028c047432787960eba192c05d00ce167a191c5a300b6167218fca99149e091a03fc4f900fd0c7609381d1034d080e1018315843607e20a6c4ff029909562168402816f072412a4097877a10740464091812e024405b43119b6e3732186ce971d510bee04e85f705f50bf66708ce885f7017433642f99c4638e20f3c05f03cd09666b987871ae9095609381a6843b08740fc405980c201642cf406384aa018c12c42f793a6027217ac1d315450bce1838af306050bbe308861500f10bb66748cfe85d312642d6857085cf105406a42e587860eba171c8ef093a13a439f856a85c3129433480670b4105d654985f709fe295410c40b1815a02c403b417382e62b640ba42df8926021216dc6290c4a01e216cc1c9035d044e08982648333186c0cc42d78c421ca2019c2410162))) (q (ReplayFast.packedGroup 6 0x2a448880b30609045e1248a928197032c1ea83190a6e0c14488805104922a4a065c2bb07f102c66858d0d032606340c58295052d02b60e182f481531d4c09540818f3e06fa000c00114ea2a6201ac5d700c5000653c8a7500021cd428e841c804f1cd428e841c800300041b483670162093401381168003000439a851d083900ce549837f0431008e4888308800309241ea824d06320004011891101660c12011c0511525000600082bb006900063108123057609340118319042e0ca454980d5016a10b4207842b069e046441b8833000202a40198501111202b406585f913222572019c24d06320c0c29b80270c420004019808100f2266404241238e6a147401b40ad8516075c13840a9849a0c64181853701aa18843c280a90bae01e44cc808480470934011832f01760fa2011c2bb106e20cc4db800100461cd428e80d9015a216c42b856f0b5902b628e89390bae01e424881228067085c08b891108b202c2011c4ff016a04641268319004e085c18189110a6e02b40118033043a01dc04084ab00f1048e39a84188227270c2eb814281f7049c1d7400181f6000406440fb800229d454c40e3936e24e2065c1c702f1032654c883506dd0266107819a810707141d7406786ba10c201bc49704e6019c135403588260d4c06a40018002147439a841c80030f5404c824d024603ec04c824d00021e1c1ea8027006a26dc0aa82ad056e0aec1ee810f075e095c02881bf006e032410980e301960e34089826d009a020a0aac3ed063213fc3a9821705e6244429b83228107077c49c405194aa066427f8753004604a43cf808300a204ae27f832281f709245494035806a0da423840998a6a241404c84ff0ea609341ea8a5500461e7c02883228133092454940398f3e026201bc037007206fa05cc5d7127100ce3a980b88003000439a851d0839000600080330d520bf2019c2491525000618c8001006a0fdc1b48032800329d4126883507aa048c5118365152626dc3c38939009a0ddc310802701f6043c000403381620bca013c04f006500065498a2307da0c6441a821705e6244429b80b1000207ec14f81550942000c24681bd03720fac013850106461694383806703c1048e1a98aeb075e04ac091820108e302c408b446f9a2a037a1c4cde70569089e1f78227071111b63c287e888872a546e28229088507a61f081e8889707ac17440578446112c069405580aa015c04e446b9c6a03e21c3c72d0add029e053838688d30db46e844678efa09a206cc1df14460352045c08b01b1119626f887285fb29dc51182fc88c72414150416583222bfc0b24461846e0e1a22fc091040d11066f3840a8237043c08d4165855a0592218c423086110ce6708ce9041a1102203ce251c710fce529817a813f0d34209809e871333840f983ef0802031216bc3f31d750b16539838905f9053e009814e855f1cd416b42a986a20b12077c2a901dd030e06180ee819b0aa4157408b8116033215ac407056910362038e108817101c707408f811e103206fcd2f01bd0fee664840a879f0fec54c40e181c22a621a7c4331531080e1a7820283331a942fa819886eb0f3c1ba4219952613fc10c4343882603520fcc21503f1094e4788252818b0d0c06243ed846e0c641f644539a2a088a1e7c453079d05ce0b98e3508bb385c70f415582aa08fa0fac2ad018d034e0fa80d288b7052c2fa80da854313fc19141dd8b5a0a840ee4459843a008a213c3e1084e01e222bc1a30419076e11b81da873b0ab41ce40e194c62884070445589f605aa20bcde5082d114e2258d1488a3099403b444f8b5a07ac2b8444d894a169a225c22719ed09e613c80c4889303c475643fb85a20fea13cc29b04f1111e6d78a951b8a08a4217406180c215aa222c2371529110e6e6843a88830dd40c18d14887f34b406f443d998e102a21dcde3082d10e60d18cea8537068c1104231853606161188184886f36e46e643ff9bc6105c705433794460cda1bacceb19ea0dd467f83fe886b387c1c2427f9a52034a11eceb512e23ada052c0a5036a08f213ec27d045209fa219c42508631024136442f84f609fa213c77904d100c60d3803103510ff61fe83d515290ff61d383fd1522185c290851d034e0344119442181ce08941424205840a06140f68230883f072c05d81a6883b125c2d6827285af1aa416b4233894a08ca1fec3a715220ff439a8315054e06b406882e68837070c0d881ac883316b413943fd9522185c0ec43c7952219dc24b81e080c301842b7433f91e6237c181423f906a0f1a0bdc90f047d05e60bd817880ff137c03f43378f0a21ca0c6cd0b031a3432173c5ad05b61294150cb190b4d0966251807883ef241446b419195320ab417340ff89fe295401140f785420612050c191066e334419f80f704b2028407f81f71c890cce6688337066508160c8833719a20cfc10243458322334419b833f068909fe0c8827e800b334419b833f000907d619b8cd103e90ad60c882b4830f06440c340cf83220cdc668833f019d09f619b8cd104f907ce19b8cd103e5039e0c88cd1066e0cfc0734343866e33441a140e5866e33440724095866e0252048c3370121068e66881a281db334419b80ec81d73344075400b99a2002c66e8cf281170ff4045418587fa061220bc1911bf110366688cda8817) (q (ReplayFast.packedGroup 6 0xd8400e429786aa0a5a157c1c907bd0a1e346820e84a7187412941779936306419c80ed15220f6c2298d2104120abc67b40db81b62a4a04acce119360374674809502ed06de2fb875b033d065601c8286812f06dc04b417799c205dc1ab401187ee044400882b906c2065216ec35305b90fd62d6867704cd0fce047800a82c3058403c43ed8c26024c0d3418981760cbc0c443eb8b1a04a40f5430586520c120abc31502ad0fa60e682d7078d05863cd8160820f0b7c08343e7871e005a06dc6ab01b50e1e05d8386877b014c1de429b995a0a6a1f2c67704cd0f7660c8c2d07b90d3e60c8c9b040d0c9675f832481bf11bc1a780de85372a4464d823b05350eb61d68e0a83f707ec0f043df825e02fc0d34101825a040218fc14b063d0b5e068821684bf0b5c12f43dd8672001a1dcce9907710f664db8617134d0f3e05e80bf079d0f5e12081f4875f387c1d7430781ca0c1a004ca4700110f161f88ec707ad0ede48283b6833726dc0cd432587ea097a14ecec70539068e42281a284bf07c412f42d7847a089416b425f86960f6202cc32500b2097a07dc3c501f5059e208816687b30b8c0454091993602421ebc3511d7e0f6404543af87ae0eba1ecc29d05c50f3607b808a85973a5c1d740879c6a021a078c0f105950ee60788eae86d70dac16543af86d63aba160ce251c7503ce71182c08017002c07940eb81d603ca167cef3059d0a8e77982a281ef3bcc07b43519dea0b3a1a5cef505450b8e77a80f6822f0d2c17140ed822e03b2080c35102010dfe1bf8a94822f037408b427386960f341394187830e0afa139c3b504e50eb66dc84428113271c4d68088875709ec705411b95320d7408d434188760d021bfc46906fd0d0e6db8342873710e422b4343854a0d0a1ccc2651a410e1e156831308c109e65498cf7030609e21bfc22908810dee0c183da86ef10a42118aa285ff0bfc72042639b6e098a1bac8f3062621ca07acdb901e90dbe0688753034d05865268160866f23bc19b430781ba0c1c64e4343868637146e6436d90861192126c24d07aa03ea1b2c0d10eaa069a06ec0dd087a0fec1dc820686c702ec0e881a686af115c1ed8221069f060c1a6432b944620d4195429b840e0a6a1a6ccf505350246048843d07f60ee422f41df81d6077a1a1cde908150d066f4840c856b37a415a42b186da0ac2152c36d1ba509fe1a082b084c70d046e940df9a2e037a110cd1704fd023e0478cec841b023c677400b811e002a076c0ed041908260768220822f03b467540dd81ba0822072c0dd054902460488208814f14bc08b405781ca015a00dc237014d006600d80188217042c54942538d56098a0c5c18b153101fe421807e82f729c40bd42279066119a0efc0f303be030a0f9c0910549071e5498cf70306094a0c5ca750315067e25283aa818b07cc062406580260192062c227018906160e38184820b20cc0cf40c790a22a62006c013001a0414063427b882e371413d40a78632029a055c3d90155036e549875b0be2036a03fc6ad00fd02264b4808885bb08e409382dc86772a444db80ae8567371454a82290565099e2528266860f32b411d830683bf066421f401f8f7e077a00ec12506c5006600c801d003d0cd64e989aa85630ac46e28dd0840f0374103433390620dea183ccb50879014646f852500a105065518971028109561a6825482df16b40b742e384720b8a17ec67704cd094e6818d18829326dc0a441fd94ce1cec129411b82362a620fcc1fd03f10bd62d888fd0b450bce2f0864482fb1d54173417b94a21d644e7817a821705f408542e3876a0c9a16ec3b507aa0eba14fc20306c10a5e1da83fd075d099629b80b315221cd420e41018202099214ac67700be19aa0aac2e30e7e13a458e8154839b129433b8108824707341e88122834713fc52a81a2850f244407f4273848203ea0cac125032909b60008a908337185c0cd411791be137c08b40ed86662a42069c3431531015e02b80d2806f00dc54840e581ca03b2109c7350425019e0338a9882cb059454c418f831e2a62090c2450241095e1ab83e6804f244401340a98e8602a2127c75f07e5027e04f8a98829f003c0a7423587322a62098c5f9026219aa117c61703dd088e2d78386843f2a4410cc0b31182086429c83830b5903e61d680f88433234426f87d50c2e274c1cd89b7021a269c33b87d3131a267403680ae842f0c5439a81aa84270c5419a4201849a10120fbc4b30299005e00b815c83db2a4439a861303b107861f28a9282431e7c127410d8bae0432088c12102020442040c893010222420efc77b04d1033e06782850449071e14381ec8347241409440b981720e6a012c071004a0b720cdc9d307bd0666674833b1a0a087a0c6c911120a0c1a0b3c20b05b903b606e82a5196a10f467580ed06ea034a02bc1f300ad031667b80c480d723bc0b34065801a040c035806482ef08ec5484115952601dc08a817683172a64354822e82f30d841b140d381ba0a9465a843d040e068c2198ce103e6034c200822280030934000415591de12742b44107820e109a095c83103ed048e196842b0469009e3cf824e8003009c00080c882330ca418541178b5a0e0a065c187057902a64e0825280a3137c1c14027804e02a41ea8905106201441248a928153045c06583ed0632) (ReplayFast.packedGroup 6 0x1f0454889d3045d028609280bb042204f2008ca910336306407282ab19c2023c0e38d21087e2a4c0c18cf7185a024417683db000e028464d820907de0a9454883f301860ac401b878511de38040dd8a951b8a08a41bf8437077e0ffc1128011144628241b6810d020d02861ca8a90806f00dc0cd8a90806f00dc0038a9105f900de01b818f1b5e306407282ab19c2023c0e383f3019a2a4c0c18cf7185a0244176846f04fe00dc7208e01037634841ed8c9b0686098c10483ef01ea102c1df8225080e0e4c07e813705060e1407882b5014104de1558a93030633dc6708c9b04120fbc2234037826e2a44310873513a605243938036830f3384616809105da060c2298c9b041104de7008daf183203941558ce1011e071c1f980cd1a4210fc13f8a93030633dc0038c9b01ba0bb41ed8343044a061c0e48e410376385c17c839301fa04dc54886170176085c0ec413784120fbc07a83ab1c3e0e14078844705020a1409b401195263904203839301fa385c70f838501e20b3c04582e3071211241658ea300223a3a09bc3b907120a741e28ea31d760044200400783da274c003822f1521005e4e9822f1521001e5488007093a1f6c1fa400785562a4c0c18c1901ca338404781c719ee0c1c176846f1a420f6c548823b033632b41a78279054a390412283f301de0ac454a8229037636bc07a8341002e04dc0c48e17185a326c0798339000e0cbc1608e1f07260d5c16180f1056a022c07b83890772033c6e24137802e0aac549818318320394670808f038e33dc18382ed08de34841ed8a910476066c656834f04f20a9454a82291b5e03d41a08e410c2e0fcc07782b11c0208941df83ab080e0e4c1618137039602ec10b81d8826f326c11282ab152a08a46568a93030633dc0dd8ce1183230b41ee8339050637141c28421080902860458e170781005e09b82ab1522066c30b824515262a5420980a10416025c189839d065a0ca433b82f303b20cec1388315009a0eec00b40a195262a446d786170142072c05d821703b1028664d82ab1522066c7208a93030630640728ce1011e071c67b830705da11bc69083db047632b41a78279054a2a5411480f50682385c11282f9072606ec1f980ef056203cc1618e010756387c1c280f1185a0f7419c8281050a0ee41c483c51d7602846e24137952204dc3ed83ae826f2a441558a950336091409b81891c2e3a3c549818318320394670808f038e33dc18382ed08de34841ed823b195a0d3c13c82a51c820fcc07782b1045236bc07a834101e6008416a8a95048a385c7208229037608c4751822b088d0b5664d83dd065e0b521d7c49d0b5a0f9216ac2c11c3e0e4c1ab83cc826f3a3c1558a93030630640728ce1011e071c67b830705da11bc69083db152208ec0cd8cad069e09e41528e4107e603bc1588a95045238041128441057e008409b8e011d1e066c7208617152a08a44e981bb0fbe1f846e2843707fe101c1c9836b075e288c08982d4875f0b3c04582e31c2e0eba09bca931522348411d82ab19c2066c656834f04f2060c67b8c19060e0bb41ed8daf01ea38041d58e41152a08a4072808f038e11bc1528441044a101c1c981bb1d1e0fcc07782b1057e00841b5813685ab0db40f442a980da113a09bce17044a38041558a930306338467b8c19060e0bb41ed81bb1b5e03d41d58e1f070a0b2c1c483c51d760a3c1428281088d040e168813702060b5204fc09f05520e4a1e7ca99055a0f3c18143af875e0e221cac9d307b1090e1218394881703d41d543bf844a0efa1fdc9511d450f3674781bb07f50b3622482cd03760f32202c3b901e20f32200ce8f051d0c6e46f831b03b50f0607b828107810fee1b582cb079b0ad41c483cc87ef16b4226409f9d1e06ec04f43c1850a0ee41c4439181a20fda1b9ca91136e185c1e042ab952226dc30b82aa846310b41b981f507f20e420b9ce4102e61122115c341065e0b041c983f1071203cc70f8021059208ac04582311d760d5c186429d86a20a74115808b046206ec75d43c5845608c404542c594c602a2095ca730a3e237c162812a868b3aec0f840ab83a610a419680aa813f0b241e2400580ae03146dc80048023004404f42f3892e0bca050c0a11d320d12151cec10545065e7608196853b3b0414e41f19d8207c21f5cebf05450d2e75f834a87133afc14e43519d323aa2147ce97051d0a966dc82a484633b1c11842cf9d8e0d4215acec7059d08ae763822a81e70ad407942bd87120af215fc389057d0efe15a82be84f709ec706432f8876383213ec27d15290c7e2c483ea837306e41df430f863e2a62004c90f00110c16197839c84bf3afc12f42ab8e7e0aaa14fc237061e0c12101c33d022d0076101829f00390fe605e800c87ef085c0ec43df842e00da17ec617136e02ec0e88217078d0bce25282fc849707fc12542ab8cee125c179416f892e05ba0c2ce8f03760612133c5ad04cd082660c8c2d0672082209dca910bae04ea154c22505f1063e54c8a4b144620d40c7424b8556092a14fc2a9053d08b6511822c85fb16b414882fc80e701cc036844a803f213400f4357870a089205bc5210a3a02da160c45d05810a9e54986a902e90a6e64d8ce10536082418e8c2c84a7175c1294255862a1cd41534125856e0ae409283628023104c008825486ab)))) (q (q (ReplayFast.packedGroup 6 0xd9c1b480cb152a37141b0800106fe0dbc69082f907de03a408182c91c3e11ac1f88107061a0e1472088d308c500ee01d8045152a0acc136829b02ee007c548403b804a13fc1b984090006001c12280d301aa078c1b3836900760d840ae815b067e0dbc0d4804d09d614740bd82f5044626340fe8028805b00ac549802c808b001c1b3836906c201ac0d4404386de2a4418a84ff14aa26dc0b7841d042224440a680590bae0c7a00fc07f032610240238045008608940dd84031c2e0ddc0658a951b8a3a8c16e800106fe3a3c690801f04a60be407483ef1c820f8416481030726111c70f83f105020e14142830d1d760d140c28197011500b6548875b00e100ae20480250006001c21281810056100c1a9836706d20d840168111035100b61b283151522292c2048047008a010c17381d90a320bbc082877d114605041a3402b881210940f14025800e000c4ce8005952209540ec4003800e049c001809301762a440ec821701a2072c54989d305f5000e0038093048a04b4097810f000600140128007024e00b2012ca91106a288c33b851f07920c0c1ba877d03d6175c19d400580060dcc67080071522049c11d8c19060e326c656820707360394047819901be002c0778c2d0672015c1588a95045204b4097810f012600741128e010376034c7478005000e049c00188d30059001672082111222385c06580210056147469080c5021a0be41c9836b004a2a4c67b81830236001475183ff013d00ae0038a91131a264c1e382d705c100960dd8e8f06d6385c07f8dc500ea040c0f58e1f0bae0e141658107131a0c341fd81e48007001c096812f021e02f40e2800314ae292c05a4003800e04b41b08a950a42000c2808a91012609142d682e703b20bcc0b587630e9e1d0c48888fd02e200ac1e5802480570d243cf83a7037d000e0038a91152a068409683610a42024c122802b05e2000c17384a50cee0bcc3ad8993074e04c4128821503c100ae0038a91024e2a540978219034204b41b08521021e024c1228309122200ac27f85f70eb605ac02d402b9522001c04982450006125c252867705e60fd43ed8993074204c40fd8270804b086c128401d800e0dcc12282ad0626105400e812d025e2a4454a838700ca086429080bd06c206740d08309038a07fc0fc8025122216b400182db02d601ec3ad850100560782032c00706e6007454a8387152204bc049812d055a1054189824507ae063446088d3024a04ac28084ff00ca2a4c03b81f90cee26dc0578003092e0134079412b82d616b2092c007038a0194280816b0b59007654a8007003a0d9c1b4836107ae234c1c3836505cd020e041800705b20c54548816e81072a4c1b782a0803b2a5400e8007152a0e1c0928a95070e0644469821f01060b4c16d412587ae001c4c6852104ca0b9c06881ad15220c5430b83c68107234411f402d81262a4411980d107bd003e096800f0026020a015c02d0056057a069c00706a6034a07dce1f01f5047e06883b71525044628e817c821710dc085410d86fe3712085c2290681041e1a5834505c6022a081c43704520ffa07dc23d04bd03d6003898b046903ce0de81b8819b001c12b81270199038e11d8cad0672371460c844704fa055467040cd82f20a5c00340c3815a069a050c3510546022c07b81f103763aea04fc1730649025e0038241076603ea038c617046501ae53a832a806f0dec1a68220800f2a4400385f70eb6067a00fca230255007648888c70739005e4e983bc800f001c0cd8a9080230be411240078022001c54a82370311001e0038a91093a274c11787db07e9001e00b8a99152226dc00389d302d1001e1558a93030630640728ce1011e071c67b8c2d01220bb42378dc51b5e0f8c54a80111c2e08dc11483f301de0acc00b8e41000e34841fc83db19360c44104834101e60fbc223832f0582387c1c9835701fa0f34166801d1d45006624b83f4802f004400b83051529005e00882ab1526060c60c80e519c2023c0e38cf707e630b404882ed08de03bc00c81651c2e3a8c54a8dc5056608a411b8187006e0aac549818318320394670808f038e33dc616809105da11bc2348011062639041e78c9b1d1e08241f78437068203cc00b4019983203941558ce1011e071c1f98a93030633dc616809105da11bc077801f00220ab41898007037629d45008a071a42072412183db19360ac410483ef054a2a546e28237073a10dc1fc891100d60064038820b05a204441aa81f9043a2234280810b00f6000a038c00705562a4c00f8a7500222a5418982ad0376060c60c80e519c2023c0e38cf7185a0244176846f07e603bc69083db0562326c10483ef054a371421b806b046e0f4c4fb84151522274c30b82ab093a07bc3ef87e10b5a038c2b68383009a055a035ca95046e08c47518313055a385c1fc835b039e0e741148243082a3904223822b1d1e082c14c82d1012e1094088810304ea09c41dd837907cd007e1ca8a9080330aac00f8011055a10545498a91136e0c4c038817f0032056418a804d0272188c30e80d7028e13ec08f82eb02ce050a01bc237073207d200bc021013d00460088a99006e23bc54882c5093a01ac5348835045a226c44f801702c61f6c133406b8192004601b8011152204ec3108735093a01ac4e981e8802300dc00380110142) (q (ReplayFast.packedGroup 6 0x2954094403586e6338460c80e5011d00ce00080f6806320d454c401f803e2a6200dc01b153100be5278a988013002454c402d866e2a62015c113153100a61d88a98804f050c54c402582962a62011c001031d008670b82250869007e4e18142803b0a0c07c401b94ea0e7a00ac23b1521004e04986130351003e48284a509fe16a2002c319088a0ea2000c0010166001400782e70a3a0e7c1988093039a2a42007c0d10eaa04ca001ca9107da0e440e6400180022a4430b800500060c844db800713a6089c120800f04ca02fc29085ad0032073424b83c7052a034418a85f3035a01e409684df014e115408781d50045003e54889b70002185c006c3e91521002e28c84df11de0ba2000ca95001e02f400a8013000e049c00280010a3e24140058179034e2a4c06884ff0b4616b2005c001120a147c0018a7906650006003800b00022a42005c00f017a001c120800d044a385c15c8211065a244418183171c0239041ea800b01a63a3c00a8013024e0dcc6708005185a07cc19c8c19012208340cc81bb1a42106c0bc81a703be10fc5498cf5012a034407f829b0562371401580cb06fe0a2414580b100420be403383ef07263a8c081836b07e203ea007c00b000e049c00e800f152a2a44000841b0036001c54a83d515220004007801d024e090405f8243009e00bc157821104ba0654549401b838a0e5c04b840f0812006c290801f000e09040e9802d0159007e0d683150839006e14f80c2801f2a54548800f0a42006c0038241024e0f5400082bb000a295427f841d062a1d0c39e81ad01a2077419184b300be017448780270112026200dca930051003e0038127152226dc0078145083a146400d81ea803b2a545488007024e147c0028001083a0c54109811f0359006e0298034801f000c113400b800e049c001800f0016089c03f801b0a42146c0f5836f08b5006e00d8a9101ae021200dc00f00fe000c113807904a62a42007c007152602dc54882130839002e0038a91042602dc20e40059522002c003800f056e0ae419e8003044e02ec0a28a95063607b40d3841f000a034454982ef09be13f4030806f02a1003e0058007001e080454a400f8016000c11380070176003c18e8a910036007400f8217161203440e58a930bee19dc02d8261021201442eb8258803f007400d83c6803b185c548401b936e2a42007ca910016000c3098a79136e0cd2005c00b00362a52005c31900160ae415b8a91067a2a540cd81da8017029405d82c703a20e7c0688a9313a618ac17d400383da0094751801d1c02003c70b822506e6338460c80e5011e00c4183819900162a4411d8cad1936081c1cd80df01de0acc0658dc51a42001c4ce8003131a007c0a283c6803f089470b837319c208ec60c8307195a081c1cd80e5011e066406f8e01006e0dfc17c8a95045206ec05d82ff185a0e4c19c801f018a03f45498cf702060b240c1827d1c3e0a041c2828508920d4475d8345032e022c1028daf06fa1f6c1fa4031952200a454981b68053001c05b8213083900960078003000e2634012899d1326266454a800704e62a4405482b700020d8c0148007152202dc109841c80532a4c52a84ff049e00c418a81450e7a06b4290836101a2053c17a804d005100960038003001e0ae415b899d000e2a441ae801f039a2a4c21680d102da1d5405f81ad004a0452018ca91092e1074031826b0bae1a3c0f582870209009609f8450803f1d6c119400f800e003c00f8025085226744c9803101562a52018ca95024609dc54980d105f50096007801f000e26744c98025001e007c020803f007a000c056803104ca14840d68a91062a1072018c00f003e00f401f8007008202b400181a71522000454a4025952a048c19683d1152602741d284b30241003e54a80070766000c12283c305ca003c1b38361004a000c0188007131a267418a83c6806306a4088402b814607dc01c401f8006001c122801f152a011c015803103620e3c1d18118806306bc0e083a30232010a015c04700562a5400f8003000e0914549817500662a4c52a8025005605d40238a95003e000c003824506ba00ec1d1803113a60a4a01dc30b02220ca41c781a88067263406c89d30066015406d82a702a6052c0d481610efa2a4401d8117017100ce0158a930bee29540238a95003e000c003824513a602d402a8033000e000c54a89d3152629540ba836507460114149803080670c0c18581a3065200cc1c780310085011e0128a95003e000c12282650a42087c01d81ad01a20b9a022c24507160e34193899d05ee096c04d40439546075c046403b83620e3c016c3a3026900ae00f8003000e00ac00f80250006001c122836706d20d8419f802d048a001c1b3836906c2007c0d8838f07460c2c1948a94805b06a40d7851d03860e8c181818d010500ae54a824504da093420d81d707460ca4184821f0615007e1b98ce1183203940478025185a0ce4048819900060074700800b000e064c0158a9319ea0bb423780ef005a00ec1b98ce1183203940478025185a02440cc800b03260bb423780ef0812000c00e82251c02001c0dd8a911936082422982b1008a0dcc6708c1901ca023c0128c2d0122066400580ef0562001c5488003003a38041228835003e0d9c1b48361067e010a022c0d300ce03547478e171d46) (ReplayFast.packedGroup 5 0x2a4c0c1846f031e34841ed846919c203ac07782b30192000c01d802907de00e421b801106be0d6408e828d1c820e4c07e8007047206246168e171332089c1fc801519ee0ce40dd8c190496080c5488c9b1d1e0c841b5800d195a038c00c88ef001500661978daf0042033c165801880133a8c164801d019a0ff4656801f000203240038999044e0d6408e80e113360d7c07a800913a62a5411c88ef05be1264236829100d2079c41481a50e9e17cc107807909f6020200fcdaf088e00f464d8449019e028200ec001001e2a4c0c18041031e34841ed8dc5086e03240038999044e0d7c1ac811d051a390407a8a950452091c0dd8e8f07e200cc1a2830d007e36bc3c288ef004e0b7c0394019851e010a006c00f1526001c10980b70839002e0008247093a00ac00f82a88007003c54980071522000c10980b70839000e0078a93001630b405d81cb0005002e0008cad001e063c69083731526060c01483ef19362a4401a81c7008211bc6e28e0107b60dfc1d682c108d2338407580ef05662a541148225057e0d641af801519ee0ce408e81bb1832038c141801d01fa19dc25282f3003200340008a91048e0d643c2802d0016270c3ed826905de02bc190806c801b36bc01780011c0237141b9800f1526060c020818f1a420f6c01483ef075a33dc64d8a9101c60a0c01a81c708de0dfc160801d08d2338407580ef05662a541148225057e03f4656835f06b2005419c811d037630646d780e7010e03c402280011522125c2d68007152a08e4064824706be0d640078a93076a045c080809301ea266419d807d001a089c03680c106c207541c040459d1e0b2c14680331c820d14210828e805f039c75180870592112414680a11c821082014c00f19ee0ce41b9800718320a6a007c00f0052030427f875b000e2a54017820107ed010e1a28032805300040078007152a00bc100824109fe0474180875b122200a40a6824709560092017ca91000200bc28d80070192091c0128999044d00be0178043008a06a418a841c808b001c3ad8093024e0732021c001031d003e28f800e808300040208c2d06e633840038c191936037400a839b040e32b418e818e80830dcc6708c190672326c076403f885e00f2008ce170021003e2d6800e807b09ec01f403b9c2e00f200dc001003606d4003401b831e010401d80d1003607345484041800e02cc0d5401b800e18bc00d80c8807f387c1ab403d857a089201dc371000d005e0258049002d00ce019800107d5003e3ad800e8073042c54a402f800200e401780b3000d00be1af802f03662664113830f06422a42019c033011500e615d80c6806f))) (q (ReplayFast.packedGroup 2 0x60008030801300040c5400780020092001c001000600541b98ce1006a03ac00781c700822a4c0c1846f01de33dc19c811d0376001c60c818f06b20d7c6908a951b8a0acc1ed8239045211a41468e41031200a470b803b185a0fbc21b803900220e4c07e800900022a541148dc506e600d400781c70082) (q (ReplayFast.packedGroup 1 0x8c0da80b3152206ac00980d10399000600180010492006a000c003152613fc0598001000a000c5498001001202cc1374005802e05d40038005006d) (ReplayFast.packedGroup 0 0x30002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a400a0400000008000a002000004000000084020000824100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a400a0400000008000a002000004000000084020000824100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a400a0400000008000a002000004000000084020000824100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 50, 53, 59, 77, 86, 91, 122, 145, 157, 159, 175, 206, 213, 215, 226, 229, 231, 235] 0x8a400a0400000008000a002000004000000084020000824100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 72 ≠ false
    have hv : Q7.OrbitH7.ext p d 72 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 7) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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

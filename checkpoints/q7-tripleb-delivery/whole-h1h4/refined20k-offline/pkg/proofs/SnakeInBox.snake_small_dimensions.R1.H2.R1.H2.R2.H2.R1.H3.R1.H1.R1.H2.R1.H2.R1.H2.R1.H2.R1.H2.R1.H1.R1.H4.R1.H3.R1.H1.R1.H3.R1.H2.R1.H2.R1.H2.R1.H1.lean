import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de33c658c7)) (.fork (leaf 0xee1d439863) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1d22a453889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc5a899) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee3646b897)) (.fork (leaf 0x13224444809) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c63867)) (.fork (leaf 0x1be2fc5089f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1ee3cc6b8d3)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1e635469893)) (.fork (leaf 0x108175) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea394718c5)) (.fork (leaf 0x17627c4d893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1ba3544e895)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x16224447889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2cc52895) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1d239c54869)) (.fork (leaf 0x14e29451883) (leaf 0x13b846))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xbf57723a)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c234467891)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1e634c59873)) (.fork (leaf 0x1762bc5582b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b22644a889) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2ec5989b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b235c6a859)) (.fork (leaf 0x15a2744688b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2023fc60881)) (.fork (leaf 0x16e2d459833) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14227c4e891) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xb6565234)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12789e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1de2fc578a7) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422744a81d) (leaf 0x13583a))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822f45a8ad) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a62cc49883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722dc53897) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2b452825) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xc6d8623e)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61dc39863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x15e2b4558a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1fe37c6789f)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x105603262))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f22e45a899) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19623445883) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ce38c53867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xb255d2b8)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x1622bc4782f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f636c698cb)) (.fork (leaf 0x340580a012223846010) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x18620c21803)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xc357f23c)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 5 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x101147) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15a2944682d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe619431823) (leaf 0x2023e440879)) (.fork (leaf 0x1762cc5583b) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b235c4c859)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5b036)) (.fork (leaf 0x1762dc59893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c72869)) (.fork (leaf 0x1822844e899) (leaf 0x13a844))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xba56d236)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x2022043c841) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x112a23)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d239c718a7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x1be35c678c7)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16a2744c895) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xca58d240)) (leaf 0x1de344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 7 4 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1cc29833) (leaf 0x122894))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722c454889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45a899) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee35c63897)) (.fork (leaf 0x19226444809) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1622bc54831) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x1378be))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1ee3cc738e3)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1dc39867) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1622bc5382f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1a224446889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23a472869)) (.fork (leaf 0x1c629c51883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xc157b2f4)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1a233c48851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x124898))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17a2c45688d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ce39471863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd619431843) (leaf 0xea1cc32863)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15e2444788b) (leaf 0x12b826))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x7)) (.fork (leaf 0x1762d459833) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1822844f899) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xb8569236)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ea3646a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1de2fc5782f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ba2744a88d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2644a893) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2dc4b837) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xc8589310)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61cc31833) (leaf 0x123896))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc59873)) (.fork (leaf 0x1762b4558a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846e8a1)) (.fork (leaf 0x1722644b889) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xea1942a845)) (.fork (leaf 0x10e1b9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1962ac45883) (leaf 0x12a824))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ce31c53867)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xb4561234)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021e43a869) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15e2ac5382f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1da39462865)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a625449883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x19222424809)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12d653278))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xc4d82302)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 27 1 0 (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21d432855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d2394718a5)) (.fork (leaf 0x1762744d88b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f62ec5589b) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b23544c859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x73066)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c22844e891) (leaf 0x125643484))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xbd5732e4)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x18622c41803) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3a473867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1368bc))) (.fork (.fork (leaf 0xde19c23827) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c237c6789f)) (.fork (leaf 0x16a2744a815) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1422741081d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ce2bc53827) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x10616f) (leaf 0x121812)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 3 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 2 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be33c6588f)) (.fork (leaf 0xea1cc31833) (leaf 0xcf597242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1722a452889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16e27c4b893) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1722dc5a839) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ae34c63897)) (.fork (leaf 0x19224444809) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822c4578a9) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21dc39837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622bc5388f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ca38c62865)) (.fork (leaf 0x17627c4d88b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd219431845) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f63746d85b)) (.fork (leaf 0x14224446889) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x640a813024043084)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23a472869)) (.fork (leaf 0x15629c51883) (leaf 0x128649276))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xc05792f0)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e234467891)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x103145) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1da2b45582d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22844c889) (leaf 0x10960b264))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd219c32863)) (.fork (leaf 0x17e2ec5983b) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23646b899)) (.fork (leaf 0x15a2744680d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x5)) (.fork (leaf 0x1762d459893) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1c22844f89d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11b806)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235462855)) (.fork (leaf 0x104a07) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15e29c4782f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422744681d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1722dc5a8b3)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23746d89d)) (.fork (leaf 0x13a2644a893) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2dc59897) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1de39c6786f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xc758730c)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 6 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe618c29833) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63cc698b3)) (.fork (leaf 0x15e2b45588b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x2023846e8d9)) (.fork (leaf 0x13225c4a889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x10915f) (leaf 0xba15426845)) (.fork (leaf 0x1f22e45a839) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19623c45883) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1822c456891) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ee39c638a7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x138840))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xb355f2bc)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba354698c5)) (.fork (leaf 0x106a0b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17e2bc558a7) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1422744d81d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1da394568a5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1f636c6989b)) (.fork (leaf 0x13625449883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1322240c809)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xc3d802fe)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 0 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae35469893)) (.fork (leaf 0x1ea1d439865) (leaf 0x12581a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1762744d893) (leaf 0x133836))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b235464859)) (.fork (leaf 0x19e27c4788b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x6a054)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1422744c821) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xbc5712e0)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x12622c41803) (leaf 0x128820))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e4748b9)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x115623444))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x1ee39c6b8c7)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xcb58f240)) (leaf 0x1a233c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 3 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 7 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61d439833) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1d22e454889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x131832))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x11e23445883) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1622bc48831) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13e25c4781f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xb155b2b4)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e635c69893)) (.fork (leaf 0xee1cc33837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1de2fc588af) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3a472865)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a228448889) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239454869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x11e88c)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x10e1d1)) (.fork (leaf 0xf21d439855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1da2c45682d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x13e2744d88b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xee1cc33863)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23646b899)) (.fork (leaf 0x15e27c4888f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x4f01e)) (.fork (leaf 0x1e62d459893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c728c9)) (.fork (leaf 0x1822844f891) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x104169) (leaf 0xb956b236)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1aa3144a855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1ba2744681d) (leaf 0x114621440))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x1f63cc5d8b3)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2744a893) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x120890)) (leaf 0x1121cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 7 1 (by decide))⟩,(bitC h 36 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e2344678c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1e638c69873)) (.fork (leaf 0x1762bc558a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846c8a1)) (.fork (leaf 0x1422644a889) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13a2444688b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023fc78881)) (.fork (leaf 0x16e2d459893) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xb5563234)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021e43a839) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ba2744d81d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16625c49883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x11f88e)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b635469893)) (.fork (leaf 0x1ea1d432855) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da394718c5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62ec5583b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be3746d85b)) (.fork (leaf 0x12223c46889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x79072)) (.fork (leaf 0x1722d4598a5) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23a473869)) (.fork (leaf 0x1822844e821) (leaf 0x126645274))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11d80a)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x18624c41803) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822c4578ad) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee3a473867)) (.fork (leaf 0x14227c4d897) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x15a29416825)) (.fork (leaf 0x1822e45b8b5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63d479873)) (.fork (leaf 0x1622a453889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x10a16f) (leaf 0xcd593242)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 8 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xced96242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1622a452889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1be35c698c7)) (.fork (leaf 0x15224444809) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622bc56831) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c53867)) (.fork (leaf 0x17e2844f81f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1f63cc6d8d3)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc39867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1b627c4d893) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1ea3545a895)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f63746d89b)) (.fork (leaf 0x1a224447889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1c629451883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xbfd782ee)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c234467851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x102145) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1da2b45588d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e639c728e3)) (.fork (leaf 0x1722844c889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xce19431843) (leaf 0x20238440861)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15a2744888d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x2023f460881)) (.fork (leaf 0x1762d4598a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1822844f89d) (leaf 0x139842))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xb6d66234)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235462895)) (.fork (leaf 0x102a03) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x17e2ec578ab)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xba1540e815)) (.fork (leaf 0x1722dc4b837) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2d452825) (leaf 0x13065927a))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xc758723e)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61dc39853) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1762bc568ab) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x2023846f8a1)) (.fork (leaf 0x10d197) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x20230440841)) (.fork (leaf 0x1722d44c839) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15623c45883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1622b454831) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1de39c63867)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xb2d5e2ba)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e636c69893)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1de2c45782f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d239462865)) (.fork (leaf 0x1422744d895) (leaf 0x110619430))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822f45d89d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b634c6585b)) (.fork (leaf 0x12e25449883) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x12222408809)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3945686d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12be50278))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xc357f2fc)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xea1cc32855) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1da2b44682d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c23646a899)) (.fork (leaf 0x15e27c4788b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x5d03a)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c22844e899) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xbbd702de)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x20220430841) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1de39c678c7)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1aa2744c895) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x133e604be))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xcad8e240)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 7 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61d439853) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d22c454889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822e45a839) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1922a444809) (leaf 0x129822))) (.fork (.fork (leaf 0x104151) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1e22c457891) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee39c71867)) (.fork (leaf 0x17e27c4d81f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xb0d5a2b2)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc39837) (leaf 0x12681c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e2c45788f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x17627c4d81b) (leaf 0x134838))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x14227c4e89b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be36c6585b)) (.fork (leaf 0x16228448889) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2d452895) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239464869)) (.fork (leaf 0x1c62cc51883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11e80c)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xf21d439865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1da2c45688d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e6394718c3)) (.fork (leaf 0x13e2744d893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd619431823) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b235c64859)) (.fork (leaf 0x19e2444788b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x87)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1c22844f899) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xb8d6a236)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b23544a855)) (.fork (leaf 0x1021fc3785f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1de3a4738e3)) (.fork (leaf 0x13a2544681d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x17e2ec5b8b3)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16a2744a893) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e29c4b837) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x120810)) (leaf 0x3943a86d0cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61cc29833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e638c698b3)) (.fork (leaf 0x1762b45588b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b22644b889) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xde19c27847)) (.fork (leaf 0x17e2f45d83b) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023fc7e881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xb4d62234)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea35469895)) (.fork (leaf 0x1021e43a859) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ba2744d88d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1de39c578a7)) (.fork (leaf 0x17a2ec5689d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f636c6585b)) (.fork (leaf 0x13625c49883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2e45b897) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x11f80e)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1b62744d88b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x19e2bc4780f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7506a)) (.fork (leaf 0x1e62ec59893) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227448821) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xbdd742e6)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x14624c41803) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622bc568a9) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2644b893) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x14227c1081f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x15229c52889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x108a0f) (leaf 0x121892)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 3 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be33c6584f)) (.fork (leaf 0x1e61d439863) (leaf 0x122814))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1d22a452889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee35c69897)) (.fork (leaf 0x15226444809) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x10ea1b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de39c71867)) (.fork (leaf 0x17e27c4d897) (leaf 0x13783e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ea3cc728e3)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b635c69893)) (.fork (leaf 0xf21dc33837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1be35c4f897)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x16224446889) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722d452895) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16629c51883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xc0d7a2f2)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e234467851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124818))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622b45288d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b22e44c889) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2ec5583b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646b859)) (.fork (leaf 0x13e2444788b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x85)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14227c4e821) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xb7d68236)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021f43a83d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ba2844e81d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x17a2ec5a8b3)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16a2644a893) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xc7d8830e)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 2 2 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 6 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61cc31853) (leaf 0x123816))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63cc69873)) (.fork (leaf 0x15e2b45582b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023846e8d1)) (.fork (leaf 0x1422644b889) (leaf 0x106605262))) (.fork (.fork (leaf 0x10aa13) (leaf 0xda19426845)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19626c45883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622b448831) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee39c53867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11a804)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021e43b839) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15e2ac5388f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3b472865)) (.fork (leaf 0x13a26c4a88d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f636c6985b)) (.fork (leaf 0x16625449883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x15222414809)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10e1ed)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xc4581300)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ae35469853)) (.fork (leaf 0x1ea1d439855) (leaf 0x12589a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d2394718c5)) (.fork (leaf 0x1b62744d893) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f23646a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12c828))) (.fork (.fork (leaf 0xea15422815) (leaf 0x72064)) (.fork (leaf 0x1e62dc59893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a473869)) (.fork (leaf 0x1822844e891) (leaf 0x125643274))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xbcd722e2)) (leaf 0x1111c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x14622c41803) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1be36c678cb)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x130830))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023c4748d1)) (.fork (leaf 0x16e2bc53827) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x10416f) (leaf 0xcbd9031e)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(prev h 7 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1cc31853) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722d454839) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x13623445883) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1822c4568a9) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ce38c63867)) (.fork (leaf 0x17e27c4b81f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xb1d5c2b6)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e635c69853)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3945a875)) (.fork (leaf 0x17e2c45782f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1a22c448889) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x14620c11803)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xc2d7e23c)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d439865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1da2b45288d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639471863)) (.fork (leaf 0x17627c4e89b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe619431843) (leaf 0x2023c440871)) (.fork (leaf 0x1762cc5589b) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f23646b859)) (.fork (leaf 0x19e27c4888f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x5a034)) (.fork (leaf 0x1762dc598a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c22844f891) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0xb9d6c236)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2022043e841) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1d239c718c7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1ea3946a8c5)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2d44a893) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c4778e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xc9d8c240)) (leaf 0x1be344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 7 3 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c64851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1e638c59873)) (.fork (leaf 0x1762bc5588b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x202384688a1)) (.fork (leaf 0x1722644a889) (leaf 0x132834))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xba16c2a853)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2444688b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2023fc70881)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c4e899) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xb5d64234)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021e434859) (leaf 0x12781e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e2bc5388f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422744a88d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1622bc568ab)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1a626c49883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xda1341680d)) (.fork (leaf 0x17e2e45b837) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xc658523e)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e6354698c3)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da39471865)) (.fork (leaf 0x1762744d81b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f63746d8cb)) (.fork (leaf 0x14224447889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d239c64869)) (.fork (leaf 0x1c22844e821) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11d88a)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x18628c41803) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1622bc56891) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c638a7)) (.fork (leaf 0x17e2844f897) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1be36c6b8d3)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16e27c4c897) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722a453889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xcdd94242)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 8 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b221ccca3b147e0aea1cbca2b1706289a1cac9311266082a1c4c2931116297a1c3c8f511fa2b221c2c44f14de2ac21b9c89b06e50e0e17982d907030a6414d820886ff0d4443a8373913e08721b8cab1089a02040d1436d8cee2d6c33840ed81d603b41064363906220d410541ad956206b458081a886c30cb455b435f8622226c44a4351956a21c40ca8874869f0ab41a6c291051a082214ac297052a08221a5c27704fa08321a4cf511ec10a161428dae868f0a146d64343850a36aa19ec2851b510cee1428da6847708ec66143398476330219bc23b197d0cd611d8cbc863b08ec65d4243848632d218dc24319650c661218cb0862f090c6574315848632b2124c249192d0c4e1248c94861b092464942f784923242176c249191d0b460058c86859f09b461842c984da30ba162c26d18590af61368c2a8573037c607425d84ba2ffa15bc25d17f909861308bf084eb09845f7424797c209d41238bd2856b09d45e742b395561442110caa5044101065528040843f087c55b42b1947613dc36c42af9572297c3e5899a855b0bac16c42ab8cee2cf433a42a78a922a143a642a58bd619d2151c67b0bb218f214fc0e115590a166d180011b4909c664c85e1193500be126802f04a9099631e8b370c7509666038c0904af13e45574249991608b46464243995232ac091c5f70bf22ac40918ab8847f326457e8c9a847b331430b8cc6847732dc1188cb8816b14fc05a8ab281a731dc63a8af91895033e62f80cf18c1002e0058c7118be3184074800b049609b463880d3184230c4621800b04da037c63880d318e6315c62c8c4b187e30bc1428c1e81d330d457b8c3681a7318462f8c1715d23062005c29f01a609b4619824b184a099460a825d180a03a411e823f0486092411d800b1ebe3d745ca400b80162e8a11dc23b1761092612b8bba848709245e4423f84862f6211ec23d17d103a612c8bf681a709b412580df04ba09846238c49186a30dc6188c211846305c60c8c1117fe2fc40698247047e2f445e98bcd178203a45df40d397c22f6c5ee80d304e10a7e136824b01be316c62e8c4b0506310c6188c23050b303c6038ae518110a0e6258c3515e230da13ac275177a088c5df4275847e2f02138c585155909b6613822f1851092e06f82651825037e13682710496091c11f8be317ca2f745e88bd3179a2f0406f8bbe84e309845f9426d84ba3002132c26504c209645fa426584ba300a130cbeb00062fb212ecbf904522fea12cc23d04962f9a11ec243047a2f5a121c24904862f1a124c25704922ee212bc25704b23d747ad8b9284b3002c5d0425784762eba125c23d048e2f5211ec243047a2f12121c24904862eda124c24904963d6c7ac8b908497002c5cf424984762eb2123c23d047e2f0a11ec243047a2ed2121c243048e3d647ab8b8e848f002c5ce424384762eaa11fc23d176608fc1218f551ea62e2a121c00b173108fe11d8ba6847b08f411f8f571eaa2e3211fc00b173508f65d4823b95522e92005caa5172d00260048b35001508e60048b33001508de0048b31001508d60048b2f001508ce0048b230015001e0048b13001500160028ad9000d08c60028ad7000d08be0028ad5000d000e0028ad3000d00060008ad1000508b60008acf000508a60008acd0005088e0008acb000508765558aa7158908365548aa51585082e5538aab158108265528aa9157d081e54a800a840b2a3c00542039516002a100ca89001507fe53a800a83cf29cc00541cb93ee002a0e3c9f30015071648f800a8383246c00541bd922a002a0d0c7e3000d067e3f08006833b1f7c00341998fba001a0cac7db000d064e3ec800683031f5c003417f8faa001a0bec7d3000d05e63e8800682eb1e8c00141738f42000a0b8c79d000505be3cd800282db1e6400141698f2e000a0b3c7910015058e306800682c3182c003415f8c0e001a0aec605000d056e300800682b317fc00341478bfa001a09ec5fb000d04e62e48002826b170c00141338a4e001a098c525000d04be2918006825b1484003412b8a3e001a094c51d000d049e28d8006824b145c00341218a2a001a08ec4db000504662698002822f133c0034115899a001a089c4cb000d04462648006821f131c003410d898a001a083c4c3000d04162608006820712fc0034101897a001a07fc497000503a6247800281bf123400140db800e122c00240d5800e122400240c9800e121c0024097800e12140024095800e120c0024093800e12040024091800611fc000408f800611f4000408d800611ec000408b800611e40004089800611dc0004087800611d40004085801211cc005407d88d6002203cc467001101de22e800880e70ffc004406d86360022035c319001101a611e800480cf08ec002406584720012031c20d00010186102800080bf0804004405d83fe002202dc13100090166082800080af0404000405381fe0002026c0910009012e0478004809302240024047810e0012022c06d000100c60318004805f0184002402b80be0012014c05d0009009e02d8004804b00ac000402380520002010c0250001007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x27c63f80d318ea31dc64085a7155a31846328c4f04c230d405a8c36813f162c1628c6118be03a41628c5f0b16027c1308c5118720af42ab8259056e09d42b382b517962b745e640e99896313c0748260813f30d404f8c368bab07c40ec45d19cc6130473245cf95661d0c5b187468b972abc27b8a3b0bc21b3a2e4c0b1015a08222e3c75709ee15d22e2c69706e5170e3e583a28b8333dc3418cf88b5f0cac10445ad801211b2071c0e315590a9633d82a48b570db4282867f043916a61dd8aba8acf159c5ef42c5858a31a221fc43f1e4d163621f8f248b170b14635425984b2302a2abc55718351616708827f1c25160e6a587051a99160673188a11cc901961268065049d15f6002820c8ad736240fa8d868ad335646ad8d4b1a9a34fc5888d368aa71bbc558449b8eaa1d0a1f3c9e507ce2ae2216c25515b60942168c21b05750b261c084288573086c55a428387ca0eca136cab7147628fc55a821b06a9092e44e8899159107e655b821b08660d520fac77f156607d40fc8ab10f0e2ab2124c191031e0822121c5f50cd908fe16388a1156908ee55b832707920d5206fc2230935033e55885ed0dfe1bca066c42d1561002e11f85690476090c12e8ca704920b2415c800b01be092c1368c8718ea322461a8283019a30dc63b8553181103366078c23019e30dc61a8c7718ea305c60c80cd0afa2ab2067cc31183e30bc6228c57019e31b215cc2b9187e0b440698c5285930b4406982c918ae31bc0058c888ad308f4668423f99c633842b4823f19a515a612e8ca306360ce4189c23d199d09761898569058a31bc12e82c918b115a664282c518d2317c6308c8318ee2bec63a42c584ba3154629828304c3091c61d425d848e0ae46204247858a15a42b5825d04c2159c123456b84b230322b4c5571839159e5ed84bb17b915966ca80071b2d158e6e780051ba10c462b18aad1d2e0c4474c45639d2e243c74c4561956e3bdc1e68ef8887f2adc21f455f9e8208e47a142cf9e9200247a542c98572311416785570496308215cc2c90abe096415c455f8aae307a2adcdc10f9a370a2acc1a31561155e60b80831831153663a8c770b7616d410e453f9c16387c7108e111c26381458e8dfc8a5b12842b8452b843a149e117820c8a4b128c31f45238bd619ca28fc0010a3d148640d851a8a3f084c107451d8daa2aba1cfcedd073e3b7a28dc8210439146629684a10935145e09180830dd6068a28ac52b0a5a082a288caaf14761b4208bc6710a0a045c10e450f90de2ad2286c6cd155d141633681470ce113ee1438281041913e65118b7d145513a655d83e30779139e556859509aa13862d0821c89bf02cc18582da80d309540178ab706ba0d54034805b041913763e5889489b72aec1e9813f0769032e076820d006e032a0e7cab3030605540f881ce823f047c0d144d9813a2ab226bc38f07220832052c0a1014a082219fc341067e082226acaad0b2a04942c844d38696093a267c8711569133621983270851132e44a83fb11150f361e68aba89930ed455d436186c20ed2263cab10836104c0d141bb9a9606ec6a643eb90a60faa212cab9156210942fa8a61072a266a262c9bb136a2b2225fcab30eb612fa21fcf211e4610fc51e8ab4898719d459c8672898322c4455821c897f2acc309852f0ef6108a25ec9b313722b2225ac4151445119e4828466895733f468944a79676166a24fca5f10961f2424cc895168e223a072c0e51559125e55986130e95125643c8ab48927279c2454491912a2d24449448f8f8a05bc449442595621e0c28286b7084907460e88ab2891b0e9456344678f12119a245cabb07662c9c1db445b95760f8c22d448987662aea11acf0b046a3c32243ca811531121658681d081cf2ab40f880e687f7049c1fd44839dba3b7c4df89c10439113e3e58a5f089d12060738aac88ff23fc1d540e1955a2b9c070447d944e2db4516447b85b62c7c16b40838106143455644799c6a392a119cea304663a92239cf2d08e511de55681f701c111d6559853d150a1d1a11bc2371e6d11ce11b8f34857f0afc55a44718c2211be2f883ce88d70c14563446794fe2a62231ca5b14a62b22230c9a11571117e2cb8b390b31117653085ed1335116e18f83b288b32a0452d87811531115e55c899d1712268221aca5f086910962128ab088ab14ac271444f882a222a224c7bf11250b061938ab6857f0afc58c82c0888f19f433a44438cfa1a0456444419dba0e4c76f443f9e4210f47914437902e2cf440a44358f96222a11bcf31046e3cca218c5f5133510b63c184248843108455644278d761ae4105442594c217d43774415909a1052211c74516da1d2a210c5911696164a20fc5370ae1107647d889288332acc0c383f0882b212c1054411825e057410e440f8cda2d7c33744098ae22d2c2b7440782620872202ca5514ba2b22200c7c510190ffe1ac8b1906b50ff64498b8111190fee0d0821c87f3352c0d98d4c83a7074c559437f86fe2ad21f9cab9072a0aba1f8c1cf15650fbe42986b70a6e138a1f5c8510415020e041850f15610f7e19682ae87a3222c0bf8890879f08b435585d30b990f0635583b1947628921d7c5f10cd90eb63e4888a8757224c5ba88908747297c419888a8743002453f89df14b62a621ceca3314a60e5a1cdc7610ece)) (q (ReplayFast.packedGroup 6 0x29c104470b87ce0eda28dc51b0e1e1c4c38e451b8e161c4c38a870f0a362b2238ec82504391c6e1e9803b04991c662f6860e8e2f1d54386c6130e991c2619686208e0f187c30e820a8c4318841da46f9827e082237bc9dd0d0219c230dc80d102205f408b43258c3618641054323864a0c8c10446f5849e2c5c12946f389e6167c2ba46f1956a13d430681330bc51bbe0a687550c2e0c32376c3c90db91bae21e843314511b4605486d08dbf0c7c55b46dd876a2c1c2cd45af865216ba108c7710ea2108a0c6c2110bc9062e0c6818b04111b5e01a86d4842b08542f246d584360f6412646d3886610a2168cab5087a2adc55a834d05d60b42368c1ef03be04dc0ec443d887a2ada366c3610d830f2455b46bb806605442ed46b98a82138a35bc69f155d1ad647582ff15691ac655986130eaa1662320c3c915760c7c274463587920ee2319ce3f1cb118c671f8e528c5b385c716462b9bda38022b2cded1c0d158e2b285628c5335446b3456b9aa235b22b3cd251a7515866928d40850f0a1c689415382a633ba2afccd719dd156e0a98ce88677335c6744317856e18d470c42b7856e15ac70142b78ab60adc18b833b1b71156e2ad8dee856f14ac15b86331afd14ae24d86311ad1126e18e862d1aa50c7618a862b1a790c5618a86291a4d0c5614385671a290a1e11e831d19fd08f60a9831519d5054e176823d19b102860a68ab302a6126a016c22300a200b2037c229014201d40c2806e85030a1c40f8829050214aa22ac84d09d608a4356850708a9119654389d6887f2a1c41643f788ca0fda145c4650515091e123864084eb091c63282750ac231f2176c24705da157c6334235846a10fa2abc557087d18ee11a863a8d5f155c31d46979db23baa34acedb1dd11a4676c8ee88d1f3ae4765468d9d723b22341ce87067919ae72f8e768cd3398473a46639cbe39d2330ce351c99197671b8e4a8cb7383471146599c1e388a32ace0f1c49194e19b8df8850b35cc14246519aea0a12327cd491ab9192e6a48d5e8c93346c69846479a3a34ca005c00b1a1519160058d088c83319417642478c82091c61e464198723142167cf3b059d0ce679c82ce86373cec79f43139e723cfa04fc09f19e50ad604f8cf08017027c0058cf484bb0ad466d409f8c820c4c19c831b013e09746524641856a337a31ec2b519b90b3e79e82ce846f3cbc11b443f9e3e10fa31dcf1d087d163678d858c8c6f3c642c642359dea08d22abcef304690d1e778855686873bbc1a3433d9d2a0d0a188ce93067908ce748823306223a72119c2331d5118d66ff856b8ab637aa19bcdbf066d0cd66de8334863336ec18c45639b6e0c5a2adc33b0ad6158c6da855b1b89158e2b18dd28ad737746ef42859b0a0a1217bcd8305ed0af66c082bc8acb35f415b433b8c660cec2b28d7b0ad6362a2b2c5651b3118ce6b286319a9e18b669c862b9a4618a6688856799f60c766738315847a3352176cc7b04e908f62b0823d063a0c5464e8c7905d908f611e8cc88ac3318c2afcc39189909665e6825886932f2c12c42cf86920b3c2af8f46859f0b3c7a74349869215842af8f448ac30b3c7a64235846a3c242b08efe846b08d478945578aae3c1c2b08efc8aaf08d47884347868e3c142b08efa868f08d4787434386860c44750434384663ab219ec33d06223a7a19ec2331d550cde19b833d0ab6373219ec5631bb50cde6ee8de6866b0cd419b855b1b950cde2b18dd8866b37746f2431986320cd42ad8dc8866b158c6eb43199bba378a18bc3170632156c6e343198ac6375218bcddd1bc10a1614283170ad6364a18bc5651b410bde1a382f70ad6364217bc5651b3d0af61a182bd0ad6363a15ec5651b390ade19e82b70ad6363215bc5651b350ad615a8337013e328418c42b5847a333213ac275066a0c5c17b8c9e84eb08f46654259857a155c12c82b704ea0ad42b3432d865a2ada313cf0107ce3c0a312ce8d05ea3a2a291c0010fce1f1c3d3435d8cf6148a15ccab7147e28ec15c835c8a4b19fc29245198166060c0f8815503b1121e1118518841f00041098323041d0b7e47d890b1212136416f40098012121a233c00908cd0f7e18f83de87df08a41f74459801211620d1cab106ee0df40d143b387662aea311c573168215e2294caaf0dae2d0c36a40e589ea08bc38888b70a51038607080e487ff0ffc55b4471926611c2211c4231565183e37b8ab08c1b1b4c557460b8da22aba304c6f11561001e003879485770aec55a460780021e9a302c99d1571180e4d28ab88c03267c55c4005800a1f922ffc99b157111a64d18ab8847308e423445fd8e862aca2fdc22f0a5117e643b8ab48bef21cc55a43a192020e82159c08305651796000820e8bc721d455a44d1800613421aac355156d0b0e1618ab48bbf08c430745dd845201ba2edc2230059175e1ae8ab686a70d4c55b435986b22ada1abc357156d0d6e1ad8ab687770eec55d43b5876a2aea1dcc3b915750ede1db8aba8b9b08b42e641a7834e2ac20d4c1a9156106960d28ab0835706ac558459b877a2aea2ccc7491565165e3678aae81bb037455641d583aa2aca0ebc1d7156516562cb8aac89c708a427145938b362ab22c8c5911559162e2cc8aac88db164c556430d8e962aca162c595155909863a08ab281d30024236409f861a) (q (ReplayFast.packedGroup 6 0x384a492cab30c261ddc2cc478d91f61e32491caad12061642490c8e911c1247e5598261169a166221ec43d155d241629b84eb0d3a241248ecb650a19246e71482931c4d2466033820c922f34fc6aa4915868e1e1e18787868fef28ec3fb491383760fe4563466f8bd6278c3378b630ce5243e33d85e90ce9243655786ff048d241e421884704152416423850909c524060ab800d006623ca47ec033049915a66ad85691a6a34fa47cc1d715da0fc222fc45f155923d605785da91e7082405285da91db12dc475c6150942037a243c615090d123676e8edf073e1232472cd4b0e1e353246cc251162a093a269c3c909a522a61c983a7157208344df88a885f30be456348d7861e3b1246ac4f30439234e1f686348aa315442a7820a91a3200421b48cb8106222a043cab30aa2021a463c8fb11150c965318a2e810f022c04383251565230e55c860316b6180245ec75709ee15c2192c755064a17f245bc6a7147628ba45ac03709a522ce10f823a8217042c55787550d4e22be51d85969153000c10e48a7956e086c03448a18f92181a0d3cab103562b9c0d3488985fa21da1dcc6170771221e55986a70eaa173a442c9e3055d21f643e8ab2910707d4307487d8eee1ac243cc55107d51d066fe8e1d1bd218aa350c2ef05260b622a1c5430e810626350818915611f7655980a90fb913862cf84e087330e6410d8ab690ef086c1e4824c81e312e416240ef81de03c4563487587922ada439c77b0e2d21c61a6878890df08c410e486d816602d41864781956a28ec3fc4683956a1fd42fb463d956614f454285ce8c4b14bc186434986921e022abc3490aad158e312868286870d241a142338c4a08ca138c2710c79126e3cc856286331e6418c425984e2096424d8d6c866b1e6419a46538f32194a15ac27105690976138825c82a709641388152813f09c404f42b784e21e6412c82b6863b09c412c831c862f09641388799062e38b22adc25904e2156a295c27104b214aa357c25904e2126c6b3428784e20964143423d84e2096411e42ed84e2096417640d384e20964069431584e2096418a8d408c93002c32446478016191a347c3490d5d08d61a482348c770d2431d434786920d1a313c6270d1d1a36313868c86231894188433d8c4a3a2419e44518c4e3ad2187c6271d6d07f629a8539041503a622883e1061e07f407441d195662aec1e481d1076a02dc05c85ae90d70c7c55c485b82aa055c10448598ad2347c6944713955a025c25684e68e1f1c4c387821c90af20fc420820a850338441408e128fef23a43fb48558972278c40648518a06223a15fcab505de0afa2d3cc770b4e31d241ccc350a6630da418cab3029a07bc0eb482d956607c404d81d4904b0964138823d0b8212aa410c3d3028618261da8b2b076d154e3048b650aa51a863508aae8c8b242c47d847a801709c4322882519ca05ec410800a904b0ad4005417b82f6334a313cabb1d5e0cb4758427184e22aba1a4c6271575096612c84a50691208612e809e8f4b2acc04d81f70f49205650e8a0d0bfd151e2a384b301bd06060c084689023150c2a3820a901706540bc8894900306740be88948fff165408185908ffb2cfc2b947fb8b46169456447f9956a087c3fbc4f7099d1fd65a084948fe7095c27b82be8fe306740c985f68fdf2ab410e84af09cd1fb61f283be8fd71f2c4d347e5879a2ada0aec59702ba18323afcaaf0eca1d7a17fc2ff11e62ad23f1c115022215ba3f0caad0a1610820c0c1810bfd1f7e21584288fbb2acc0ef814303a51f6e1e583b48fb319ec2f482aa8faf142c37d47d5889a10a2037c08100dd1e5655981ef0f291f4e33d821c824f222c3c88895024e08723e8ca630a16222a305ced31dc109d61eb843b0471091e557860b16a61832069c24701a609d23e7c1cb15911eee6f88e048d2733dc3498cf88f7317643b282b082f733dc0bd8cf88f6b0dcc24c83ab0f861ed23dbc37309311ed6280821c8f67141c10547b1913e140444847af9d823b4a3d6c313067104ce6908d28825704cc09585e28f57060c0c282088f4f20445b888128f4b2acc0ef813703a5115e0ac816308ad079655786ff03c91a2671d8e42871b33dc3448cf887170e341c547a3912a049c445470383c6077456346fd8dfa1c0a3d0c4b915591c6655886ff0e31079655781e50bb214720afc15f0a391e7e55681f701b91c0e3818ac88f3b396c738407180e217723cdc30b15591e666d8821f1b651e5e55981f70f2b05341f8479387c6166a3c8c7bf112a067440b478b8f160dcc448478f83e210623c6c7bf102d1e2e5a485030ea51e2617782d88f0f3b1476a8ee4847f08fc10647818d5e0d1c11b8637062611cc19c438b87162b1a3bfc70104391dd60f88aac8edb184430a820a8ed734a469f46dd8dba2aea3b3c4ef09c51cce55d83e50e651d86556850b11220f4420385948ebf17642cb4751955a24243a8475386e608743df88948ea32ab428584b90b211d3e27584e28e972acc1f88b0303a91d262c98b4705891d1e55d81430e8b2aec1e584c88e872ab42cf85010b291d0628384e28e7713dc3b285708e672aec0a684888e5f2acc0ee81e903a91c9e3ad870c887b294421e8ab48e4b045408885728e47165c095851c8e43209c4118ac88e3f167c27885748e3b1d5424b47158146) (ReplayFast.packedGroup 6 0x1d2a1c3c53b15762ae45598a07012e036c4ff87c3155a230c44784cb03e226e44df89b30106242c4648387156e1d8c33e8329065624dc47580dc8cfb2aec55b83c9132626541ff85e1094219f2475c4bb11d519f633e863e94632ae44228a070a8a28b455d87c3118626fc55b83270792143c0158a1f8866175a01fc03f0ae1287610d825491db14ec3f488ec943716bc42d83b482fb05f40cf88c28a1f2ad427b850e942b086c1a94a119a9606dc6a64a0d956607c4059874a940f05fc0d088c2940306245b6883093ff2ae43e188c3034212624fdc30b013a0b6a4fccabb064e1bb2483c20b120e181a41cc29d05ad08f605a8aad18be169c11e42ed85da02d661a8c37107202d455649c79a5634fc4e3454582f206644614189831215145594349857a259c1a449f78972242440c49f592ce382248ac94d122927ce6b187371ac127c635186a50415143e55a850f16f617da176c2ed01a6169c63049ef95722ac42fa89e3030127b655d83270e8d27ae55d83c9064e166a4f4c14313cf0f4c1db446988c22dd423442e9860a0ba416d4031828a04fc1c0402b843e086c3fb4029805600c412840278052009c12842f185ce0bc22e7cab30eae173a4f2cab30d4e173a4f0ce1109f6384a4eec2bd1aaa35aa4edce1110de384a4ecc2331d8127464e88a2293a7099c1284269897609a440647f78fee2ad2084c10906a9012e15d804b0585189e55a84f713a50af631382bc8937189c24d42f78c4e0bda328c6270ca10a163138284856f189c15b43178c4e0c5a4ebcab708660c842eb49d3956a28ec26749d196d228b2191cab70646135c1ff49cf87922aea05dc8df01760b624bccaaf09ee25e23c3cab303de0fc22edc0b1009e176a32eca3b1066289a29fc3ed09150d266f88e0b0a7e1954719865d1c8e198c72d85631ce21a444a6878706910ec641d83b091072a144228a22826735642b485830265074e0e9848511050cb61968aba928712c44a1470f8e1e2aba4e6cabb07a6050c1da4831956620c4576879493971efc44d84908a0b12e43bd8504939338444148e12938f355c68f85668ea31d443c18aac938b1fa425b880c8e3b1a64559877710fa2d4438e49c3896220a440749b19d9a0dac76749af802e00441c049ad913e048444849ab8f0617d437d48a99dba3b7c4e088a893530d542f0c5e1155d26961b481a693472abc27786ad0b2d26863d88752933f17c41f9499d8106131a46ac4b10cfe19c2340c8d5156919f633e8681070d266e54286a710e50eae1b9896f0a060eaa4cccab704760f2402dc05b0bad265630b84c88b23141c2c848d591aa0dfa4c9cabb07a6050c264404d955a2ac403f81f101ce01340d4492f80fe24ba4c7c6ab0d5a082a4c5c5d90dfe19ec2ef42f986060be22f9c5f30b991f864278a228de71f8459b86f28b6316c42db848293132ab418580510bb6030414f46279af21da46bb409f8c4e027c4c08cec813f027c682498199ee33e45858ce491533b744548ede8bcb1ddc3c189811565089e11385e48f270f24109824c84571f34115880c8d530ccc3c945458d522aba2a0c5410a8a082a446c88b16f222324c3c8db05b12616485890905ae26060598aac92ff05340ec497d955e28ec34f824692f70bac10d802e92f32abc51d87650d5625524bbc5c11a0125d60fa81f10f4219c2242cab3090a074a4b9c2f50bc51e3e3c78ab28c1f2ac4530869f0e321dfc307497190960eb24b7c373043a1f0c44a496d826215ba178c2f1158d20b617582e08fc313cc2cf85768f332ab448487e08c9f12842bc464b8c9e192c6a58d4d1a8634dc5888d34825315cc09485708d1b061c416433d955a317c41c80d2861f0cf41874319867a1a3215ec2bd06310ad615a8d048c4f027c683430f861e189a19bc30f1d8d0cd619a8799066e37ea4b4c3351bed259e19a8df486233a141884947816e251a299c0b50a662ab2229ca6f08a62ac23b4c769155d152e05a854b15591bc63788aae85a328ec1684543905e13bc2a148d391a62aea312cab30ef61892389c0950e2521ae55d89eb13c621ac2cd482190422aea3b8c52f0ee2168c162496587922aea47cc71d15651ae635284ef0d7108461088ab28c6b18d455d46ed8dda2aea1dec3e70779121e259848690df207c27d882910dd22a61d488a88feb23e455942fb83262ad40ce87f50fe109d617d82748c83190455d47318312185c39883f08443087c110455f84e2157a1f7c4ed0a120fba071caad00fe038a4b1c22d041125064a08ab08aa7154c558496183e22ac24afca5f1459257651d8a2892b71a9c5124959815617724abc33f0bc925562e9859692a714f43bb86b30e4d254655d894f87920ed24a6ce830621252e25c866c8c371ddc30d49499066298c4484947817208224a2c4a50499250e33f8672928307c40d646778226040c33b493f83ea1d2a198c1870fa90c9634f8324865f0cbc1988208923b2abc48e8596927b0c2c171493b816e177249ccaad03e202cc18580e2926f02ac05782088ac7158c34649359bd237c2165c2cb0b022ad2497caad01c62b8424044519cda08ce2288e7f046511de556805508ed24b62ba8b370aed1f4e33f87d28b8b33dc67c86930b890b2e73182cb1cc903de63b8c7501ee169c556492b8ef22ab2494c44109062ae2493ce11163a)))) (q (q (ReplayFast.packedGroup 6 0x1c7455947718ee22ab201ac1410069126e565849a91fb396c47e435386a62ada3dbc98d0f6d03ce07980e0936f26dc76f4ad3810203723b3c5090ecd1abe357849a95a30bcc4fd4a9995323b72024c559009206aa01fc03f04a1271e6aa856a81c7038c55647a58f4a271a013c027005203822c9ce4f1cad025e55680970b250af614782ac84b3096415e4acf85de0d3416c4acd8a0217ea2b0c89f0bf112ae25585609597347c357466d851e20b22d1c4b30cd913164c7865c88d3168c27085a50bd6131423447ad868e0d0c3d64553956229ac28587830bea154a525ce1d14952b160fa85988f4b149c6aa433d98c2034a0ecc33d05da1e9462540f998ee03e463a4035815e00d207ec1f703b103ee63a80fb01f9149e2c18d3686b30d6424d43a99dba3b7c24183a9074e149a28dcd4b0a363532528cd4b1a9a06de0db8a508373352c6a688e5037206dc2be4ac39a9635340dc81b70695208e19b8ed48c5338444118e1286b31634314435386b22ca41a9432f865e147a560ce111c26272440e49278f8e21523fdc9b50ff5043608685708e83292c4938740957f08c41064abd9ade0bda555cd01148d2aa670d8a4a95332a6476f4aa7895634aa552c77b12951636255856688e716342394aa39c36292c7214aa19cae114254fcd6b05792a762558d2b1a7d2a6e4c783b081fb03f4563425384aa2b7c129452b8a56126a54cc3a7075208323c6c7770fb11aee40f878c809f013c04c86ba952f1764294402d806600b254ac20b0d73141c35c462d8c5618b2095caaf09ea04ac123469b8d361a741054a9385e609324adca3b12b52a4616d847b12e51c166a587051a992a3e5ac867092c32acc0c4869f12c20fc2089c1130add1bc655787650ebe1bc410e45898b0e16241d14a8d83e202cc1f8418183021f4a390ce110e42384a545c4a31513168431145cd8bde1732543c90b0f152a0e48489a094fb0a9410e84ad0b5503d62eb8359087a03d253bc90b14a51f063e0881f101d29d63e1849894e72acc4f885ce94e319ec2ec863e90a3227c4284a6f85e20b6a534cab90bd627042344a6781661e3a4dfc67f094618e2002c9bf0009293e6728a4e821b04342ba4a6585fe23a416c4a5991d215c2527c55b149d28fe297853d147d295e25b80de94a70bfc47482da94a31c1410647ad846a16343d64a4f8b8212aa389caad0ef61c6a2c9c4e10e2612b45a38592949b13842ba4a1f8206044c33849b3943e15d23efc35102560872222c9b305c1075e0eb8ab283b711143ef41d783b607a40eb49bd820615ba4dbc9b7137a2b224c2c8fb130926564df821c903b207c10e47cf85e22b1c12a806d05c507160e287ce8dfb1c0437f86fd103a08723d6c23708e61eb231bc63708e5245648a82f104a9245603982f1158e01b41704837885610bc5634825887a0d5205ac915016a2092316c8370c59096605a891504b1198641b866088f320dc23c4153816a054a18ec0b5122a0c722adc0b50ab514ae05a89150a551abe05a89150d5d0a1e05a8915050d034e05a80d2895724542554315922a02d418a4649922a1922005c9150016346c6994237932a08da239c99508e5292e41b8e309493245468c4a47922a345a518c8371c6500fe01f82548b2b1d5c2e38a310c45129e556877909c2129c2ca4a458fc6203a521c1630c09064e3f18373043a064c2fc4a418f96180a51fcaad06160b5a51ec15d06fd25de1a8897694730b6457a82e0807f0bfc01f441186a2104251bc30b01660b5a51acab90bd6058c23441a5836606923bfc6ff0efd00d601a802c9463129450fc2ff049927be01a80b1005926a63068529087a26a207ac5e10b2d038e0f680f501c51fbe2e482d68e372ab429789090e861fba18bc2f30e350ade48a8837016a0adc31689b9062d15ae2b582bc93b320ec4ae49b9924e37f24cac99515723ca45368f2a932b3ca42298f2a906f389c4ca8e27106e38a24cacab5052638a22b4cd450ad11e6e2a5852f0f3611ea0afc16302bd1c1638281b91561104636385c70ae2043420849778b2e1044306491b956a20bc47485e2922b34340c48d0e90b32aec1e986dc8dcf2ac469b8d4310b1193619689948c8f02a417982d886930d2455a88330a8a281c1a48682870f3b4c73689d886932aec1c3864d15721f0c06a80971c9e281c73289ef1e56120c7668915121622541fe883314421b9c71d8f151a6e0d243538aae86932acc6b180b515ea0cf4138809f0312343468c86470152312c62f8aad0b4e054c4bb8d171a5e192c1428d4310b235bc17b833501722adc05b85af1d7a246c73c89cd069124561c3864d122a0bac17049b384be09521a4c0b50b4e334c41289c71ad63bb46f48348922b213c14789ff145a2ab45b680b3156519361c38ab90f86281c326884f112a242c23d464d870e0ab2321c03904fa23620c0c6430c9a060247ece71122923ae46b8ed491931f9c3f4820a9177129412647bd85fa23f21c3c387155d1d8e55b821b04751be60a286f88e9718a424d44d3841a00dc2694387908a281c2a28ab9012e036c1c3898f0f7a181c4618abb137e2adc1e4874b15720e1c4c787bd108a151404b88c30c0e036c46484ca8e9728b4193850f092a22ec265450f956e086c50f4387946229e43538845140e27bc2a283870a1d19f655981f1126e) (q (ReplayFast.packedGroup 6 0x12d20b5c12302d619ca272c8530e9d09f621e8a3b04da2ad45928a14807300e413e44e389ca138a59ac10d12ed00be1e4802e96670f242cd4b3195760ca43764311862239b473785811c7618c2597cabb0792286a33bc6770439202e405821c8bfb17f4559427d84fa1bd2596c2310ba12cae52f889496530ca44a849cf939e1b72591c7690eb6075226cc0d50b150b76485890909b20b7211fce65059608fa590c7bf101e207c12a458b955a138410e85010b152c7e0fe8422963b135c07a42bb956a0bbc03a82ba963707c43d583f091b30f4c46c4b1995760f2419386dc92af255c1044a1d91f6297c3e588450f45275e53089d6833b0f2450e417f82fe06744074b1595760f541da4b138c2e0ed2077c3db07c203ba588c76514e12c3e1f389ea960f11c41054ac58312061c1cb49f793c627da53ac69f14c20e5a516c8fb092128065578755110526de55b82130475266647d8434915f232c240440191f61002448cab704362662441c8af155d101e0868406807f10b401f4523872a082c1f585228fef2ad441d87f690372adc1e5810982122ada034c04b00d1092e3b7877d049504ce69486e71a8a04ca3d2c1230bea15623cfc4f711d215d218ac2ed04e233b45558d2b062a1e945574787950a20ec512476185de2bba1e2c3c5076d149e18e85268d5f34dc3574743936e3b7235bc9090a02225a31ac32d064e289a2d6cabb063e0f941dd44e389fa138a294c8ff112113fe041858f01b911de17588768773297c441438583121e1c35b8ab08293298427f86fa8143206c55d4055955a0e142268ab10a161d82023c90b06161d0a014c5290f3e2abc014832d1066256a014c79f155e14a4014883303f500a655786a7156e14a41f68029014218d2014cab9155e1a9c3aa8ab70a5205241f6854b0a5e13dc556805506160f241dc84770b5a00a402384d701e925c63bd872692ab088c1ca48d385fe28e23cfc9f9156d016e02d83548be70e542f945ad8f3e2c3a23bcaad00aa11dc562829e88970c2422585ac91430f443bf486787021fba42ec4790cc513b6276892c84f70f0c13d842c8fff0bcc1c08aee8ec31ffc3b048518e2a0b62403c613137d19e63e986788a53214419688070a522db452f865d155d21463768ab6900f2ae43208ab68aff29ac42845298a520c9c55b45298dda2ada27cc37314ea0872213c5d90a510ec63538a85076107ee3538a3b16050526309895510662c445898ab702920cb418f8ab914be13e40fd8955162620cc0a4832d14022adc18f8ab914be28b458b83ed0afe05341db41fb955a07ec02a831f1572297c195832d0426087c18585c901ba020c04085af0446109c450880712e115fe2978a5f0eb620cc2bf8b0682932adc588814907da2adc58b83bf097d052655681fb00aa084c185814911a515fe48487cb0b8612642bf885d10ce15d21dfc14d077d2c4e4aa8b6d156e1bb4320832d1572297c32e8aae94032c444aa88331626297c500895d155d280652f8a01156e1bb4196865d155d2c4e55c8b13063e2ada589c6ed156d2576353895c962325545588a630d662abc32e832d0dda2ada587cac501b92c1e3ad852f0845182e55c8ecf0882182a4aac9f9156d1a8e3518954952b0d8c54a415182a22c1a4f8ceed068d279e18482da827704ec4f345fd8eaa27c42fe4917922e2a7a586c55f0b822aaa585c395114124be55680eb125d2b4e30b848882932ab40a881490412172456947ef86161fba583c14904112c16193859a960728a45c48a248b3317f45a785989603355417b44618c062d742304afb85da2bea4d4c9a9155d276654289d887cf0f9c55d4aff9c3e198257ec74b0b062aba57dc55f1555206e19389508dfb206c37e4af985e628e2448c50b11212b2e1a68aca8d170dcc345824a93af1acc51349238726275a3d0c69f0cb91d663d08922859f29ec3ac8598846f08dc16746bb8d76087257bc89116e2223a574cae9155d26a627b875713512bd625b839481f703ec63b456b8f96242442a45278ad6149c12c45918ef6187438385410b212bce37c83b4812f025404b4af19cda0c4207ec09b01f92bbe04e893c8b471dec2d14aed92d23822575ce6f06212ba627b875702b91586279856090f713cc44f887a8a531a643bf852884871c1c121820a95cf12c441487a6848712dc3bb8242948302dc05c833f13990ce655c8a5f14810c4e18983388c7b2acc35387570c792b964e1821c95c717ac3024ae195661a643bb830c95bf242c16b4687943e0872342c6850d0e2b2256ecb7110a117ee27a85030bf52b6e3ab862481fb077c09b80fc95b3034c19d4ad79c3e291a56ac28f15970bac51c4a31822e203a4e4caa91496272431588e50e951e6655684b90f061e624c4ce5d1ce124061b380f49127227c44946c38192024c3404387870e3b82208cab50d861042053c0a713111946008800f12010cd63288334850b0a1419a46538ca2194a18dc2850ca508de11b831a862708dc189466194621982524ca311c91291e5188e46856b0ad4524409f813e292217bcd7105ed28fe6818a468de30d44378419383262ad250dca1b157527a62a58a3e825704ac55a49618d4e25823cdc53d0f35266e4f48aba8d531aa455d49758a92266a346c68d156507be0f7897481330c7c09d83cb0fd900b604c802c8e3b) (ReplayFast.packedGroup 6 0x297c3e5888b1656047429c8b4d0f360e54093847d087a21a452f82eb156e042410d83c9128a175c1aa89c10bc20ce43f5836b028e2b4c31f457d964e15f42d745e78a96179c42782ac8bcf2cb4116854b15761e6c1a78645156e1f2c52f832d063e2c9c23b88850042179c3858126965b297c29c8535065a152c10580010f8e212c55b8abb055a0c7c593832b08ee0a44322820900422214385833902b61e6c093496587a62cb245bc8b7156e0c9c55d48b7916e2adc4b286209717278c4a148b7956e22dc5574b878f4a068c44248b78a6a14e41ca8b87156a20cc29e8b0507ce27e43e58a5f0a9622dc51d84f70e522354152837315222e264858b2a970f14f42a5828f05592e160ad8338940717c444249bd8f961e8c55a896f0326203c1a5c101137909161a5824500b522ce2e588b2923f280c4fe891e9707014c1aa4b819216233c5bfc2f305b52df62f58127820e049a4efc9e311aa0a9410e4121906608741b989990242223a004c9df00112bf655b8ab504360a3c03448af853e242c45746af95fa1aba2bec21b0f7903de07b80f90afa15321ddcab70776269c2ff8b7b8726175a121c9e304850b0621e82c108512de61e48ab696eb2aec19389cc8a87263c2a1492f955a026c0f8892e8e0f2acc383883496e720cc531847c942b024420a8a1496e307342a584228e932ab4259877b0e91041e083880c8e831d0455445a987ca16a25b7c013001a0d3415645cd8416174c2e64a4b866610a2315caa9149626e43154aef85e62bba465c1870c7a2aba2eecab510661e02056c0ad119617725b5c43d086611f2481c90b12060b823a2c5af0e8922f629e88bc8ffb0ec45c489d88aef1ff42bb4b69831220d45574b5991aa2d644a1474f8ed21d540ea45b598ee31d407b85b513b50f3e2f783ce8e1f036c3874109956e0f6455a821b02120bac3a7834d00d12d9e419895c878b0f741e2411f9562113408f459d897216725b2c2f313f52d8e01d83d305e601925b0c14309092cb637c83b6949f33942e08344938b04cc55e416182c2056c33946b7913e1ada4cfcab9133e148a20ec0830839241e1ed83e1158d231e52785668cb31f24483423f965a08fa32ac7cb13c627120cdc7cb118d065e32a865913723822078c0f1155903760cb819b01b927de3e589f6957f240c3e388c910190cee176833a904b20942fc459d92121672412c21f10492486417892089db03dc07c8abf0a990d166768aaa840b3b741a28ab683cf23a429b84ec837b08140de81e7159128de51b829910cd1c363bb870c96bf0874414819c96bb050c0598961155d252e1f3894a96b72acc3bd849694cf299c5594b3f91f61f144454acd8cfe13424c5cd431ab11d662f4898a8cf3184c33c459193b62aa22bdc8e909ee15ea1b7c32d07ce0dbc3014507955a23fc3bd856b0eb212e43f487e70a0e16441d7820a820f041c40b43d18a1623fc1e847d78bd6168a344c5810d111de63bc87d684cb0f5413244f389e62b321dcc32d07722cfa04bc77b012d2d5e0e68ab68e931d2455641cd816e073405c85af15752d565578ab5107628ec2e34b5395722b8c2eb43bb87ce0eea429c43d0866214a36ac2fd00761b525a8c25505fe2d424d9ca2513652d4612884a5085a15ca5a5c39513912b362cf889f1599096668f85c104b11a8e3518aae839b073455d83c90769253e4a78aba8d0f14143434b49955a1dec2a4875882b3232447d880c827b04f40ac4b478c2e1222321c3d30c8505660ac851c858b13541628115043917363b685cc968723943a54b4187722ae259fc6df15712cf6702881f9552207c70948e58e0a23922d4c31f0b512cee3f38400966f08743e981070ce52cd614786d2964b16bc3764b0595760f2458248e58b062394558800314220832415c34d05d620aa58dc67f095219ca225c4ad0cfe0db20f9c1f307d2112a350c8330d422ad2571c9c115c517ee3bf83730bf60872585c3c9157511b655684b912121e0c285846c849309242144b09908a2722230c461157108e60f1823895bb082c3e289068e6b2abc51d84f70c1901de02e807700f22b1a1b0c395077102660a1809915722adc1e585ac81332adc1b08098896b0e044c24361864e0f2c0a183b48133050c55b83cb06c22adc0a1809907961cd439f8a5f096a1f2c38585ff0be207f206fc4b70fd214ec30a84a101bd20ae059893c887f10fc41549c994be257c5b48a22903f2aa44e4881f1c212b6e1398ada873301d402282fd07312b6e13780dc94db0cb43a38ab69293140c44f8a6310662b744a44a2b8b621d0a488c777092d00a60148aba8b8f2ad429e88e90eae13dc59a85c6875f12e44f183ae88b3277c4888458944b12942bc438b87c20e2a229c45314da2ae24eac973043e09324cccab5012603241b988330bed1dd625d84b90eea0372364c08313310ad615a8cf7013e09746698b0919f10f3655b83cd13a90106252804088231b2420845278a4e2aba12cc28704b10c5658d8ab2850f0a1c18a45f3811217ca50ac08f161516462c88aac85bb23ec16e445d88ba2ae24b8c52f12e120d656d8ab2827704ec55d4767906a1d9a2b0c56115690b3e1678ab28d87035436143f587ce0fd2429ca2b1702289227fc1f509fd16662cc8ab28d7320d435c423f847e398a3a7c2eb0dad12d6045809114be))) (q (ReplayFast.packedGroup 6 0x290408b8931030617ac4f183391096109455988b70002023c0488aaf0d4e1d5c2e789fd14f6118c55988b7155e1a9c2e78a7b15021d5c498818313c60ce4212821f02da2b545bc8613156a26a42ca830d03fe059c32f81c50f4d118e0a5824508622ad4341829b0c260dcc1ad830d137e071c1254431811e02440b6824514720bfc31344258f8e24c4045809107d61f9c4f18a5f030623ec5be42c594c210c208bc19f022e242c47d8261813a2dfa08bcab3116e278c3e3811709620984498865f030509861628a171442205432b8260858b24c43e38210822f067c4f189310f8e023c048880d101e23240b9824515f2184c55a8b2b086a060c44f817f0106048c2fa811703ea131a108c9e3165610d40c183390bd60fea0cfcaad12122adc04789e3155a12e42ed808b0f8e109452089310002249c4078173129e185c0cf89e30f8e0004147829b093e2ad442d8a5f0d6e226c4b48ab2833f067c55684b913c6191c55988b70ef6108c37b82110eba141455684b909aa0b14290846302f9067e2d4819f10b602dc1ae82ad05b22ad417f849f086a224c0bf8083022e138449d85871389067e55685a90972278c55988b70ef61414273891f033e0bec22984cc94932acc35388f8948f02dc42d4a41864e2ada4d6c093135a0dfa113c209069a089a09bcaad097204dc078468b8d162aca51fcaff13721982511c0a310e1285610d87bc940717042c6473795ae1cdc4dcc9b91c09271612b892c938312944c5481b841216bc40d498b8792262a4d5c975155921a613b8868932b0f9c2cd498b84ee08641284981894610224bfc4f70de11f8e10e87d309461f8c2dd84d092d31dec3098a7c87e307d43bd83f087c70c7c1f18b328ec7178455b84330ec5259e10c82528c0b2ae430281d913290bb61768aab147e260419d49658a1622124a9cd1f155e277435085831a6e16324a5cab908820ad476780d315b204cc6948abd0da227d423c8ad70cd2158c3488e5b1ce2253446b8ed51dca0d1c11a831308e60d0c3058ec1046639b472b8e43155238146f88d3f0d4217042c6460391f6049a229c453089a180a48bc8b713c923d65568c5f0b4e156a05ac58d02f602d2449c501112523ce06984bf18c11a2e3ad84968c3f2274342868a8b47187c2d148978f4625ba296c1fd0eb614b20d8c6870dcd06a60f681b100fe06a22fec2230bf92216484888c91070cec2c646fd8dfa1dfa423c8fb108e225a0cdc8470335069655881ed0349216614c885b14cd0d6e55d83d315e50d5e1ad8b1706ad210e6f48ad70e6e0a0470285c1142237c4553891681a7034c5558a3f13022b623eec98b149d1d9e66985c115f519262e08aa680c7192403140459bd201123a2cb7f15aa242c4468ab48133159c343864b0dce0262090c1211569054e4c581528e6f3884523472b9c422922330ce210cc11c3e70f8a48832f25a40cb470d92d2382a368c967032d1b1e4b38e0a85ef355c17b46a19aae2a7a15ac2b51a591a6e15a8d2e80170ad4005409f813e34b2343c09f1a5d159e04f800a816b02d42b3455f816a34aa176c2ed0abd09c6176827081a7034c2af43d587aa0f9c2cd44118d8e104207ec0fd15750476196811c8c33259455d424591922b52120c2410489173634d85cc8c231d1455d45db81222afa2e3c5c7155d149e4648adc84fb09f455b4287850e149a2eaca8512a516b64998a028013296c00443cf8c220f3a1e2c3c5157516a60c38b688a7f16a455d433d90862cfa168c3e512950a1629f8aba83bf211435041d995c62ae20c1c885157105de5208aba8297022c50a41418d3a1d9a09dc0950e1d04de26a868681fb053436640d999da170455540638c96018a063c1df16c1026655e828480c7271414240598e562352022c099013e09c40698c61097e026404f827101a6317c15a8ce503ee09746698aaf00b201140698c61110501663ee8aba808b04dc0698c5f0076076407e8a85139a04ec323805902ee018c02288f28133002c68f8d2d0c960c6c3298d631ac204cc04c8d611ac6031c557409981b21acc4b886b30eb631840698271161a293c669870d01322aea06ccab1155e1a9c0a08aaf0d4e036455d8aaf02961a9c4b88c6101a62c343688cd3030a27342d78ab68283293c4b8833d04e103664b88aac818f02a417986190306034c6308c5f01b2060c0698c5f10b207c439b80a9150a2aec4bf8647029a013c063884f05a22ada06cca4f04ba334c01d85ad028223d406c45ad949e0974669818301a616b462f40d981b22a1416d45ad83be02a417985ad02862aea2d6c5d50f562a1416c80631399052e019814b0bb50b4655d83c90dda16b41958ab905a2297c31a4859830a2aec0278b25156d060e05482f304e22c343688a4f19a607240c1818500762a1416c88590276018c0bb88f29317034c13845598ab2114c54148838d4e21cc04c8aba8da309c45868a4f0da2334a30ccab11a6a160c4c545f38a1629ac4d5408d8d32023430c85d30be521e654287550d321c342388879150a1acc5308551116e24c45114869843210b230ec7cb16550ebe30e877b075d1abe55784f711050c7618e86ae8bcf37f470287408213042455a88330a6a14e41ca88b714be11f451d8aae828f227c0928af6823b0c7c5c283de82132aec2f388b70a960ab4427864513c6) (q (ReplayFast.packedGroup 6 0x455889f9160a253c011805700b2062420d840d0316232c0128aaf055a1d940668ab51166067a02cc61707b60f841f38ab1089a0f241998001166a2ad44198059156a0004205829b10b62acc3ad823b0bc2017a02cc42903b60b04557842f09ee1d94048885b016e29943e78627010a07a40b480d1155e1d9455a84f70d4e017c4d486f100b21042068c1d500ee06ac0d683690106020407a8aad141e2212048caaf0eca13dc5588ab3097e18f43538aad122a26a407a81b31349017e55786a70d5d015e1798023009a2ae4199894f156211341e48001049a00cc0c5805f0002013455c8ab113f20ccc4a78b0507ce0f841ed802300ae2ab43e2809d089a0bcc1e4824d0066062c59a8ab510660954205842b085e2be416f80ef0f9e1f9c40b826903da06a44378481113e107202fc2c900a608ea02bc44d05e60f24126803303162abc30b805f081610ac217805702aa2acc3bd875512ea2dc416c40578e2a214402b87ce80bf0ccc59a8ab50c2e0b240aa8ab30eaa084202bc9750e5d008e557804d15720ccc4a781ff0062334c12e80010536216c6b089f911e60264559821b156a1604727841b081638e410f8617160a0f9c6728eed1562113469b8dfd0eaa1a9c1088aad18c2015c4fc804d15720ccc4a781ff0062334c000829b10b623cc6728b0507ce185c10d8ab515661d541088c611ac2393c10f8eed0116023c04880231416149c73c8245156a160471c8cd304ba02640d88abd1bd21b4423c86631bfa27d469b85c115b22a9c69f8ab11572110476788431cb639c44a6830f0d2208ca011c04d15720ccc4a78023004a27e458283e70c2e086c55a81ff00020a6c42d803115661d541088c61155a334c12e8d6111e602642c087c51c9e106c4198219043e0f6c1f08ce51dda2ac42268d37027a07d4457824501da046c26381a7010603440da805f067a29ba076cd1f0d4e38e46fe828101da2d5473c8de91d7a252a09ecab30d4e1d5455a8a3b11aa1ac454281210cf604f415540578702014c02b81a7046a28ec2ec813b0a3908d611a82810fee39e46f48ebd1a3e252a11ac39106ad08ce56c8ab908823b3c6fe8d1f12a616346f88e05103e390c72b8e6d04660cdc76a8ee5068e08d418984730686182c7608ebc848b1a9c55a8a3b15d1048655a812106e60d7c24a82ff05b5084655988330ef6141408b88d5150507fe10d821f009a2ae4199894f00022abc3fb821b156a2abc419821f033f2ad451d861709ee189c0a58a6514722ab4523819995661a9c41a4173829a1fb2026c04d13f22ada0b7cab7156a10cc1758afc82cf170424d414b85fe0bac267411f9be6159208bca09141e1662066c08b01221052026c0cd155a013408b83331566184c45b8aaf0d4e221c524875513fa282450b8a8503ea1ddc56a8ab1156a113408f8ad5156a278c49887c704c2027457c87451216106c28b84dd134e2e2c0af8372823f1cd42e586af156e104458282ff06d628e42058356819b0134559877b116e2924557404d93c6013455684b9023e052c0c48187019a2ac45a285f5081d052e0268aad0f8e052c4198173109e2ad40b38854829701345568909029607d44f1804d155a12e408b83330f8e203c20789970f4620042d58617129e2ada08fc117066611341bb8ab10bea212c08f416785d6240a0a5c04d155a052c04189090869052e4f1804d155a12e43d2814b0f06103a0a5c7a5009a2ab408b83330346047e4f184b912621f1c24f8a5f12121fac0d08b470f461f4c339404d94be059c55881f1030e045c226814b02de278c49887c703fe1b243d289a7033e059c08b8ab1089a07c40c3814b02de07fc3648001023e24dc0b687a511f61f1c4f18931134e0664047804c833f2ad40cf8ab683ff059c5588187022e11340a5816f02da0ccc49887c70002023c56a80b3156a1ea455b804d130a0a6c42d894e809b15ac4f1880d086e041c09385c316561e8c25d82310bd60acc44c804d09f6269c28981cb087d059e0a5816f02da087c08b833313c624c43e3800114c217d44d38167155e1a7c55b821116160e4c0cf843d06a62ad451785e103fe2abc34f89e314fe29e447d8437020e1bf427b851084232adc5858b7a82cf24c408b8333029629842fa840d0002064442d8166833f087c585892282cf087c3e38ab716160eea0a5c1170f8e0004045808f0122148c0b3819f1096052c1228ab503fe106c2188aae83ff0ccc2bf8a610166278c55b894f160a185c42d894305360b5c4c2835f086a1d4c05683770582277c37282571219067e000819f06fa27ac55b419f956207c40c3833306e2216c4a78ab682cf023c04880b30666278c49887c70002048c4cb85f5130617ac5588453030e07c41b8885b1096052c3c7824502ce0ed455a83d303fd059e2fa8ab116ae07c43d285170d922b7c21a411781160244520819f022e084408b8a4102cd084620a808b011e024429180b30f8e24c44f182c51562061c0f880010c0e091455a89cd14be060c09185eb042202cc55881f10c8e26743a24211964607fc4c28a65086a08444de80830962095c40789590e4a216c45b878e83ff061c05981f11646104c14d851710b6223c3c78b15100e0dca0b3c0010f8e24c44f18ab702de05b40b341c581021dd20b3ca5f0306253c2f5885b024e0a6c4c24117833e) (ReplayFast.packedGroup 6 0x119227fc465062513ee34b84c708823b32255cec10955139e6f486d089cb2adc55c8abb063e1bb226ec7c50fa1133624a8e570ac61224348894d08ea23ac11b8ee5099913562b1894d099f1a4447584751dca0c4c266c34708c90cde19b8694898f235c34a44ab91ae3b5a253ce5d1ce5125672d866a8913396c73944818ace192a005c00b0c9511d678a868e88e73c5431d44659e2a18da231c6590415118606489ac88bb226430f40138026288a229c91115650d0e1a18aba83ff034c0ff405780ae2aea042c3270109022e0458aac887f14dc272443b951a2aca162c2c51571023e04785da85670acc5574437851a06321abc357156d10c63048aba87c70f8c55d44298b5a2ae2213c2ed0abd01be148806e87230c7c1f2839082032ac4535810082a7054c555442588f219a220ec5911c8510560e38aa8881b115438343d9865a12221e6c50911150f2e47488bc815b28ac2d980ac878f086c3de43bf94762ba208dc2c102350eee4078b7710250c061e3843b060208e2155caa905561d021c8c3c9077d0ad6005864b1a3e0ad20a4c77f02910df615d85ae86ef280c3a54371893607a21a1c3c90a7d0cf61908aa8866317ac33c43218b6a126a186c2c103710b7e508828085871c3c4dc872a858331dc2dd8c748557318415542b38eaa025406d8426855f00ec1ec8213152506de0db860c855716d429542618e422aa20f4cdf31c0a1d0209dc1c70c59007e6a6813b1a95007600f801d13c1071e04980951581006e06a80db1581006600c801b13c106f66f4822a833718b445889da8203040427f80ce83170b0436e416f8ab600220b4ca6b0a12066a0a7c32104c1042652f865c820b12ac4a941038c56390a080cab114d61c62048c2230315001e55c8007156a024451d883314be11f455b832d0dd902464fc8ab6801334dc04840078eae199c00386a50a6a2aec37784eb04522ae422a884d155a1f2c52f8abb156e1bb41e4848b164a1c2c1b780b103d2047432284ca800f2ae40a7816f0556199c3ab82af0a720e542a58ab90f96298455d869905d60424156864516de202414682930fc200241c4861d08c217fc22e89d70e721b841fd843d156e040c082810102d21bb400386390c7e15f40e386cb037a15ba157cabb02de1a6433386ef0d9a2adc0b78ab91576199c34c86ef0f960f2438582c4855727e455b416f9572053c1558abb05d61d5c161854b0a5e14e408482ad16de0e544048803100a0a34149838914be0ce41578b4b0f460acc23e815b0e7229ec289843d02d2132c0b78465038e0f32161cabb0cce1a9c3778abb156e1bb424583e70cca0f7a160c36f076d0aae0a78ad509722ab20a7c53d1572199c3ab86a7150a11d43a6814f05562c243668aba855727e455b42838352160c58041a9954e06a2134c55b0b6a2b5a130c28f08660cc200bc01715950926554872a848b10e42eb41a99a6e34fc0d482f6846b17044a9419f9a6e067a119c51f00c22402115cdf10399084669b8ab11bd227d442187370d26254c6f841ff8b822a9a0fdcde9167a17042c6416f820a040431c4121956e0c9c1e4816e80972ad410d8121033a00bc025891881232a9c04841ed954e12aa0f4c4af155a013c0a2c103028907363868736833f347c3b5819e836b215c0fd41ad9a6e34fc17b85c10353347c2c6419f8b82254a0b9cabb06660a0a0b6cabb064e1f6a0b4cab704361b5c40d4145820215e209ec4731dda0d0a090cab5043610cc161411b98c2034c68f8d291a7e2abc5568259138e03e40dc40f1896e08aa077cde90b820ada045c77b01e10226044808b0a59034655b802108ee2ad44748157156a2acc41788fb0a7a034455781570c2e17f43f388e081db18b4508870513c103460ab8ab31509033648b8ab2815b16c449485b90e85024669f8952810b0cb418f8b4080f71f1c083400f9576004c007813f0c2101c66f886c680bf20e45484059839a152c24b405787960514304405580621822012c6130f19008e0268ab9066600041e48023004a086c55a883300aa05cc43587c514c625944a78b13155a216c02b829b16b226143c5888b015a243c36d825712f901560268ab900460094559861304362ad4419821f07920ccc3bb891f13f20ef4341890f16b20dca012c04d157200941e4833302dd00960268ab906660f24011805913f22c4c4358433051e20cc000894f160a017c175828f0a6600942f2890f00aa17545238ab280ab0ccc56a82e1155a242c25f80550491017e15685d51566055c12483650a1d016641980230792013455c83330002253c30b805f009a2ae4199894f0c2e20cc01183c900021acc0428023009a2ae4199805910660a6c009894f0c2e0004557875700e217244958b7080e31acc5578757079226a437f84f71476299431383510fbe05b40b4800301ea135c038808300f6129c5568b4f0e3501c60388b5505ae242c1de8106810b216c0a8878d0eb6249443587770baa12fc4fe8a0916b22dc455689490f8a08743d4812080bf2acc0b9885b02aa251c14d886b14ca017c5ac829b14ca2acc4198169010a21844c28490810b0214507897f155d021641987a902d22d6414d8a65156626143408491111a243c43186e50de1017e3138aae80b300044a7805715661d6c20681890b9608ea02bc19110b5008e0268ab90666))))) (q (q (q (ReplayFast.packedGroup 6 0x2bb424d8df30bce0b0c1448e391c86393c1ac41c581662aec1e4886b147620cc474802b11da2324361820b046e000420082cd038a286a092c0b30eca2adc1e4886b063e2c4c51d84f710660bac10d8acb0c8a251447488ed083e29642b788dd046e25e444f887b024a123c105428b94761a7c29f4289897224243b2886b09ee0bac10d834d164225142048b1114ca1384299862283f71dd440641cd93aa17da09ac4e70a4103be356843f1102246a033ce051c862aa41908740808711542c940418cde2ad455b821b155e3af455981cd01660bac71d8d631d9e2ae4625827115763bb441083e30d8e1acc1e4831f039e334c67285671626393c43589450862166c68f87650b8219dc19d86871622055c1ed813300c604141a7834d157a065c1f281bd05ca19646f48477033a00bc0348df10082010c14580ef03f6230446e841f0ae204a446487f3026a019c292881d051107ee589894516221d9455b886b1bfa110475e823715ce08bc27885d109ae0d6407a8e430d3e34dc0fd40ef887a23b455c8441156a0c944298d370d5a1aac4c780ef119216fc2004237928a09545888ae70d7503be6fe8c4b067638ec55a8ecf1bd237c40fd8e43094e395c18c869108ea08dc23283471dca23ac5788aeb1cc639942cc8631058e22ac47280ee8cdf2acc0e68ab915622abc34f8a63156a2adc10d80b305d62aec35983c9063e1bac218815502ae0d34034451196b21d6410e430d861a1d2a268c4ad0cdd07365578c4b04e2317c55685a701a61a1c55c8ab31042334c21385690902358c55e8335047a2aec7768e4f12122ad41758e3b1d9e1b1c6728799097217042888d37032e126c23c8df3039a2adc75e844107c6086c1e4831f10d6179c59089451626390c58883590ba213840ce867f10521342359c84f0d651b1e55d8ab307222ada359c84505591abe250873a81a7034c2b346a58c26066234ac5e10d9d1a4e18f894e8a23170400443e59bfa14421d9cabb07ca053418f83b289c71c2c08e83b487e70fcc27584e30c0a03d2347c31f156d17360118a130b991a26310886d0c891a0606f83f28cf328444ee467785da347c69442b791ca0ada2a2c54504390d6633183588bdf04c42f786768c3f393c387861e8237318469b8c4b0676347c2c68ab102360a1a337c5a104fe2b32335c5d30a490b161ca82c481f3318455685c101f117b66258799047a002200cc9f51c7637c4115801882c7058c286414986920e5a06ac0d502910066702801882931a7c0a441958d321bfc2f6877882f306540bc84988ccb1704082465d8c5a071e0e385d08b27121c10541498bea1e0c0a4441f89d6107a252c4a50aed129e2c984a68cb3393c24a413b95e204ec575465792160c2c09345d789c226ec2eb40b59896317c2fe80b48c730ca44a745d78ff61382294c34d05d60b8a26ec90910961372172c30705c910564228a630a51006631c8415003116f6542830b08f51536419895e899f175c4e34277813e120210cc3c9043209dc12a44bd98ee31d42a685bd097905ee7228e57094e05ec2c084ce858b0b141054005940e151400245ff8a7617fa0e0c1c11591192e059830b08f50b9617282e284d709ac416463b8a02117a31cc2c30c3d18de18585c908f5189e32f86048c3f125426a857f0d121e72182c30505b5182614d88588c0f05540ab8a368bff14dc1ca42c58f920b120bec6c915b5001655c87c302fa00122ebcce50bad179662585e482c3058410e42b798962ab462f82b68bfb312c47a405587a601522f2caad18be169c46345db90d62d643c5401f9bfa2af44fa81bd15ae277400f8280896b2d640ab8155096a1e2a2ebccd30b82220a2e7c4b70cdd14b673c8acb09aa38e429645bf897231822dcc53d150a1c9a2d9c1e91c851086556821d0b161404299893f084116c64f185f5081d16b642d894e899f3af426745a989720d7454140f981f20c722cec52f0ef614042cf859c856f169c15b459981f20b0411f4115822a15e22cacde9056d04ee09d823e8b2304745a9417b9d7a38ec767817a8033125471d857f09aa390c3ce8aa9003208fa2c3ca6313c61f2c2fa8395134d160e55c87cb14be0cb408e83390c8a132a25ec5bf097905ee727817a899f19a418c8af1099d15fe72784951cae129c26a456784e2293a096c701025a091a29fca630a7d1596531865c8abf1a6c373453f906628a2267cecf15722adc75e8441099d148623c842e8a232bb429044cd88ca0c4a217cdfd1c9e10ba1bbc8e506ed0cfe7318e65058e22ac2e0833e885f37c40de8e05092a13342b18e430d222aa423a8019038e08dc11f8510879b298c1e643599cae26245788319099d0cfe4728358847310bc11c415382a60bb206cc0d9036105ce0428abb0a7e0cfc2a981728a7f2acc0c3883082e702145598abb029a05cc55c444991361122296c1bd0f390cfe0428ab3155a026c55d87970322013c19f89cf156d149e37f8a968a4324d451f413b827618c2051c03d14e1021655d8ab701461a9c04286ec8a270f2415c44e58cd2262426a417b892a18c418c8aeb099d054e0bd834481a7034c0bd81528147139455d80a3156e1a9c52f8833147618d437640a395762adc55a80a30522144a051cabb156e2ad43c480a30a25113e48487b3089d147e2d786ec8a2715f4376451191fa) (q (ReplayFast.packedGroup 6 0x6455a8a3b09ee160471c8d611dda3b3c13885c101ee06c404c8abd09ce11e4331805b1bd227d2033ccd30b820cec6f481ff063615a455e84e708f2019c55a8a3b09ee1d5c35380f680cf34dc004822b1be2019c27240f794c61ddc5ac8059026903be721876f04c1016e625827103622af473c852d09aa0024134879c803302246b08abb00d239e4776813700821d5c3538ecf1572312c13882eb1c9e28e41468291024a31840778cd30ece1704343848101f6339419d81ff0ad22af419a805b065a2adc22086410792086c2738ebd01ee0f9400c82a90b960d5207bcc4b0676347c082405b989609c455c8041026e01a455d82eb14720a3414880ef0ece1a1c3538089024a3184669861301f6339419d81ff0ad212046b08abd066a17047278e791dda3b3c55b84410c820c7c1e4821b1bfa139c4a28b111d7a046c69b800907ca2bb400c82a900b60a0407b40199bfa37a400c40f781ee0dc430f411b95762adc1e480691572010409b886b04360bac51c828d052203bc4a2831f0eae184c07d884f01121a9c531877710fa114c1e7847d059e1a2454081fd1466144c13e87c5072617843d184910a2218fc451844281f72aec0a8843110e903be55d83d30df210c2044cabb00d239e4776813700823b3c55c8c4b04e22d5c4108cd305da1a1c240808914f62a0439e872d01de2ad471c858109ee28ec6f480fb19ca170419d8aa70ad2194c55b84410c820c7c1e48dfd129e21ac0aa815711aa393c75e817b140a04d469b81a91a7e1b444fa84790cc6135411e879d15ae384c00d851b023505ee75e8abb156e01a455c831f129e055c09b81551c9e01043208dfd088220840778ab5011237a4625827119a60bb4343848101f6339419d85c1154e15a432985811c722a0453d8e791dda1a9c76785651a6e06a469f86d113ea11e433184d5047a1e7456b8e130036146c08d41359066252401283730ea6242c548411b9a3e133a07dcab907662ada077c041157601a455c8b57055a0b1c146885b08620f2455b4089989609c455d80691572208466982ed0d0e120473c8eed026e010476780ef0a5e1a3c55b8ebd0e661104320894f19ca05540ab85c106762b2c5538ab51c7215a414581ad1bd20cd404440ef989609c40348ab91042334c17686870902010473c8eed0d4e3b3c0778abb00d22ae40208b57055a0b1c14686df10b6253c55b40ef956a38e4419828b12b606c46f480fd0ca6339443985c106762a9c0d68ab71d7a11043208089823604d2034c0410d4e2a1431e808900822aec35383b9108a3bb409b8ab918961ccc4e68ce50ace334c2ea8613056a157c19d89750b822ac469b8aa7035a0cd455b8641079200ac4a78dfd09ce166c0df815502ae0f841ed82751bd20bac4a283cb1622347c08d8e3b037a0f946f88e051c7637a455b83c91572110475e8c6100822d5c7678c4b069a393c03482e50872244c07d82ab0a56390c0bd865d06b1022655a87f709ee28ec5b3878711d205c4077808912f2082a09bc0410eae1a9c55c8aad0a5e1dec55d819f156e190418f83c9121212e404587710b4a04944a7862110d62d5c4b8815502ae0a9c37b813714f60d3c20287bf02fe2ad44198894833f01045568abb0ef614bc3538ab90dde0d0c55b412995760c7c37641258a5e1dec345404180822aba05dc76d0cd5020604089408083312c138819f19a60bb4343848101760b9c0208d6315663b3c55c8ab708821704094858115763bb41d983c90cee0c7c67284310ad22c4c19d815502ae2af419a84e7046e2ac400483e5024a38e40de86691d7a08f414486ad0d560712144ca3b09ee20cc3b288c511be1e7c0868976847b393c296423795762adc1e48ab9063e2c4c4358ab3076604a451d84f7106602ec0598a6316b208dc5598abb15722adc1e4843102ae055409480bb033e0b9c092423783d20dfc5438a5283d31a7c37f87b882532adc55980bb0166067c3b282e700822ae455a82eb04362aec1e4831f128a10c44358b1302ae05541a788c511b6237c0948236833f2acc4108ab881db37f424d80ed0b2902ee6b18c4b04e2317c55685a701a61a1c68f8133157a0b9c6fe8aaf017637a44fa858100c6139c5598ecf15722aec7768821060a334c672823d0f3217040cf831d07ca37c40f482c3156e3af422083c9063e253c589815502ae0a2471c8e431c9e0d6205dcabb15722adc18f83c9156a086c2208ebd1ac6312c1388c5f155a169c06986871a3e04cc55e82e71c760c943cc8ce50bfa067c0de84b90b823bb403184e708f22abc3b289091bfa01045598ecf10420bac1de8cd3164225144a78b13063a2c440aa815703d213841a68e43017615fc2b988c51cf10c9655c830595660ecc55b42e795720f8c55b42a3956a13dc15189bf06fd0b361738304858f02dc5b74041955e01044198d6315663b3c55c8c4b04e213dc51d8ab71d7a110455d8eed10420f8c36383c9063e334c672856708622c4c2e0833b0d0e05540ab8aa7090215a455e833509ce0b1c1458ab100120f940928e391bd20b344bc81c50d5a03bc51442cd9cf210ba163cc4b04e22ae436385670d0e2acc41085c119a6339419d8aa70ad212046b18abd066a2adc1f184e715760f24218815702aa0c7c5898dfd1dda110475e80410b023b3c5568c5f0f3217b42d38d3707ca) (ReplayFast.packedGroup 6 0x8de3488236847b2ad451d800314ea08f41ca42c38c722aea142c14d05090a9e2558112846f063c4a68365062503e62e080f8833f23a4161401d846e2a8c00e801b06ed059e0ca819f0999044e0d381131d9a110455b411b9bd20a9a076cd371562059c076811a877f23a455780030bfe1abc5578a3b09ee1d940018931072a263c0ae81e687431e141d043b39542069a1a3c32b06520d1a07ccc611a3e2abc62580f8803f2af400f438f96522aea19bca5b08cd044e19b838e81572aec1e981431066044c5134035828600d44c98611065202ac18a43478f5619f20d3c8230d2e063c1898465034e3af43d7417b9bfa27d43dd81bd02f6158c348818f062611940ca88eb068e25321d7c94d06cb0d94232437186e22aea1c7c18f032a13fa1b8c5af129d0da62d084a486cb23ac0ca401f837a19e400f4211956a23a4001853104222c4c0bc434389460d0a1b1cabb0006013458343599576000c026898e8017002c0a9c1530d350d1e3ce84891cc639941658e57117210721a1c5a10af10cf60f68952842f1e742538581042d0cbe04984d8864b12745444041869601043394321812a0d2c3f1430d989609c42b381b1157a02646f486d0860b0d2c52242e7821a0bd451c4115828a203c088811485c30ebc54a42cf8f46202a162c8fb0ca90b0e29d86ae826b37f4625827105da1a1c273865b157a16d409a42b5879a082a00ac5a1002a2d4214bc2eb128900165348005043903e618e80f9061908660018a5f043213e42cf800309ee08641b9849f052d0aae0018a5f106608643da42a78b8203b214bc76508aa1454327820a851305ac11585c100110a06556859f0c75040e08f810284fb020c1d641378b0204da134c269156909d6625823706422a8a134c37f06e6209211ecab511d213dc41e85e306a208f2130c7650bb218bc4b6821c847b1d9427b869d03ce176437f86d883cf23a429b840703cd08de6fe85b2844f23a417a84de807300e4561896714a108461a88a4c82f30d7459c82a480332ad427b800306e60dfc2fc801914be05e200cc4f709c208742ba86c509e5000e55780190422000c3528aac80332abc11380190422000c556897516ae0af2108cab900322acc1088ab1044e053c55b4233803a006c5a14227955e000c55684bf044e2ad40018aad08aa2aec00c8ab906661d9427b883300062ab455b83c9160a0f8c4a78023162605540ab838112f2145410582190d5e12845328b11128e2a0c5078066844f2abc55c8abb00320f4c1998003155a089c4108ab8844f2acc310819884331d94545411b9bd2046a10bce3b15450846001879883ff2ad444d81790d0506de3bf821d0bd21bea0d6ce4f02f5011e379804705ea0b8206ac09301a9005625184d08023004400a832e80272abc35383be801b0034009415384e2054c2b341a79dce27c20cfcee508e5065677289f0832337cc386418f9dda11d20bfceed0aad05ee330849482d711e424a41378cc219a209ac4270ad104b65538568824b18ac395411b8c563912089c32d076901e603c8664821f0b1455c4105842e089a07dc461156903de10c84d2816b29ac0ca40a1816a1792048c12d155d02262938aae802f004400b407981a61922034c33509cd017655e806309cd000e001801915722aec1998ad5155e18f455b805d052e26bc42d894e80bb000c00c8ab915760ccc55b83c90a1e086c56a8aaf0c7a01740c8818f01422c14068836712ad017655b8ab90006006455d83330792143c36983651609015e41788388007000c55a80191572015c02e8ab3155e2adc4198a6303d22aec1e483331626016a02ec05700062ad402e8ab7004a184c55c801914c6016c419405d80062abc34c87771572006455d88f90d622adc29c85350c82173202dcabb079210c443584b480af2ae400c8abb06661bb455b4041821e044a001caaf00822acc55d801915720ccc5588187089a2ad451d883309ee07c45068a6701661824074861703aa2994525878116461b0c151835100f21f4c1ea87e509d2166c1ed8ab7000610ac011898f0f9e12dc02e816b034d0106020801916322ada020c04100322aec55a8aaf1562015c55b8b051476006455a875709ee2adc1e4818915720ccc351805b053a0d8c033809080b7062400c841b0046016a02bcabb1c720104625856719ca157c15a80570b82334c19d81a9066a139c23c8d37154e34fc3098ab900320ccc55a8eed155e1d5c6fe85811d9e20cc51d8ab71d7a11044a78b050d4e000c17f88e91bd228e473c829b0532393c42d86631ac218942b18009042231843488df10f3a38144a688eb1dca1eb430580691d81016e0fe805a80d3114472b8e43067a18aa001cab707922ae400c8333156a13dc558844d0bc61fe407a8369071e069c36785d906e6000c0db406784662ada02dc757156a13dc30685970b8e234c20840579572006455d833300822ad45578a3b10660f4c27b8757139a10c401886a70c7a28e417a8a3d0d46043455b802303f9010655c8641156d006655780410d4e3b3c55c8c4b04e22aec77680691cf202246b08019156a38e42c0812518c22adc75e84410c820f240948dfd0c2633942b3886b0d0e12040338ab7157601a455c8057026e0c7c26d8e4f079219044358c4b0252159c67280410c2637f42208ebd0d4e1d5c044812518c2))) (q (ReplayFast.packedGroup 6 0x4e5578ab5004e28ec27b883300f223a41a8891b0006004c52f80190166015c05786170eca067c1df84c50a9a2adc15187c911be0f8c52c810d118618bc0b1837e80f32abc55a8019004e28ec02b8abb002602cc057861709ee20cc26f82ff06a21b0c0a68ebd156e37a46698c4b19ca0cec72782ed12e6171473c800314be277c0448ab10082000c4f187cb156a160471c8c4b04e2347c13b809f0266194c55781ed05061b4442e85630eca009c51d88330d8613dc1a8801314be00646b1833d07c608ac766879d129a059c76e848311520764190807f022624e2020c72d12b9004e55a802710662abc51d800314be006427b8979002623a40cf891b06a208f455b83bf156204241d88ac5156a28ec41980790d5a07c455d80b308761cc40ab81c480272abc00c8027156a28ec419876500061f2c52f84f7157602cc057814d0c2e278c0448ab1016e25745b68a0100261cfc123804108220dcc5c48a52816f37f468f8c4b156a00640138aaf1476015c66982ed157602cc057814d19ca0cec6b185c1067a185c6f487bb04e2027c099805d03da000c4f18e790b0238e47278ebd003e21743ce8563129a0a9c2288e57003a2a8c69b8e1303d2006c2fa8949166d022600189e3155e1d943e58ab5106628ec52f84f70d3e2d640448a77147902be55d800301571b344b0810880f3000c52f8abb139a050c1a38635015e258202bc00314be2aec5ae80aa804f009c4fc8ab68083000c3e5810d14ee0452013caaf016e1d9455d8019156a13dc00180b301a6089c185805700822ad400c80b31576034c1858057044e2abc05b876509ee000c0c381f3156e0f245878327160a132458983dd0c0e055c0aa8381127a297c51d81db12360d443fc86c304220bc403c802701c60dfc1188b1113820832020cab10bea2adc1e48b0f064e13245898607008228ec5578765156a13dc48d83510546098448e40d3956a20cc00189e30f962aec5578765156a034c00189e30f962abc3b28ab509ee03b400c80b315762ad4532829b0532216c05c8ab681db03b40cf88fb060a28ec378835881db2aec00c818703e2000c4f187cb01662abc05b8765156a13dc55b83c9064e2c14589894f02ae05541c082d905ae297c51d898512e60d7c07d888b05460c144ef808304c225bc37481a30a1a17ac52140d3956229ac55b83c9064e2c4c4a78b5902ae05541c089850113222c1d580890dca0a9205cc327129d02de5ba8ab680f3067c3b284f700060254292810d0642079c2e988cf127209f41054019955e006403c8ab5106628ec0018a5f1576053436681090f4211f40c48ab10f2a02e405b8ab70143147c55d4079803227e455b4019955a2abc55a84f7000603b455b801914be115451d883300f223a4298891b07c60d443b2819f022624b41df84c5169617ac3e48a7f14f2175c3004079956a00644198aaf1476000c52f8ebd156e03b467285fd189609c468f809f155a169c62f80d30266160471c8277157639e43208ecd0b8225e46f481ed0506194c368811b18962ab42d38c5f01a62abc68f8ce50bfa17040f68271013e04cc1418277156a37a432986d1156e03b455d86411d9a39e400c88331476000c52f8ebd0aa6160471c8143001e1d1c4cd8a6d078a0b0c4a3863507d215343d0847d059a12140c489f31a6e075c0f0807901421234489822b0e9610940818563131208da08dccd3050e08ac212856302360cb431a854d0f420d244f98d37063a040c4c4894d034e059c2288edd1dbe18cc1d382b682372ad455d88331476000c52f83c9132a2c4c0bc81ff043214543e4849f0b12227c53e401995762adc1e48003155e2ab455a84f7161e0c9c08d88e9105e14c458981790eca0d0c00c411b95762adc193800301da2c3c5578aad07922ad427b89eb09922c4c0ab815502f21d941c08a3b0236044c419411b95760f2417f8a65088a084c4a3411393020dfa076caaf155a339462582711a3e027c2d38c5f01a604cc13b87991bd234dc32980a10ed60bdc3688325156e3af40768abb00062ab42b584b91212278c3e5880f1bd237f42a98ab50b0213dc71c8143104227340b68ecd065a0f7c08485f10bd6297c22a8a3b10662db40c489f30692232435b86a1003e108473c8ac10f7610944e181d10ac62a8c3b489890326253417f8167040a094a076ccd3156a160455680031bd2312c1388d1f013e169c62f80d3026609dc32987991a6e1dac67280a105ee1b4471c8dfd155e154c12c81bd084a1eec2e08abb0ad612e448489e30f96203c27b8a5f08aa28ec419897911921adc17d8e7912d2158c6b1811b01da18cc4c48af108a212ac089804d143214543af82aa864b2aec55b83c91d7a2ad42c08aad000637a462582711a3e027c2d38c5f01a604cc13b86530f3234dc3b58ce501420bdc3688e391bfa2abc2a983af19a609640de84250f761d9425c890913c61f2c407856b0bfa297c22a8a3b106625e435b82fb119225a473c8d630ac6007408d863313122bc422884ab02260c9c0268363162616a428a8324875f2aec55a8aaf02862adc55d800314be20cc366816d13a10dde196859a86d30c640b3c8eb098e059a0dcc79d075d00e62988abb158600e40dc88d90d6a0da21b2cab30eee2aec0018243156e2abc1e487571476275c4988709163d090e420883f0485) (q (ReplayFast.packedGroup 6 0xfac5814131863e0dac2898b02814b3b7c76e83a5073e2aec1e486171626122c1958329040a0fa4052842d0262121207bc3e907ba06ec07b41738a86082a095cab509ea04ac12388e311ce22fc38883c1088604e42614159956a0564454417188e2013406f820a81772ad441d8a3b0fee1d9447688e909ee0fbc0f4817106fe02ec10541639d9e049a0adcab910761b240f887cb01be297c21489e314761e3c02681870c2e263c105874f045213bc4d1885b02ba2adc2f08213136e0f241a984030f4a2e2c1b9860509fa211a028c0510ca1056654c84f5113e00dc0e6414d955a2d245528517038610c20a1c30307ae08e2099cd3719ca334c03c8ad9046904a669b812881ef0fe4508870505f203da098c2790e0504a668f876a823b159c672855b0239049e55b8ebd0882018a08ec5c11539046e33f8b1b09522a3a08ac0db019202543c181b682271e0c3ec40fd849208cc09240fb8ee6111a076c6ff03ca074a069caad11fe29f4280847f075a229409888ad0886117c33a85f1102102ce2fa869f0f0617cc47f840f095a005204fc69f0f0617cc47f844b0029026e2fa81690096060a03cc7dd19ca334c2e08ad9153900660b98abb010a053405480fd070a006455a8ab70252042455c40638ac6059a02bc48900ad01760b4804a809f16044c4404b81be0e5200ccabb00322ae41c88ab680332aec04280191062061455b8abb0afa1bb200cc0190aa62ab201cc84502d2037c5a5401980322aec04d8017009e2dbc5978ab6803300640fb8abb029a02143fa8185009e2adc55d85af12a10066422801914be11c455885f50072278c47d87cb02d223240ac81070f22199c3074039956e2aec1f6814d0915006655d8ab9156e0c7c376401594c61b8c45040138026000c00a8aaf120a006406f83948033005400185f500ba2adc1f181828027005402e80130c961e6200ac05d15762adc142805d1576004c00a8aad00321b340ab81551055006602e804b01a62abc0018b09156e0f8c4228a5f00321f2c47d89e30672060c0ad84ca803300540698a8515622ab40f88013156e086c55d83c900ba2abc059830b11be03b40e785290b76014414f4015955e000c0698455002a037c1ca4015802a01740098abb0072055c0aa882a802b2abc06984550006005406f8394802b017400c804b155e034c29888ff0502115400184710eca2adc1f1801304362aec1e48a5f1612005401c86170006236c14b848716221514231405795e20da201ccab7157601740258003155e034c2498b0914f229fc29883e3108a004c10d83c914be03b44ff80788033017462582711a3e027c2b381330096034c557800314da2c245428d63157a34dc3b58ab1156e00642f286a100c6065c75e805d1562012c0018aaf01a62adc5368b09150a00645568d6315760f8c76680571c76004c6f48643045601c401c874b023e040c0d684a7063203ec00980d3155a14c45578ab704362aec1e485a101d903ee11f83a902ce2bc47278e5681db0bac46288bb0aed034e55d8ab70792017400982c701a6055c0aa885b0b5e0d3421b826b0b35034e55d82eb129e122c1c7832b128e11ec12f819c80bb034c02e8abb156e0f240258013155e000c2fa89e307be038c48280df0d020e542c38a7507260ae2071cabb002e0b1c2d640d38f32017600189e30096034c4228ab714be2abc55d805d065a04740718b0880bb0174059801305d6000c4f1804b01a6037c4228ab704362aec1e487cb14be2abc4e6894f1626055c0aa8765128a14a458880e30cae2d2c460841e81c723ec00187cb11b6049a069c05d01a6004c55b8abb0792000c3e58a5f002e0bac05982c70d66191442d88950f46253c245870b09c60dbc2c181a116be12c4407405d81a62ab4557845500ba000c21488c90ad50176556890901a63b3469b8013156e086c55d83c900061f2c0258e7905d603b44f184b901c62c844bd819d065a270c5898ebd075205e402e40e385d62aec556890904360f2400187cb13c6060c25c85eb101e2c840ce8829043a162c280853301c503b61758abb12120f2400187cb14be05343768b3103161c2c271832b128e1acc24c84cb0f4606842578b5f101d038e1c482ac81a7004c55b821b15760f245578003063e034c162876501c624c41ca898f09d603d41b5837681c72abc55b8abb063e004c1e480d301c62ac455681f1108a000c364859b1562000c52f836b03460ae456240e380060b1455d83c908aa15ac589839508de232202ecd1f1896159c3b58271013e04cc6728dfd00ae38ec55787130bca17f46b182f70d4237a402e89f5037a1eec0d6856302ce253405784a681a72aec16380030862166c0ab815510b60dec1a6818c816f1ab44268a268097004c55d8ab7064e10cc02b894f02ae055414a889105d6012a057cdfd046a1eec00e40898b821dac6fe858d050627d40de8ad705be271a03fc6d10b8206a202bc057105e000c55d8aaf156e23ec4bc819f0026086c1e4807f0a6e148c432861c80ff2abc3b288e909ee15c4175894480f311a4001405780262abc55d82c700f22b5402b407980262aec16382eb155e13dc0018aad0eca297c419845512f22adc1e4821b128a102442f849f0932082c3e682230b5e00d41b84057802e02cc42d80ae806b10dc42d402788a20a9a00cc0351575) (ReplayFast.packedGroup 6 0x253418780270c3a10d444f889b13be347c02585811c9e334c69b8ce50b1e317c56c801c8097318456c80af1cae11441538ebc804f358c5588abb0152031c669825d003233942e083450132157c55e84e71c722ad42c0885d0252007c3ce894d02c500760578ebd1cae009a000c01d00d60c2c55d8ab10152073c0008aef00a214a41c08ab50156185c00e806b061602a455d8ab1039e01442948ab50b0228ec5778e4f1c720e041798d1f108a00046b1801919ca031c669825d0b820d142af8abd0252026469b8de90da2217455b83e307923b3443481ad13ba08ac02b8abb003a01ac18580a91562073c0288529156a000452f8845003211c447f804b1262278c0b981790f6a112c58d858f131a0e8a025c01d00d60c2c0548abb1562073c0288529156a2bbc1798ab7079200041c08a3b14be211423889c9016e236c025827f13ed015e630892f15b205642c6874b0206395c02b8ebc80d7358c5588abb0152031c669825d003233942e083450132157c55e8c5f0266065c56c801d000234dc55b8ebd00e22adc00e8ab100da2ac400e800108e22ab455b806b00ea24c406f817280eb2ac455d801d000211c45568ab700d628ec17983c90c2e297c42280b71392236c025827f036d01c668f858d108a2aec366894f064e272453c832b00322ab4249833709160f8c52f80a91ac637a407b80710e96047c092807507920bcc0ce8a1504be14a203acab51c7228ec2c0813702062b140a483f107c63b3472780d31cae029402b406d957605540ab82f30152061c19381f3028627ac1c0872f07ba0b8c0ed846a80d72aec0aa815707920bcc0548ab500d60674294872f04be06142be859a80d72aec1e4815502ae0bcc0548ab50602086c0ce834d0a5209ec13c825f06122b1c2cd843906f9012e216824f043e00f42a38462803b006455d8ab1000202a4063847100d60bcc0368ecd1a3e358c630813319ca334c56c88fb04ba17041a280990abe2af42738d371c9e00744f1807b08e201ac55687cb058a297c4228a3b02b6062c1cb88db0096180c2778457048d007671d81bd02d637f46f487bb15762adc1e48ebd0f96278c55a8e3b024206744bd801d13860ea409d406d95762ac4422847100d62ab436481f10f9623ec4f18ab7063e0f244a7859b02ae068c1bd8189030e1eac107813105a6236c0fd406b858a15ac3f3844e80870d343b04001957200043208ab68003358c00c8ce515622aec05480c719a609742e083450abe2af46fe8de913ea01d468f81cf157203a4179809909ce01ac7678d370b02010c6308ad9026616343dd80fd026e2adc75e8441063e01b44a781571c9e01dc55d8ab9156e0c7c1e4859b129e00646b18ab10152031c69b80751a3e17046728cd315b201ac12e8345025202bc71c80350436000427b8765120101de72b8057030e0e0439787d505c60c1c41b404395762ae4021861708620f2455b4043957201d40218abb156202a40e780e905e6061c199844d0d1a299c036815707020b24171830701ae01dc4a04043803212e447d8ab1157601ac41d8a3b156e0c7c1e4894f10d6166c59d804311b61fa454d8173131e04e451482d10986250c52e858f0cf611241b987d307fa04ac3e68034808725e4021403580de00d203acabb00d62ab425c8ab7079221ac59d88ed12f205ca036cabb07860f6c2cd406b80d62ae43208ab680d72ac455d80751a3e2ad405481cf1c9e2ae40748ab7029e0c7c220830101e2236c4668d63018e334c12e801919ca17041a280990abe2af427382ef1c763b3c0948d370792253c035859b02ae12e41ed852918c22b64099858d037a05ac55d83c91a3e393c0368ebc80eb2ae45588ab701e2236c4668aad097201ae55d831f156a0c0405483c90436253c435859b02ae055440683db07c20d3429487cd086e216c3d5807505761cbc15f843900d62b1a09dce57094e04ec19f80568277395c18c8dfd00ae059c7318e650596066c18840f1956e2aec55a82ef1c763b3c55c8019156202a40638ce519a609742e083450252358c1e4821b0602110418f814f0862166c0ab815507b60f841a685291c9e211400080f100de0b9450d8913086e27743e6837506f20d9c2898a2914aa297475e819f07fe178412e85c1068a02642af8abd09ce06f40b5890b1a3e2aec4358dfd1a6e37a44bd819d0f76270c11f80571cae2a8c0578e130c522b64413839b18c2147406b81a481e32ac455d80a9018e2ae455a83c90862055c0aa85291a3e393c18f859b07c20f6c00c814f08820c046b18cd304ba33942e083450132157c55e84e705de38ec76781291a6e317c56c81330b1a06f40b58ebd00db37f469b8ab1157637a44bd819d015e01b42538e5712260c643a5813b02cd00060548abb079210c40ab81550a52242c18f8b1310d60bbc35586ad11920704556806f1436000421b80f1131d070635586ad119212e459d898f102221dc01e8a5683772ab42a48506836f2ab4238845511fe12e44f187cb119220620d6ca110e0a22d4528415f80322d64288821d0eca057a0b0cb591642058428841a18f9623ec590835d16be0eea03dcab90f960b1452f842911f62114356898f0d02267c464807b0bd60b3a0cfcab707160914483419383960702048c50301222bda0c6c7bf11a10446088863e82c7058c55c418b88e2)))) (q (q (ReplayFast.packedGroup 6 0x5540ab80a90706000442280271576185c531869f0066036c55b812113d628ec1f3802a80672ae4013801900022114531803300b62ada019cabb0242009e01c8041003200040138777007216c425b808d00922aec0aa8157007202a4019834e80932ad41218a3b036a275c39f8141072900e601c8ab9157610c41e48ab6807300e4000802714c6012455d815502ae00e4054834e80932ad451d8b7310660cb40008019004a184c55d80a916fe242c3c58b59077a1b0201cc02700021ddc34f85b8804f009c0208039004e1f2c00080190bea185c5c58abb02aa055c4f18a610d3e02a43238b7f069e213c4858ab50f160f342b28af506b9010600085f515761b340c184310d8100e6013803900022adc4f185f515760f7c4a740398002298434f8033156a28ec02e83968067006400085f513c6185c07d8abb02aa055c1d0847105de0d34530869f02d200e43e582dd108a01744648a79134e28b440b839d0325009e55d8ab9156e0c7c0138617129d009e0198027156a2adc00c8001129220cc55d80a916fe0f24485886b13962d640f4821c8067009c55a80010d3e02ec2b2402795722adc55d831f129e2ae455b8abb0152055c0aa834d0032000430b8871004e0b94180831f0792086c435859b033e07740f581d50066144c1cc8367042a286a019c0010c2e211455d82ef02ae05541a682dd14c61a7c0548a29130e0634015c0010122057a013c84514c62ab4236875109ba1e0c20a811307a217bc4084001800200ac4f68ab680032aec0138001005600cc0288ab68067055c0aa83810081009e01989e3009200ac00086a70eaa2ac455d80a905e6015c179801913c622dc3538613030e02a43b182bd150a1c5c3e58a1d004e297c55b83270792086c28786270341015e55a8833156e0c9c4a783c9006a055c0aa838105c6242c50e85c30c3a297c3e581710232226c114885b042603d412a81d915c9012600c803313c6015c55a8ab1005611340008613030e2aec0548ab700920f240a6803480af2ac4015814f156d01060548aef13560e0a019cab900662ad40208ab700932aec55880010d4e00ac0c38a3b0eaa0ccc05482f300a20f244f5814302ae05541c082e303b60c1c48384f70c1a019c0d98081165d0106054802b155a00044ba8ab7006b2aec028815702aa0e0a019cab1157200ac0a78ab6805700cc01580010d4e00d402087fd16c90106558803503e200ac185803300022aec0548ab50b7a11ec3b0806f161221144ba828d10b605f41ec4035806600040548019155a0104419803480832aec0548001155a25d455a800d0f120a3442d804b156d00d651d86130ef6112c4ba86a70d72297c084839509660db433d83730f6a13e448584f5152100ce0158ab90c822ada015c033156a28ec00086a7003220cc0158a5f0f961ff458180410e7a278c0548b7f12160a9446a88968057393c55c803300022aec17988210c261d5401a8c61156e0f240158a71007a0124126402b957237a400c8ce51042334c12e85c1068a157c56c80331c722ad42c0804500fe21747678d371562015c0008ab715760f244358033156a20cc51d86a711f6276401584f711d210b448d837f10fe270a02bce79024e25343ce8d1f011101262b685dc806b00640008ab90c262aec1798033156a20cc55880a90ef612e44ba82db006a07c406b8ab7063e0f244a7886b0392103c46a85050246156201acab91042006400089751cf23394669825d0b820d142af8613008a2aec6f48e4f1d9e00cc55a85811c7234dc5588c5f15b201fc42e8ab7024e0f244a6886b0f3a141468f8088806700045588abb006a1f2c52f89e305de02a435986450c3a10d43d18083156e1b54444819d007a00cc4e186130eaa29c41b9821d09821f0425d84b901ce2ab406080bd0a320d3415f4035806a2ae455d843107922ada01acab9015200040e48abb03861d3c0ab8155069a06fc17786a715620ab41dc8975155a0b94037803510b604140308ab706020f242cd806706ea0de40cf8257009206ac0d780ca80a302e455d40278cfe12c40f783bb0e9e044200ec79d038e085a000cabb004e014455a8e39000202a41748ab1003a12140ee81e31cf2358c00c8ce5018e334c12e85c1068a157c55e80991bd20bcc3238b6513ce1b447278c5f0b0204cc42e822b0f3a253402b8417129e2ada02bcab708b6123476680631d790146000801d001a2adc025c04b1575009e00c802713c62ac455d80a9018e11c46b18cd304ba33942e083450132157c55e84e7003a347c0008e79025237a43238b7f1c9e213c4858a5f0f9618743d180511576000400e82c700962ada028cab51c72160444d801f10ba1e743e9894d061e01440268a6708322ab40f78615089d01462c08abb0d9a34dc084896118be2b640578e5708a20a9c0d38ebb0d263b32025c57d129d009e55c8abb003a10c41e48ab6803b000473c8abb02ae007405481551c9e2b3c55a85811bd238e46b1801919ca2ac40638cd304ba17041a2855f157a2d9462f813304561e744a68b7f01321b4442e82f30706098c1378ab71d7a0f8c1e48ecd0b3609541028062803b358c5588abb0152031c669825d003233942e083450132157c55e84e702aa055c30b80011cf204a469b8de90c8e2dfc1c1834f1c9e213c4858ab51c72160400f885d0f3a) (q (ReplayFast.packedGroup 6 0x1ec4518402580722ae200cca6300022acc04287770d4e009446a8018806712dc07f861a805f00bc556809d001a00ec55d8ab705e61bd41578e791d7a007455a85811c720f24727802b0046213c0008ab30d4e0214435802700662a0453d803d021218743e586cd1136226444e889f13861be410e82290d0a173c1ca403d9bd2000455980451ac202146728c610fba157c55e86d110ba158c69b8ab100462ae476784410d22063c1898465032a23ac4a6879d003e347c3b540339576003418b8ab700022acc3aa803313c9007601d84771575003655d8ab7079200ac427800115661a9c04286130eaa003400e877714c600942298b711702176a00ec0011566184c0cc8ebd1c9e37a40008ab3008a35840428ce519a609742e083450abe2af4368800d0b02007471c885d007a39e42b180231476184c55b8dfd0056213c3538aad18c2027409980270f7608ac3ce894d0086187458182a71136227444f8a8114f611444ef80ef1cad010e6f48ab91d9e11040bd403d800218f200ec00d156e00ac154801595760f241e3821b05220d342be8b83009500360008ab30eaa02143098abb156e0f24015884f0d4e2ad417e821b078e00343bb8a63004a114c5b88b8105220d34435857d009608b45ac805306aa09b45b58091043a05840c687bf096e05d415a400d95762adc1e48ab5078e086c17e800115661d5404286130d4e00ac00e877b097224245ad897516e221ac0068871164219c411687d30a82005428087c507122ae200ecde900022acc0228d61010a3394669825d0b820d142af8abd0da234dc55d8ab707922ad41e3821b1c763af43aa86131bfa393c011802b18c204cc03c8ad90f7608ac144863d1cf211dc148834d0ac600f42be804b00a629c42cd83ff06aa007468f89b1054225340578e63076500e655d83d3000210c430b8198805b153c443402380022acc042802d0eee1a64011802b0eaa1c7424b8ad10a962e0414e828f155a2ad402186130eee29ac05a803880872ae43208ab68073112c1d5402d805600b40208ab6805b0004559802d0ef62adc0118641157222dc524402d95620004559875500462ab45688ab700562aec1e48327005a014401c8ab5160a212430982f30ffe014c021802b00462ab456882d305aa000455987550a7a128c13980f30af5010e27b88e904ce09a405186f4807307e4029829480472aec01580011566021414e828f156a184c3aa8ab7079221ac01186990eee00945708b5900b22e044e585550bf5008e55d8001156602140158ab7079221ac3aa8613051e2ad414e80230ef6242408b850511aa2682011c02b00460a3c55a841b08260004559808500723af473c8e4f0b0238e46f480451ac23394669825d0b820d142af8abd0da221742b18d37156e2c143aa8613053a2ab4630809d026601e456c8027037a1e744a68043156622dc06684350846284c04181f5170d010e55c8ecf08821a44475819502fe0c4c09e8ee10f5e114472b8d1f015d00e614c829b051e2aec179803b07a60c5c5b18039008200dc30c824f04421c54039822516fe0fdc03e83f48047000438e802280832aec1938031129d00e602a8aba8047000455980850046278c01c82c5008212e404782e0808300e40008ab3010a010401181bb0f9623ec0218abb156e0c9c1e489e3156200ac42482f305aa0a6c14c82d3118a236c4a7880d020e034425d820901c2014c07584f70186031405f826900ca08c406540438072000401182c511f62acc29e8a730fce2482011c00115662a1455c800100562aec1998ab3110e26bc55b8abb0536008c4a7855101a2258a020c28f005500e6015828f156900de55d834109b500d60bf813d062500ce36a855d0bb900ae01582f300022acc16c86a715f2152c556877b11f100b6068802c805f000431e402b800218f200ccab506e600643a94027921623ec5bf4019906628ec27a8999039a087c01b8ab7045e13d458e4015956e0f2410d822f063e00bc1e388a7064610f42f08722800300ac5568abb004e00cc0ab81550ffe000434f802700562ab4185801500321d6401a8abb0152185c0ab815500862ad451d810903ca25ac487835d03ea1ddc25d81d501ba0402019c019006a11c4000869f004e00ac556830b002a2adc33d8a6b0bea02a4249845b0066000434f802b002a00d453585f5015200e45568035004e0004325876110f20a340204039956a28ec15980ec8067033c08085090976043c30a8672805700540008032802b2adc01c8051157600e4000869f006a00543668108802b009c00a8ab7006a00ac0008ab50136192a020c0a903e20c540538484807300540138abb02ae05543ff80351576009c00a815502ae010c55a80010d3e0424498828b156e02a40ef8a6b147618d400c861708e22d941e488cd11be26541d581410236082a00acab70002006401a8aad01aa154c34f85f30f0602a40ef8a6b0bea00540008019006a03542a98783157602a40ef8a6b0c2e055c0aa809f08962b3c01c4015892602cc20784ad09f2005455a890b08f500e627c8ab4806b009c55c8641156d00ce531869f0a160452015c641004f2adc01589e3000217d40138abb07be2732015c02710422ae2013cabb000200ac0138033015200d455b403382d205c2015cabb004e2ae4199802b129e2ada015c0271576) (ReplayFast.packedGroup 6 0x17242c1401984362aec1e482eb000600143e58018803f001400189e3003a0bac55d8a390526005c3e5832b0b9219142c189c30339001e10d8abb079200741758a3905220a4c00b800314be00143e5800701420544058870b09c6191400cc80f16421e8c5af4011964216aa006c00d004a1d5c55d801d06662ad427b800300222adc1e48b0506d61a9c4198a3b01ea087c0a58a3908161a541ab4011804e009430980050006278c55a84f70f962ab40108909097205e4407858b106628ec3f8400d8032008c001802500262ad427b8abb003a1d5c44388331476284c0c185eb156e0c9c006801105ce0dca00dcdfd157a27d400189e318962b5c00f801b0b6a0474630859d12d100660098019110e2924509865f0305006655d8ab70792009455a8581000a37f462580270ace33940a98cd30676170409684f70eae37a4009861315c23584005831b00fe38e455e8009037a10943dd8d371d9a000c4f1801d1cf21f2c1ae8a5f110e066453d883314762a045098c61118609d425e804f1d7a126c4a6856311d613ec00c889f039a051c5124019956a13dc6f485811c72007473c80051bfa2b04007862d032a18cc00c402380262ab4011402796322ada00ac00313c62ab400a87130ef60cc200acaad12120052012c01d057a2b545ab8aad0047001455d8003009a1a9c206401d802618f2002c00500262aca007c0030906128c086862311e223bc5154005801e004c002875700060332008cabb12e628e4018894e800b009400e8005001e004c5598abb156e01044f48613160a1d5c01b8ab509ee0f4c01480230426009c0084029955a0662013c25b007d00960098ab31509008e55d87ef10ce00c44f74021955a14bc04b401d800a003c55d801d0cda0f4c010861704de0eda010c00f000a007415e817715662b542998aad0ef61d5c211401d950a004c5594005801e2aec0118025156a13dc0098ab3000a0324049822f113e00741858027156e0c9c02880290a9627a416d883914a6017c14c856104d210f410f80530482219c01082508053003c55d8ab7160a00940118ab5000a009c44f84f70eca27f44cc8029043e178411d840b142e25cc2224029956a227c27b800f142e286415881cd025e2892013cabb07922ada00ec025156a001444f802300262acc30984f70eca003c55d8aad0a5e1dec312871f0b3e14042798281008e080c4778a2501ca1af435f8207053a110c13281cc800b009455a802700262acc30984f70eca000c015830b000a152c3948a53003a00940118ab5004e004c5598005001e2aec4f4829900560c2c2a58a531072000c39480290c2613dc55b832700a22c141de82a506e609a42fc8053043e219c01089d2803b19fc1a5836c800b008c0128ab51c72009c009800f156600a43548ecd189609c466982ed0d0e339419d85c1025a12046b08abd066a184c27b85811cf21d940018ae11bd234dc00486d1045610940028013097d001663080050cfe0b0425189bf028a043424d86231d7a08041b688ef020616dc2b1877d0e86013c727801c800b009455a801309ee1d94559800f157600a43548003156e0c9c1de8a5f13fa284c50b8a19149229ec002818101ea087c3418373049617ac2ec89b5146a177a00ec691003900ae55684be80532aec1e48ab6804f00a40098ab2804b0094309800f00460af45ab8ad5155a0662012c0131565008e0098ab31509003e00780131565003e55b8013001d0056064832e801f003c55687570d4e184c312400f802618f401180250d4e1d5c30986251d7a312c6728567061639e46b0802304362aec1e486a70eae393c2c28271002e1e6c41686370656003c309894f19a62b8402985c101b20cec5588d37013200541aa8abd032e347c15482a10b1a38ec73180f910ba06442b18ad70f3a253415384511cae37a4081402595761bb400b832b0c6d008e35387571c9e000c52f8abb18962ad471c858116ce04244ec8023150229ec55b8ebd126624c473c80290c821b345568c610c2607f41858ce50026159c7668ae11ac200ac186885d0ac6009404a80c901b60e342418691031e0c4c232819511d62534013879c804b2ad455d813f09ee28ec4198165004900ae0098d611896159c672855f157a09c404c8d37156a160471c800319a600542e08de9032e08ac42e879d0ac6253415388eb08a21a5c72b818f02060c4c24d846518ee02b40ca40278abe2af455d8c4b02ca37a44c5822b09da05ba012cabb07922ad40e68373021a0bd452987930b91008e01187570d4e184c00986248047004c559401d929a23ac0ca8e5700330e1c01a40159566184c6b08133106a3182006c03102d900060158023109e003400a8ab715760f240008ab30d4e02143208ab90ffa042452f8b65065a19344988933155a0ef43bd8541152a1d242d187d7143e1eda00ac0011566003455a8ab70eaa0bf40158023109e1a9c3208ab914be11c400c89fb002a2ab45b58b5b1262150200ccab30d4e2a14043802d06c100360158023109e000455986a71576021455b83c9001a007455a8a3b004a1ddc5318565129218d4309894f055e21ac09f86f90e2a08a40138755084600cc1ca801915710096017890900022acc04284b90ef6003401d8abb156e0bcc37a801d156a0f240158023109e1a9c43580250212297c3e587c10e12))) (q (ReplayFast.packedGroup 4 0x13dc2c08e79003610942b180170006003c3a188ef0d85005e348818f062611940ca88eb129a393c3ce4015800e000c55d8ab7079220cc00e8a5f0d4e28ec31a86210dda0ef400884f70eae1f2c175821b002e28e44d980f505520a440a381d906aa0d6c2f0810b0a4a1724322896e802320cc0018a5f155a00842828a82800f001c55a800d001200145568909156a0bac55d8003156e0f2410d89e309722c8400a4009803a0bac353800314be1d5c55d8a3905262adc1e4821b063e10c42cd836b07fe03d4289805309d611f44aa8aca800f001c55a8ab704362aec1e48005155a2424175800300122ad455b821b15760f240018005155a116448482eb0d4e297c3e5832d13c621cc46184b901162c8453d85d680131b74310859b07ce1dec2ce84b90021001e0018ab50d4e00741758abb14720a4c55b89e304360f2452f87570f96001c25884b70046038c524865f07e5001e0068ab50d4e000c00e82eb157628e41498ab7000e184c2e0800513c6312c2b38ce504360f2475e82911c9e005c7668e3b14be1d5c73c827106ba007c1da835b01c6334c6b084bf08a62924443833b0132002463081b10ede1df453d81a9026a06f40b585630032191447b85c90e86014c3488355031e0a841898e630371008e00e82eb157628e414980170656) (q (ReplayFast.packedGroup 3 0x86c00e853314be1f2c32282ad05260e245b58b2b13c6230c00383fb09620062005c0050a66007415e4005800a004c559400795760f2400189e30f961642002cabb00061d5c0068a5f0d4e001c27b883314762d9c0848ab70c6a29ec54083c90c421bb42cd83bd002200144c8800906d6004c07a8423043e1dbc341845d0ce612c40ae8372800b000c0068007156e2aec4198a5f0d4e28ec31a86ed021224cc00983651562312c001800d000e2adc55d8833003a297c3538a3b0c6a1bb4672800b04e2159c0848933000a005400983650362358455e80690eae0f2431084230ede34dc6f48e391d9a2d9c5408a7b1d7a) (ReplayFast.packedGroup 2 0xaaf0002001c55a80050006004c0044003906628ec006800314be14d429c800a801b004c559400b872a11f2004cab30006001445b4007800e2aec0068aad156e0c7c005801d0012038c559400d800a14bc0098ab2800f004c55980050a6a000c29c8395156e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80410008090000000a0002000000004000000084024000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80410008090000000a0002000000004000000084024000010000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80410008090000000a0002000000004000000084024000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 74, 77, 86, 91, 122, 157, 173, 175, 204, 207, 215, 228, 234, 243] 0x80410008090000000a0002000000004000000084024000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j14.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

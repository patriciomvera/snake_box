import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x152874)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xda19426845))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19224444809) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17a2844e81d) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1a432845) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2d44a893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c66851)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc60881)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2bf)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1021842f85d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c23746d89d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de344678c7)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12781e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4e899) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x18e31461883)) (.fork (leaf 0xf21a433865) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1762744d893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba35469855)) (.fork (leaf 0x1021e42c839) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a2340e80d)) (.fork (leaf 0x1de2c45788f) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(start h 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x185703604)) (leaf 0x17a2e45a835)) (.fork (leaf 0xba1542681d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d636c658c3)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e638c698b3)) (.fork (leaf 0x17e2844f88f) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde1a433847) (leaf 0x11d88a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3b472865)) (.fork (leaf 0x13225c4a889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d432855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x79072)) (.fork (leaf 0x1d22c454889) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822e45b839)) (.fork (leaf 0xe61ac33863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14224446889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de33c6384f)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16629c51883) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca354668c5)) (.fork (leaf 0xf21a432829) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1422744d81d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc56891) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x154878)) (leaf 0x1762dc598a3)) (.fork (leaf 0xba16c2a81d) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c6a899)) (.fork (leaf 0x19626c45883) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b43584d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c4768d1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e63ac71863)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e234466891)) (.fork (leaf 0xfa1d439835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x106151) (leaf 0x87)) (.fork (leaf 0x1111a7) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe619c32863) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1c23746689d)) (.fork (leaf 0x10d18f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233c4784f)) (.fork (leaf 0xf61dc3a873) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf21a433829) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ea3646a855)) (.fork (leaf 0x102a03) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x18c7112ae)) (leaf 0x1ea2d452835)) (.fork (leaf 0xbe16c2781f) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x15e2444788b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1ac3384f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17e27c4781f) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23a472869)) (.fork (leaf 0x1b22844c889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1dc39867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x12620c09803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ca19431845) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1be35c6785f)) (.fork (leaf 0x13625449883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61ec39833) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a232463889)) (.fork (leaf 0x1d61b43582b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17a2744d81d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x18622c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c456891) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 62 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x153876)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21742d84d) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x11e23445883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x19e3346584b)) (.fork (leaf 0xe21b43582d) (leaf 0x124818))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1161ef)) (.fork (leaf 0x17a2744a81d) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca1b432825) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21d439855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x20238460881)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1021842c821) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be3446788f)) (.fork (leaf 0x1021c436869) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14227c4e821) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1c631c61883)) (.fork (leaf 0xe21a433849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xba1540e815)) (.fork (leaf 0x1de2bc5382f) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x188f0a2ac)) (leaf 0x17a2d452895)) (.fork (leaf 0x10c15d) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23646a899)) (.fork (leaf 0x15a2744680d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da344668c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd219c23827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea39452865)) (.fork (leaf 0x1422644a889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e635469893)) (.fork (leaf 0x1ea1d432855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba15429815) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2b44682d) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1722dc4c839)) (.fork (leaf 0xe619c31823) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a228448889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be33c4784f)) (.fork (leaf 0xf61cc31833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x112a23)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x122814))) (.fork (.fork (leaf 0x102145) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x20220438841) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc48831) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 61 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x15587a)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xfa1742d81d) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2444688b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21b43282d) (leaf 0x12589a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x10e1d1)) (.fork (leaf 0xea1cc2a835) (leaf 0x12c828))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5d03a)) (.fork (leaf 0x1d22a453889) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd619431843) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x12223c46889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de33c6584f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844e821) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21a432849) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea35462855)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbe16c0f81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2b7)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xfe17c2781f) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15e27c4788b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc4581300))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d88b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc5388f) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xda1a432825) (leaf 0x11a804))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x116a2b)) (.fork (leaf 0x13a2644a893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b232462889)) (.fork (leaf 0x1d61bc3582b) (leaf 0x123816))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17a2844e88d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be35c698c7)) (.fork (leaf 0x10ea1b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e22c456831) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(start h 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a6ed2a4)) (leaf 0x16e2d459893)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19226444809) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d633c668cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x13a2544681d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xda19422825) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d6394718c3)) (.fork (leaf 0x1aa2744c895) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233c48851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e470881)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1021842e851) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19e27c4780f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1a233c6384f)) (.fork (leaf 0x108a0f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844f89d) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1c631461883)) (.fork (leaf 0xd219c32829) (leaf 0xc758723e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1d638c6586b)) (.fork (leaf 0x1762744d88b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 57 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1568fc)) (leaf 0x1722d44a835)) (.fork (leaf 0xfa1742681d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x104131) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44888d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc35867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e638c59873)) (.fork (leaf 0x1be2844f81f) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xee1a433847) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea394628a5)) (.fork (leaf 0x1722644b889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2f4588ad) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1722dc54839)) (.fork (leaf 0xd619c31823) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224446889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de37c6788f)) (.fork (leaf 0x1e61dc39853) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d21a432849) (leaf 0xced96242))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17a2744d895) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2022043c841) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc56831) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1816fb2a8)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xba16c2681d) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13a2444688b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d63346584b)) (.fork (leaf 0xda1ac2682d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1da39471865)) (.fork (leaf 0x16e27c4b893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233448851)) (.fork (leaf 0xea1cc32835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5602c)) (.fork (leaf 0x1622a453889) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xce19431823) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba3546689d)) (.fork (leaf 0x11218f) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227448821) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d21a433849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021f43685d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2b3)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1de1bc35867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a472869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x18620c21803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xea1b434865) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1a625449883) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61cc31833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23bc758af)) (.fork (leaf 0x1422744a88d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235c63897)) (.fork (leaf 0x18624c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c456891) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(start h 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17def42a6)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xba16c2a84d) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13623c45883) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d6334658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4778d1)) (.fork (leaf 0x17a2744681d) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ca19422825) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ae2644b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c234466891)) (.fork (leaf 0xfa1d439865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x85)) (.fork (leaf 0x16e2bc53827) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3746d89d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de3446788f)) (.fork (leaf 0x1021c428831) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c22844f899) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c632c61883)) (.fork (leaf 0x1d21c434867) (leaf 0x120810))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17627c4d893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1b235462855)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xea1541a815)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 58 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1578fe)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xc217c2d81f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21bc3382f) (leaf 0x12681c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be27c4d81f) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2ec5783f)) (.fork (leaf 0xee1bc33827) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b22644a889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21dc39867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2ec5989b)) (.fork (leaf 0xe61ac31843) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x340580a012223846010) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61cc29833) (leaf 0x129822))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae33c63847)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x107145) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13a26c4681d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1b235c69897)) (.fork (leaf 0x12622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x184f022aa)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21742a84d) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2744688b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b633c6588b)) (.fork (leaf 0xda1942682d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd219c31847) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ae27c4b817) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d432835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x6a054)) (.fork (leaf 0x1722a452889) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe619431843) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16224447889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e61d439853) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16629451883) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21c434865) (leaf 0x121892))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1422744d88d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc568a9) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2bb)) (leaf 0x16e2cc53897)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13e23c4580f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde19c2782f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0x1021e43b859) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x19222424809)) (.fork (leaf 0x17e2c45788f) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xea1a432825) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023846f8d1)) (.fork (leaf 0x16a2744a893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x107147) (leaf 0x1de3ac678af)) (.fork (leaf 0x1422744681d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x13224444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x20230440841)) (.fork (leaf 0x10e1b1) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1528f4)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x15226444809) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de33c5786f)) (.fork (leaf 0x17a2744a88d) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1a432825) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16a2744c895) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c64851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023f470881)) (.fork (leaf 0x10f1a5) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x63e)) (leaf 0x17e2dc53837)) (.fork (leaf 0x1021842f859) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15e27c4780f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233c6388f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12789e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4e891) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1a631461883)) (.fork (leaf 0xd219c32849) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b62744d893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1aa34c62855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de2c45782f) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(finish h)⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15687c)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xfa1742a81d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744888d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d636c6588b)) (.fork (leaf 0x10316d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4781f) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xde1a433827) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1da39452865)) (.fork (leaf 0x1422644b889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1d432835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22e454889) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xd619c31843) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16224446889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19e31c4784f)) (.fork (leaf 0xee1cc29833) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c629c51883) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21e434865) (leaf 0xce595242))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13a26c4a88d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2022043f841) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1548f8)) (leaf 0x1762dc59893)) (.fork (leaf 0xfa1742d84d) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b235c6a859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d638c61863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e234466851)) (.fork (leaf 0xea1cc32855) (leaf 0xf15db256))) (.fork (.fork (leaf 0x107151) (leaf 0x4f01e)) (.fork (leaf 0x15229c52889) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822e45b8b5)) (.fork (leaf 0xce19431843) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11018f) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e32c6388f)) (.fork (leaf 0xee1d439853) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c22844e891) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21e434867) (leaf 0xca58d240))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b627c4d88b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ea3746a855)) (.fork (leaf 0x104a07) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 113 [117, 97, 49] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x18ff1862e)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c6585b)) (.fork (leaf 0x15e27c4888f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1ac3382f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1cc33837) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca19431825) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe618c29833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x110a1f)) (.fork (leaf 0x15a29451825) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b232463889)) (.fork (leaf 0x1d61bc35863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ba2744d81d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x14624c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c456831) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 63 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1538f6)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xc21742d81d) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13623445883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1b435865) (leaf 0x124898))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ca1d432825) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2744a815) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233464851)) (.fork (leaf 0xf21d439835) (leaf 0x12b826))) (.fork (.fork (leaf 0xc214426811) (leaf 0x5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x10218428821) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ba36c6685d)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be3446784f)) (.fork (leaf 0x1021c434851) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822844f899) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a632c61883)) (.fork (leaf 0xe21a433829) (leaf 0xc8589310))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1762744d81b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b235462895)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x15787e)) (leaf 0x17a2d44a835)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2744680d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a23346288d)) (.fork (leaf 0xe21bc3384f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e26c4781f) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xce18c23827) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ca31452865)) (.fork (leaf 0x1722644a889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ea1d432835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1f22e45b839)) (.fork (leaf 0x1c61cc33863) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a22c448889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61ec39863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d61b435863) (leaf 0x122894))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2744d88d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b235c698c7)) (.fork (leaf 0x20220430841) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xee19c1b827)) (.fork (leaf 0x1822c4568a9) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1558fa)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1ba1742d81d) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15a2744688b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d636c678cb)) (.fork (leaf 0xfa1b43282d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d432855) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x6704e)) (.fork (leaf 0x1622a452889) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619431823) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fa3746689d)) (.fork (leaf 0x14224447889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x19e32c4784f)) (.fork (leaf 0xea1cc29833) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14e29451883) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21a432829) (leaf 0x121812))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1422744d895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021fc3b85f) (leaf 0x130830))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2b9)) (leaf 0x1722dc53897)) (.fork (leaf 0x1be17c2781f) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023045f8b1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e636c69893)) (.fork (leaf 0x106a0b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x15222414809)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1b434865) (leaf 0xb4561234))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023846f8d9)) (.fork (leaf 0x1aa2644a893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12a824))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023fc778df)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b234464889)) (.fork (leaf 0x1d61ec35863) (leaf 0x123896))) (.fork (.fork (leaf 0x101147) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ae34c63897)) (.fork (leaf 0x110a1f) (leaf 0x106605262))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(start h 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17aeee2a4)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xc21742d855) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1922a444809) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x19e3346588b)) (.fork (leaf 0xe21b435865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10d1ef)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ca1b432845) (leaf 0x11b806))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d6394718a3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21d439865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023c470881)) (.fork (leaf 0x16e2a4538a3) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1021842e821) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de37c688cf)) (.fork (leaf 0x1021c43786d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x19631c61883)) (.fork (leaf 0x1d21a433865) (leaf 0xc758730c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62744d88b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ba3646a855)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e29c4782f) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 57 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1887092ac)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21bc3584f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xee1a433827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea39462865)) (.fork (leaf 0x1b22644b889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e6354698c3)) (.fork (leaf 0xea1942a835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2402803004003004)) (.fork (leaf 0x1622b44682d) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f22e45b899)) (.fork (leaf 0xe619c31843) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16228448889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61dc39833) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a432829) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ba2744d895) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x20220438861) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc54831) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 61 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x181efc2a8)) (leaf 0x1762dc59833)) (.fork (leaf 0x1ba1742d84d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23646b899)) (.fork (leaf 0x15a2444688b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21b43284d) (leaf 0x12581a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3d479873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea39471865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1ea1d439865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5702e)) (.fork (leaf 0x1722a453889) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1722dc5a899)) (.fork (leaf 0xe61ac32863) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ba3546685d)) (.fork (leaf 0x11518f) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de33c6588f)) (.fork (leaf 0xf61d439833) (leaf 0x128820))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844e821) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21a433829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea35462895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2b5)) (leaf 0x17e2e45b8b3)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde1ac2782f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1dc33837) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xda1a432845) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61cc29833) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1e23bc678af)) (.fork (leaf 0x17a2844e895) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3646b897)) (.fork (leaf 0x18628c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622b448831) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(start h 2 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e6f52a6)) (leaf 0x1e62d459893)) (.fork (leaf 0xfa1742d855) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19623c45883) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d636c668cb)) (.fork (leaf 0xda1ac3282d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb956b236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16e27c4c897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c234466851)) (.fork (leaf 0xfa1d439855) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x7)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xd619c32863) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c23746a8cd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3446784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c634c61883)) (.fork (leaf 0xf21a433849) (leaf 0x120890))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b627c4d893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61cc3585b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2bc4782f) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 58 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x18bf102ae)) (leaf 0x16a2944a835)) (.fork (leaf 0xfe17c2d84f) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ba36c6985b)) (.fork (leaf 0x13e2444788b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da3344684d)) (.fork (leaf 0xfe1bc35867) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xee19c23827) (leaf 0x11e88c))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1722844c889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b635c69893)) (.fork (leaf 0xf21dc33837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe61ac31823) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1be35c6789f)) (.fork (leaf 0x12e25449883) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61ec39853) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19231c62889)) (.fork (leaf 0x1d61b43584b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be3646b8c7)) (.fork (leaf 0x14622c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622b454831) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 62 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1857032aa)) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21742a81d) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44688b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1b42682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14227c4d897) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822fc5d89f)) (.fork (leaf 0xee1bc34867) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d42a835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x6b056)) (.fork (leaf 0x1722c454889) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822e45b899)) (.fork (leaf 0xe619431823) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a224447889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1de33c6388f)) (.fork (leaf 0xf61dc39833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c629451883) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a432849) (leaf 0xcd593242))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc2f83f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c4578ad) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2bd)) (leaf 0x17e2dc53897)) (.fork (leaf 0x10815f) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1a233c6588f)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21a433865) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13e2744d81b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x10f1d3)) (.fork (leaf 0x1021e434859) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2fc588af) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd219422825) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa2744a893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a233c66891)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2b452825) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61ec3584b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x15224444809) (leaf 0x107607262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xba15426845)) (.fork (leaf 0x1101b1) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(start h 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e721abc5950b010d5657e8353920a2b2a1a3cb9b068e30141b3434786d62e6a19dc69f173d0ce62be8ba0866f2354499431986320c4c0e743238922126404384c303a50c161918304837327f40dc8a02866b062c25841f183e22e5a18ec97f12f207a2188c5b30af10c3e52f8a6717590c265068308861b10541fd830b87420e8c0e742eb85d6278c184ca1103d10c1e5cb8abd0fa50c1618e81ce860716cc2da884c860304cc09a81d285ff2d642c042fd933a26840e842f992e22e6a175cb9d13be06f44f142cd87320e540e742cb873e0e740e742c986e20ddc0e942c7a066410a12ec25d1d190b1612e8e8a8587097474442c184ba3a1a15fc25d1d09089e1138da4857b089c6d142bb844e368215cc2271b3d0ace1138d9c846f08dc6cb42b1846e3652157c2371b250aa611b8d90854f08dc6c7423d847a35e2151c23d1aed0a8611e8d74853f08f46b94297847a35c2141c00b1ad109fe1308d1284f30984688427784c2343a13ac2611a1909c611f8cf084930924670426f8492337a12dc25b19a5099612d8cd08477330c132823b196909b61328cb084d72e3c17c40b3971602ca131c40d07f504ae0958b9284bb3a040008e82848b26344c88bac83db07b45cb424199d233ac058c68b01622e7211ecd6d040e35ba11bcd8b1b1a06363c6818d172d089e6cc820b1b3508963658b98823b35646ab8bdd1a59044e6a081131a85002e0058d531a82350c111800b04be09846a9811d1a06344c692800b04c208fc6a9811d1aaa34e469d8d2d1a4234441358d008447345c5ed8d18823b350c6a08cf917a233ea005c26d023a098468a825f1a0e097467b824919ce089c1128237047a0904111800b208240fc63b400b80163212111c223192509061208c9c847b08f46554237846e32ea112c2251995089e1228cd8823b098412f823f0492096c6948d2b1a2e34646898d031a0a33e467d8cf319c2334c08e823b044e32cc65a8caf19460454650411d998632f465f811d04c509b6130825f047e34f469f8d2d04ce34946898d0504d733c46748bcb19d5099e6968d1717ae3462132c265193e07ac6504265844e328a131c7271725098668482091a15097e11f825d19e908fe12f8261047e08ec1138cc5198e32fc6598cb5195e328c0858ca084c3096c66a425f8492338a12ec25d04b6091466b425d8492339212dcccd0006333a124ccdb040a3372122c225047e3322112c237044a32e211bc23d046e32a211ec241047a326a120c241048a40fc81e8c74848b002c64142418446324211fc225047632da112c237044a329a11bc23d046e326211ec23d047e40f481d8c72847f002c640423d8446323a11dc225044e3292112c237044a325a11bc237047640ec81c8c708477002c63f423784463232113c225192a089c11b9037206a31b211bc00b18f5089e1118c88844b08941139039206e31ba113c00b18f908966458223971e321a005cb8b18f100260048c270015084e0048c25001508460048c230015083e0048c21001508360048c170015001e0048bfd001500160028bbd000d082e0028bbb000d08260028bb9000d000e0028bb7000d00060008bb50005081e0008bb3000508160008bb1000507ae0008baf000507a65c88b8d1751074e5c78b8b174d07465c68b911749073e5c58b8f1745072e0058b89001107260058b870011071e0058b85001107160058b83001107060058b81001106fe47d8006837b23e400341b991e6001a0d0c8f1000d067e4678002833b2324001419b918e000a0ccc8c10005065e3d18006832b1e7c00341938f32001a0c8c797000d063e3ca800683131d94001417f8ec6000a0bec761000505ee359800682cf1ac400341618d5e001a0afc6ab000d0576351800682b71a8400341598cd6001a0abc669000d0556333800682a71994003414f8cc6001a09fc661000d04f632f80068277197400341258cb6001a090c659000d047e30880028237183400141158c16000a085c6090005042600386070009041e0038605000904060038603000903fe0038601000903f600385ff000903ee00385fd000903e600185f7000103de00185f5000103d600185f30001037600185f10001036e00185ef0001036600185ed0001035e00485eb0015035600485e90015034e00485e50015034600485e30015033e2ee8008819b170400440cb88960022064c4490011031e1888004818b0c3c00240c3861a0012060c30b000902fe184800481770c1c00240b58602001204dc2ff0009025e1668000812b0b1c0004093858a0002048c2c10011023e15f8008811b0684002408b833a0012043c19b000902160cc80048107065c00240818326001203fc191000901f60c7800480f7057c000407982ba000203bc0dd0009017e06c800480b3035c002405781aa0012027c0d3000901260688004808b033c0024043819a001201fc0cb000900ee04a80008073024c00040378122000201ac08d000100ce045800080630214002402f80fe0012016c07b000900ae03c8004805300e40004027806e0002012c0310001008e0028027000d00860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2e7a301c9ff173d18065038b9e8bff27845ce45fd80020b3a2fdc9e3173917e64ba8b9a8bef25bc5cd444d840e058a1ddc3bb17390ef61de8b9c87830f045ce420d841a11322fac205013117ce0f5803c83e707cc5cb45f18416068a2f7c20f0a9d07be0f78b9683bf077c5ca45ed83b22e52044c003011107560ea8b948bd7076c5ca41dd83ba2e522f4c2070ecd0d961b28b9a8bcf084c5bb436d86da2e6a1b1c363173517965018b9e8bc727f45cf400980122dfa2f0c877173104a60948b92824f049c5c9457b8af62e822efc7391725177610286768bb71cf45c945d98e662e4a2e1c7351725133e43c8b98854321cc5cc427790de2e6212dc0090bc1088e26484cf1755015602a8b9481cf0a840738d61023a355c6ac8d630e92350c6a38d3104b6345c1128d1881cf170c13b8d431a82088c13b8d410b86039c12d8d331a3609d42aa824104de09942bb826d195a2f0465742239a5a34c4111825a81cf345c0738d188bab3d1c2248f488ba721c45cc41d783ae2e52193c327065e073a2e6c0ef01da073a20dc41b14860ff2059c0b10165116e22d81ce825b04b45c945c9959e317456345778aee330213bc2771a95159e2b390068b8b159c80245c384ee3532120c24119d915562aa8cfc8b833f8429f8fe28b7f05cc046825286f33bcc1bc8ef48a9b08141cc854c8b7b38a442d8e2a8b773d1c5098f488b7338a44308e2a8b6f18ac49c45b5972e22a431987d88b5f1fa410f81e9000a074a2d4ce6704f239922d2ce371c522fec71545a39de6260477a45a187f22f54201459f915221ba2cdc6d510dd165e03886451725152618e854903d107d60fa8b968aff09e445088a3172e2e4c29e806f03d913f60c388a1172d12565cd8315086213f2219c2e30b4e12421e8ca0f14162eb21b4c9a306230c445d042b785be130c24a42838a6e06a42824279973209e415b88ad172d09e64578b9284e310c42198b9304cf1a6c399426187a22e8212fc17708fd08fe1e68a13173908f61b48b9a846f07ac309422789820d82089c90515ba24ea088cef307123bd2005c57f0b2e089c11b82491b1208f413c8271001608fc12f82611ad2355c6b58d1704ce044468c8d590db633aa088ccf11a0a044c68c8d171ab2355c67c8cfb02221c7c5c941139a2634046888d271a72044c6a7427184e23484141811d1a6909e6141811d04f234e46a8800b1ad5165e6d38db08aff370c6da42a39b4e36ba124c2a30afe09dc6a8824904f234ea2bfcd6704ee352c6a08d431aca35645ef8d5684ef092469b8d3504ce096e11d8d1c849308ec1388d22847709dc2bf85970492096c2bb823a8b2f0904677457f8aaa33fa2bbc57f0aee2e4c65e8645197d15fe5cd857f0aee2e4c65f8643197915fe5cb8cbf00ea32f22bbccbd00e232fa2bace73000e39d22b8cead000a3aba2b7cebb0ade3aec1968ebc8adf2e6c4848ebc886f15bc5c98f7b086e3df22b7cf7b07ba3df22b5cfd715ce3f622b3cba12006165c8004565a046084c812427fa0560024816427984e2349c13f855504be340a138c2790aca090413845658aaa34022b0cb9f0ac23a8417b8e9e8ac32e6c74f88ed1d4115760c081fb03e915665cb81ff00c207c2149ce29052638aa2aaccf9067633ea2a8cd571ab21d543a881e88a9b029404c454b9222292430e89328a93236c49d454794a6293c5d6454390ae215418e453580020c6c16c82ce8a5b2b3c62f8ac88a53241456e8acc82b32e5c3e9852302b207a2293c9dd1739148e5cb847b031e1f4a290cb9711621e2c23d4517843e0752288c03f008a093a285c07700b2093a283c57f174114065c986d509ff22a439944fd97360b240e98063068d13ee5428a8703a113c6034836289df2e4c39b815d09db1d0c0f444eb853a2e52271c10f00a62e52114c2290131138648c891f03a101ce0728b9280e301cc0388b9689bf143c22c849089bb114c24984d9898613140e944d388de11b40e744cd8a12144c5d544bd97360da41b68bc507ba2e4a254c98b132a07a2250cb9d13c6315c4f2415d97261cdc0ae8732891b020404684b68913277c5ce427d84fa074a242ca27145607a2241cadd121a2b2223fc24f178e094a23ec17106c111ee3e88b9688ef13140b8849688e312ec5f484b480e701cc3238b9a88cb1d5c3ac8bac88c701fc0e9404180822e52225c86310ba2eb2224ca23143a07a2223c867175911165008b9e88872434499436786ce2e6a220cde11bed0a0671482811c5510fe618873c887b281c61c8a00825f04bc5c9442993ce2e721eac45107a9109e5038c3b140907de5cb81f717d207c2212c37b1269108e7f5820f1fd9108622b8582883b2e4c098c2ad02610fde0f488db13cd0fd61fe8c1107f10fc678b8f2c87d33e1c1068f8887c340341f043e388ae15ea1d3c3a7202d0f861d3901487630ec45ce43dd94ea2e7a1edc90f12650f5e22883b687ab164c2c143d18b062fdc2bc43cb92ae253449a43c58d6e19da1dfc5990afd0ede5d085b306ad0ec61de8c03077d0eb657e8aca87573ef42638fbe875324cc62d8930874f4044108901287273054200438f871e2e4a1c8cb930dde1bfc39c438f8e6630f439a438d8f1607420fbc1f7172d0dee4bd897d1759059e0b381e886d723a44b64361892a300c24b4357974208ac1ab42eb85d6) (ReplayFast.packedGroup 6 0x235c54286108e77215c0f4473987fe302c1fd47379c1238720dcc1b918b22e6c31b8afd05f11cd649a8c53126d06e65cd863715fa17da0b3cb9f17261a6c2f281b902ce177a399cb9314de1cca300cb9f061207a447386008e672e4c34d86410bb11cb63c48855109d1cae0cb8193109d054e56e88e11266054c49d43f7973a0bac184868707ed1c6631187430e311ca618481e911b6181a393c5990af51c9628782828e472e744708b5709111c8616c81ce8e3f03a407581ce8e3b08dc0e8470795f20022382caf315ae2b4237dcb950bda2f8c0ef469d863a218c34e46f7846208b434f46f58d1e1d0439f46ef972a14540ba86ef035a075a377cb950a2a05d416c86e703ad1bae30e82368dd313ac30646e78356073a372c5d70bee06840ac46e188aa114c0e7446b88d62e8236dc169030e1132369cafd158d116e5ca81ff00a2076222cc45908b51b3e0ba851d05c610cc60c848e8d970b5c2fe46b7808e03ac0d385f287ab0f545d046b59742166411885068d672e742cc80a507711ac611a8233039d1abe5d08595045a15ea0c2c18508991ab62348467039d1aae5ca851d02ea1aa60ea8bed03ad1a9e0fd81ff03a51a9605683b88d472e5402881ff0bd51a8636685dc8d3f0cc419981ce8d3b0dec42e831c8d1b23a4308422f845e05a4126468b973a290c244468197321b6413b467b8522092a160cf971ee60b0233ccf4d1ebd192e7908f3c8c5f3c8479b462d9df23c3a137c26f1dc518a67668ee28aeb3b34774456f8aea15ba313ce2f1c8918967178e4a8c43153c70c461f9c0a38622e8ce051c3d0c6618c8df6852f0a5c6e945af9b72374a2d4c2971b9916066dc8dcc8aef15c43178f608ae315ac3168f4e8ad715843148f388ac315843138f228ac30afc3128f10857f0aa42d48efa855309bc2b88ee484df158413782a9057e3a5a2b0c5611d9d09be2b3826f0c4239722b3c5650c3e391a2b2c5550b0238c22aac54f0aee386a2a7c54f0ad6381a2a7c3190aca37e218cc2b30aaa378a159c2970566373a14bc2a7052e36ea01ec00f001a07ac0348319007915163f382170b5d14ae5cc88a90da221ba176c54505d90ba62e882e8847708ec32542658476351c132854f1abd0a9e11d82a70a563522211c4230acd191e21186468c7b18f432346779f763f2233acfb91f9119ce7dd8fc68ce33ee47e3466f9f3a3eb2336cf9d1f5519ae7b582c48cd33d147ad46679e863d6a332cf451eb1198e7a18f588cc33c5c797465f9dde3c1232ecef11e09196e7788f068cb30aec76c425d9ca2097232bce5304b919567138e3a8ca7389471d46519c4e38f2327cdff1c21002e0058dee8c9b002c6f6464b9a8e0a9a11dc64b0476347a325cd1b1a6509fe80d827e857b406413f42b1a036407a151d019203d039e0738dd684db039c6ea400b81ce002c6ec424984da36f2073c64b05460af415880e70492361a325c26d1b8119261368dbe84ff407413f43a7a01e0e9a2b3cfff0acd191e7fe85668b8b3fec2e246459ff21712211cfd5084518f67e984228a2f3f4428b443b9f9e145a21bcfcd08750b167bc82c485873ddc16143e99eea0fa421b8f8087d30fa47c6462f9e9618b679a86299e3e189e78686259dee16a677085718ac23b2a15dce9d05750ae674d82b8855f3a64157456f9d2a0aa22b0c2bf0ade15c474985611d4515c62b88eb08adf15bc75f425d9cc6097214fce61053d09d672f82748aeb396c13742bf8c420afc2ba8e590b5239a22bac5751ced1886721861f9c5a160670b85779c0615ae6fa85659bbe15566e582b3852e36da153cd5d04c90a5e2a7855505660a9c6bf8d5b052d15566d38da88a9f3514295cd1b1a5d09066578240858f32b4120427f858e09fc2b2902884ff09fc81842c7858e14ac2b290268a5709fc817442388463fa42b58fde8847108c7f945178a2e3f9c2b58fdc8a2f108c7f8443b88763f942b58fda8877108c7f742c5858a10dc7c242c587d23e42161c2c3086e3e0a161c3e91f1d0b0616084371efd0b061f48f8a85770aec16085611d550b062b88eb8857715bc76342b985720aec2b08ea8857715c475b42b98ade3b12157c2af0572158475342b98ae23ad2157c56f1d850aa615482af0ac23a92157c5711d650aa62b78ec084bb097415485a91ce10aa62ba8e7e853f0b1414f85a91cdd0a7e2ba8e7c84eb0b0c13a85a91cd909d62ba8e7a84df0b0413785a91cd509be2ba8e7884db09b415d80e71b060aba136cda71b59099613282b905520a7c6c042659b4e36aa120c2750aaa0904137826504da15da1eec3dd172610ec5cd8a71173d08a610280bd0451026610280a1013113265cc88a90b35058e103845502d6058a210cba10b26108223ecb9500a2145a1e2c4c508f90b3e00082d908a60b3a1beca6514e229bc039840080d7019c5cb806900d62e6c57e87d0841f08141e241db9ab21d246ab41a38a56083c264837d0a9d05c610584c5030207ec0b881a283b32e540ec8be103b515f65d08581182a15f20dcc1b9173d037e10480de8c371f4c5cb46198fb22e5a30bc581174115e62bc8ba08b07160c5d04615800e22fa309c7d7172d0ee61dc8b9c8c230004468421184222dba307c00511fd175e4b68b9a8427084c2eb460d90ea2e62305c8711731182610486b48c0f27945ce4605940a))) (q (ReplayFast.packedGroup 6 0x3bcc1c188978b462e6a449cef3181e3bd21c3c383070e2eaa448c981070e2e6a33cc679058122364d88b9e9117017c12748899732226c440860c910f291451e4853973209dc61f85e0900b2134623884a830713140c184b48d871b0c33e880510a50cb619689091735220e26c887f849a015c12948799c2a16f470e8e3290ef169c056825690eb3f0c21d455d8aba2e5a439c0430d4d21c602681ff03c121be5328b9e84fb09ec13e486d95ea2bec1e84867974216cc115857c90c71ef40c8816690b326ac4d781d090a726bc34c85dc908b13f42bf48439c5238ac2dc886b175921061ce82d706261eb2111c1370272088c18045a59c72169470a8e1c907f08ec3c181e8907b038407181ce90773d9c7da82c3106f1ffc7d34821972a06ac410410d821a0414126483397fe0ef2418c68503d120be36c86d703a120b605680b10d1504a60938bd3025120ae33f88d903a1118e0ee802f08c520a64518846904b05a45ca4823910a1a243894821972a145441047c38f86000c0e946818d022e62410c05303ad207e031812e89471134251849683eb2e5c0f98bc303e920760b4881b8532093240cc8eb096120561c28baa8e830ab40f6468191421a02021c12b0086049a2f6cb9b0b463bf210bcddb1bba085c10f81d289db1d04276408383ae020c2f64085849a02141284597826e04e45d540c7818e074a1f1cba10b260f8a03ac0750b2e2e6a407c4c305be123a3eec05f009e092a35acba10fba11bc35a84d28fbb2e842cc86170b0608b416546b585961ad217bc8ed05ee2e6a3dcc59907711d1e5cb818103f607ca03fc4b1097601fc3a34779844a133a2ffcb9d0f7217fa3a5c6bb099d092625c8dc9172e2e546da8203049237446f242c7858e1de2335c2c70e9517063ee866a858317043ee82c0886f0b1c21b43e98fba0fa2324c4b90c9115be3b8856e855f1dc41574565897209042b28e4a85731dc415c46598ee21962406c4b904910a5e12084b9052d039e25c80e68ac309043b884b90ac23cda154c4b90ee20904154426f848212e43b8826e8c4312e412086208aab12e412085548ad709043b884b90ad50afe12084b90ee20afc78745a9848212e42d44567897209042b3480b848212e42b28e44863312e41208318856712e412082b2854f12e412082a6823b12e4120811c8a9f12e4120854f1c3d193e005864e8c7b0b1c31e4423858e108a323c2c70c8d145e163851688770b1c21d466f8b8219ba336c5c10cd90b0e3ee82c2858b1f747b682c4900f17047cc47ff8b823e6a3fec6c10d8a07423fdca5b0bcd0b9647182e5173914ae5cc852b115207443668276805f075c01781dc8b3f167c5cc47f983a6136416f84928fef1ae411b47f58d721baa3f9cb9301fe18cc27745fb8bfe314c2fd47f18a66061c0f647ef9726039409647ed972a014c14c86aa8fd738a41488e2a8fcb0c6c19081ce87632e7420883b08fc735643a48d568d7f345c35f8d1886eb2e5c454861886e70dcc1ba8baa8fc3299451e47df85920bcc1b640af815a02bc24447998f322e7a132c5a704c91f6e1bc8ee70fb33b2476847b39dfa3bfc1bc8ec90c511dde1d3864507c21f6a326c8491892211a136c901120e0742005c4b90c9a09b46e3874d0fb2002a136c26d00151d361018db28b833e4c2358f94858f17045cd8fe30e9a1eca120c2410c560b1a3b8c7710eee2e723eecf7114ba3dba3edd02104fd1f6612480e68e531ca45ce47d78a6214123eac31d09520d1a3e9cb95008e143c3e8c17503ad1f1e5cb87890fce184a3e1cab9156e07a22a0c5410a662b2a3dfc411080906860df81a10c051766034813a8b872d9c2c1413b808e17ca08ac13b02aa170a085c115021617623dec5df024a17623dccc3508511ede5c987410d1e177a02ec04100ba17ca3dac5330a091e5656e8794841f1a5410747b395fa2e5a3d8cae712691ebe16d87ac8baf2e6c57e86410bad1eb617a85fc8f57012c2f9438f97261a6c1c74759863a1d640f447a9863a07a446e893a8f4f0dfc0e947a58b6616123d1c3ab1f8509960568784847738a44328e2a823b08ec08e82648f433b4477342039bb6080c6ee479f972a074c353804d0df51dbe3b78b9e8f3b2e6c4bf81b8897335f40bb8d7a887b10f45cf44b5896a301425c479b97362e5c3208b9f14de1b943ccca110d2217923cbcfa31f610b9e5ce88e317160b9a3cacae70f022e523c9ce011c111e465cb87890c260654428478f972e1e2442781950c251e3602386fa8f0b05d412647839c5221a471544859e8e12147a4415182a2074a3c0c175092d06464268191108d1dfe2a08b968bef0cac19281ce85f32e6c2fb8c5905f11df66ed87e71bb91de67d783ab0ce23ed47e1874a8eef3a3c1728e908c0318045cf477385b6073a3b8ce8f11c63a423b7c6930bca05ec426474589821d123b4c8530ed11dae47081128a5313ec294476990b22eb23b3cf3f1ea91d967aa8f6682b303fc07d813d02b11d8e2188b928ec301b435b475f827e04842e146018c021d7618485e48bf32e6c18e81e911ce17e2300cb9f18761a4c300475b88220fea3acc8dd126d06e60dc8b9a8eaf3ed47e14753886216823a7c23f03a51d367f085411fc51d2e31e843b074e191415183e105791d1e11181d28e8b12fc5d54157827a055c2e1473d91d2) (q (ReplayFast.packedGroup 6 0x27844f78b9b120a29545d084f309d213e427a853f02ea16544ef806b0936238456e8153126627c431581d903ae14cc24f829d172e098445083970f8e133c18486e30c0d01ae5d084f309d213e427a81750b2a126c4f8849f00d6098430b829d045a27cc0eb406b974213cc27b84f909ea14cc24f8b9704c2185c450822d0616133c3a5804b044a1ff45c9806b0be527ce025830a80d71e2c03549f1902e127c2be49ef89e613a427b84f909ea1f5a02dc05b0be527ae5d0858317f215ea4f3cb9308620fe2201c3fb17b2100a4f0c4e909e613e427a84f713c21f5c5cd473b90aa1cea4f2c16b089900f602580ef0079278e025858e93c3246406e8ba109e613a45cf88e901ee277e0ba85950921175e53785d693bb17341fc49db948a1b243f042bf8d9221ea154c9bb07362644154862d138a0afa3bbc9c30c8e1dda4ecc2811c29275e4518276800f001c5d549d39c6a380430f49d18e1a24ca4e7c289175527365cb864115fa186a312c62504e9272e28e81d6939305d426b49c59dba224c76f49c3a0121dfc805439b9e120e6c7848b9f13463c2a1cdcb9d07363c2a2d2ce230b4926fe0c6877f09691c6e38b8c2b0e351d8e11286bb0ec60fd2148c291051a074a0c2c16b030926f65ce88db131926ee6f888171be526e65d08593072e15ea40bc817173126de5d085cf072e0f8a4c5cef313163bd24c1ca55130526d620a8998936720dc7da491d922e24740e846e7835a1b9a4d8c6270add26b61718593093126a64c88b95042e050432149a78b2a094a4d2c4570b2a1e024cfc43101ca0ff24ccc43101ca10024cbcb9f088a31943014995874a0fe24c9c991172635043f182b2854f0a9c4c8cd17044a34624c7c7f31dd526365ce8a550d12149a3c0c50f0f01262620880e507fd261e486891303a12616164828706e50a9e153811d0fc6350a4c1c61d127120ae5ce85ff105612820d8c1af03620c2a453c1ad03560c2a204c409114d00ae5ca804d005607524bbc1d305c20c8a363c6c70dd523ee13a8e331c910fa60b5849080b30ee402c83c085771ffc1f484b90ee209042b88f6484eb1ffc13a429f8ffe0aea12ec7ff0ca2388c12e8e370cb2393432f829f07e21fcc3318eeb11963c043388f1511f619aa2b7c7ff0add25d63ff829e8caf1ffc32b49738ffe0972154c7ff055109be3ff826e857f1ffc15f448f8b4e05d42478c19092125c635e8a491479163e07780670be516262c4858f11f925be2c7821292db1aec442887a92cf2a1c3fa496182e6131424b495d8b763cca3c9ce370b4a16f43c944d78b4e093226ac4d509ae074a4abcae7152a11ac248478f8f2230ec3c74955972e190445485228f87135c3e147338e6622c45c949538b22084a4a8cef31dea04443d3494b81fe041c39442eb85d62e724a4c00503d11f0e26a87c2928f029c0874831810e1262175c83105d5233e5ce8a0d119d25165cd836d178a08f24a1cef309523bd20dccb9b0a7a01bc1b1415982b206e2496c87f0b7e074a19ac53d06691ffe72b829d1ca9039e3ff80e712563742073c0e71bd124ae6ed8ddd1b922fcc6e349298d8a1baa493c5cf124b0e5c3ad408f849a023c12749238d36218a48ac69b0f79242e2058baa85e30bc42fe43358b660cd2484cba105961c9a480c1ad01c51b3636686d103a123fe5cd806f08620d8a47ec20103fa2eaa460c67f0bb9037e5cf85e318c2180a027c04f00be230406f48fb9e523f0c47ccf3f1f6a3d54471883691ef36d42d78b951bca379c1018dc70b0123d645186bb0bbd237e45e8f511ea616ec799862e80eb29a41ee83fc80e301d40388b9285ef0bdc5cf48d1815a0932467c8df0bfd229e2098baa871f2e4c537838e8d7f38a41468e2a8cab228c13b46518caa19447148e2b1c422fec70a466f844a182a336cb931a821afc08e45c18b8219ba162c2c50cdd0abe162866c84eb09d415747ff81ce37aa337c7ff0cdd220e3ff8fa88aef0fa47a68f6485770b043b88241097215da15cc2b90ee20aec76d480785723b5a3f9c2b91da90fa61f4880685873da4161477f96ce2e7a29fc53f17362c0c3bf429d853a2e523d7c4fb11a111e600a88ce81ef03dc453447588ea11e44414395864a0e543d746a5973a169c352474b973222a43a545d981fa1fca071c0e30bb11fc60d787f091e7114c3d7473d921a1cf236dc1a50db518664898618918f019c463484188ce21022fdc5fb173916be32485ae91e3248c49081d091df238456e893291db2e84269857a91d701b41b148e58c4624e2213c427173d238e7b382c291a7190423d48d183a21e2c40187f4919f1ab43d647f78a3212fc24c47f58eea17a230cc6390fe9179e31c87f682ab2d542f3412582aa049430c445d88ba117c0e748cd88621012096cb93025a2f0c09748cb8b8219b2464cb991142248c45d48c781c6069c09d48c5913222ac5d5464385660c6422082031b8d0f4e1e98b9f0b762e7203ac0750c862e5a461ca451739230601f804504a122fe7a888bd900e3d8c1f448bb917209da02fc05900ee0942027c04f00be094245cc813102207421e9cf4707a63d220a0cd591aae05043f18b92916f13b439f488b809e222a45ac8a3172513ae5cc84eb115f0a84627860a915b1a6c5cf47659e7e1d9416148ab9de6224477a48a789f6236430848999dea) (ReplayFast.packedGroup 6 0x3caa27cc4f51e51039e07384f892eb393c4ba44f79bce13da32ac65517312a8e5518b9894ff29fc5cc4a8995062e62503ca071731278611289e089c70a7427149f3956e2e624a5ca891731166e2cd8b9892432a245cc462d8c5a2e62346c99d0d191d8e364876289e713cc5ca45d78bae2e6a47ac1091295232647a8b9281ef248446440dd81ba03da23cc01108f1244622781a90a1e1ed228fcabb1731061622f81848427171c10944138a3e104a363c80313e513a62748b9c88a72444363439588a60e523f8c7f1172d09ae17b826a95ef013409a81ff00c202224c4c39713112bc652187e094072e4c2cb8a0317552bbe4c38aca95db08c4050824c95d70a643c24ae9872e104439c48b581ca22d430648298d3620a22fec5950af50bbe17785fc95cb0c0409544178642105a114c0a5045109461288fc295c7228c3de4adf81da027605c809c8e47069c0d281ce8adf1c8c2b74adb852a21fa4dac315082a26d44f1cc15133d105e0d389e284a309447de4393882e0e4c4ed4ad99c661892552c397154917667988f3a8acb2e4c07f85d884c70e5c13142758aca09d256ac93918ba24c2569c5ab09312b362ca845d0af526465348a0089df2e4c276899109dd2b1605087858b2a1e120aaca5515c20552560c45d13bd2afe5088606912b11042e84155912a0552405ca450d7a202a2f5c1dd177e17aa124c24909ed23de47b84f6957b1784620860a8dc73bfc3714abb8d76228c5444ab984f2178255bc6bb0c592ad64508852858f20dc16344b98e8a12e2558c45117412aa62de8e32954b1034200489f8fca1eaa25cc4b9093116366ac81471aad126624c8be309250a9644f860c8427146c2c68419054a084a551c8010ca92a8644287fd0c1519563668654940f1b2454441499aae052450348c19182074254fc20b12a1189e313856e953b15441374185834a061254dc2ad024d29d648d8a768b37228c2cd4a5991063ed2313c5db0c4d0e6e6968db514ea1104002839a8e27117429a413f827e1c4a449cdb5172a2e5c6e4820314b117b637188930bd92a4e7738a60952329dc5658ae714e52a3e54780e511692a3e112827693a7274c1408e32951b089413b49cb922622e2336cb9500a6272a071c66d054e038c696428d851a17c2545ce4d12e913567de84d51f7d2a2640088850c19104e2e3841312a52a0e45c88a310a52a06356886683b3114426c81d8934f05d44d34a7f914222e44294a7d924228ec4644a7b89f62b3a53ccde509ed29de5658c69158d29d66968db5172a1104160877d0aa129ce22889de94e315146ee4a638a3a0762530cefd0dc529662c0844094af08b411881ce94a701540298932949f3c9479d47c794aa1f1a272c2310bed083e409820e84a313947df424f849e2f841284a4d8882382a2edc4410c3d171634785da87c317141f04a4b9da63b9a523cf3b147f3bf43718f2494673bcc1bf8ef48ed71dac3714a2b9352001441f4a299bb6377410b82090f6d274e70589d2944f205c512cb99143f22844294a1b800a1542504c8371fee282250bc2751c1639244e9ce1510f238744e94a159e7622fa509ce4904e928362208e0b1c39027604e85f4941734b45c98d410fc61882504cfb51f8610ec3bb4a0782962eaa4a9c29b12a528162ca81750a3a117424845678ace15ba3abc51d13bd139e33888370eae19aa272c4e509ce074a3e3c31d0f8d183e3118934846f2e6c18485f903d20c7462c88db0c1d054636681d10c7608da0a6c14d02a1280e155812a830b08cc0c24a019486243c51e49ff86160fe2316c8a90b3e312c150426f84de0aa431689fd86f23b224fdc6290c5927e62168b92825304a45c949f7972629bc34d85de93eb05b4226406b80d62e524f8c3dd14d2168238bc81313e104fe09f871693e71e2c4b349f18d3223024f7c29d099d279e18486850941278635d86c913cd276e52e8a4507f91a3646c868c89d31a2427449c38c5626ee52a88e11265233e0b785f08fd32b744828ad28f6736d4160476b9dbe2e6c7698ee70f6510fe4cd843e8cff295418e876a841f19fc10747e7919e0baa244c8d909111ede3f387e903d1176e083810109da176c61887b6935338a41488e2a8bb313b42ec8633132330e42ed480b91e229a451e47ff82d21132393cba1072e1c9a3e3c7350c46152202dc04100b51dc6137862c8c8b18ec375464398c2149a035c06b1731161e5d085870b5a160a2b8c64507c112e62c3858d17550e6e4dd89a8858326ec4c8864285770e6c4dd899105750a7e1cd899113760a7a120c39b132226ec3ff82c10ee2090425c85711ebd09761cd89c304b90b1e4e182c68cd7270c335462d873618b22b2c99113761592330c39b0cc10fc61cd83f0852f264414b4561873626444dd87ff0ac109be4c889bb04dd18864c889bb0c4115564c889bb0aa915ae1cd89bb13221ffc2b545a9932216a22b3c9911376159a391c9911376202a18cc99113760c62159c991056504764c8811c888326ec220454f937626442a7464f9376193a005c9bb001637fc70943a793860e9a1f0c9c307c11b8e1cd8f1289f326ec6fe44f7937637ea27ac39b1e2913ce14a81fd03b913a652a8722887f246c4ed41d982ea165424d4153887e177a035cba100d60e9427984e909ea2e840ba859504c2127c24d406b973e)))) (q (q (ReplayFast.packedGroup 6 0xc8a5dcc7eb042d0dae532836a976f3d4c45e48d1853223425dacb970d4e074c0c081f49767143c1f4487d973221f444d860c8c9b228c3264bb1852a094a26fc17509bd2e465c88ba09607301c1b243db95ba0f6a02fc0ab00be0f0a419cb9d10660eea034ce091c461e4a01dcb93039e17340348042806f00dc01d83f883bb2b9c0ee4aa989c205422cec59d1605153e15386491ba229e4705854f155209d25d7cfc30eef10ec3bb4b2188222c825d4cba10b2a11442bd439b94aa0e6a346c26d0d1923964bf88e4965315545944a9b972602f454d45eb8bd62e525d3c0a110352d0622784d90f01217e42f869c8bdf3b245a04385870a17ba4ecc80104ed0b2e00682cb014a17d210bc21717291cbe19d872f024d075e5ca829d02ea075a3e8c7d117291f4e5ca82990fa5274e37084708c4b2e4c26c874500c20aac0a1812a88830ca43b14275854e19246e88a790b0211044e98e010aaa09d44ec8624974b006400d801d092903764c380dd03a12e8e37385150a091d765cf81910eb92e462d98338971f13645c6c2f309752e2e0b984c509252bc64818af088ff11fc027481b82ea206a17dc5cf05f51e9e1c487a6906320c42484b89839e295c41e809c95732e4c0378ab902552d9e1b380b506c51096482842496370bd452b47c584f21f124c2cb67173d19ee053867a92130c2c4ee416794d2059a40ac22b1c290dde1f8866286e30dc41bb89848f7b295c484472b856a096a0b3c7bd02cd0a4e7148e2b052626a414483811029065e0cb88510e5528ce38f83fa930b0a3c4c242bd8d0e0af2088ca61163628cc08889a913612e1e52b85fc970b22e4414404f84fa013c0e94b83885608325c0c06506cd2dfe2e68400948f22f45238f5085d30ba41734087810e092a5becab9024d2c0e147824a87ef0fdc1848b028f8b06343e281ec851f0a3c14581d296f708b436d4b79830207e23a9c849189e212a04cc23101310bee194875285d30ba417d4b7791e228f2267c817099d013e053804e96eb064c0cb884884cf228c13349f5835e08b40c389f48177026c05d836496e7060426284b488ff09ec23f49dd8862277223fc17308fd2dc6037843111fe26041b74b6f8c1631042f04b6d910a1b2430549679c6625d24a4c86512920a4241ccb570eea20e44b34b6b82e2074a4e8ca5513a12b1e2358ac696d3047428f8d4296231fcc5884b6381fa1dec15e4b6195ba241456847158c461d0c38a48238d8a208a5aec87f03a52d6e35d892082172a1c27d8b931146042a5acc89b109d1e7e00d879e931b31844c6479f803200743cf4b559e0213d2505cd2d1726350450587e3169f26c42de856e8c4315bc31085bd13612d2647089de968f23844994b4591c224f254aca9512652d0e51c827696832e6c76e85a313f52cfe3c185f18fd6275a10ac285042a17c259ec7fd12412cee205842d07fd2ce64a8820912852cde52a861d07512cd62c0811d0c32350a599c9050f8d175e47485d68bff17fc17548db97363b7c1bc8a928d230b3434848b391420afa004ca6716ca22cc00447ad864a1eb22ffc8db0bfd1f4614c87d096632e4c6a18146965f01340ea42b1907e000c4d4427f856209fa596c90f159520be3c5882e888b179462c8444857f221415f4b2b8daa26423c3cb99110a1b2458b472d91422004396406b972a01ac22b850f13bd14865cb8b930c821ccc29086cc80d701ac3c3414982923562594c5bd0c490576320815c964f18fc4944b2581ca1cca2b2c0fd0ac90b0e7a882c2964708ec2a84b2181ca233258fc8071dd52c767a982c2953f2a7c4a1472d8f122154396496d97360c742fc863705f116462c8896c90a330ec4284abf8d0a2afa0a3ce151c02371c6da8d2d054e16040a38b9693d335642328d5687371a1450889e8828f0e6c30f814696373b7c5cd8ed316123b9c764837914c12c6604181d2857b200439d883485470a8c15e4b179732200445084ce8e5b214461d872c90f321e450940ef81de0ff2085cb930d3629bc08581509047295430e8822877f1c9c60f83be94e3307c2bd4147936208ec3f58a711ab2355c2a88147000a26a258aca850d1905660ac8b96962704742c04b119dd62c3e78084f894f73cc431748b7872e1a46206840286230c2c18845459bb637743be82171a861514002864114de1a4435d88a9116d0efe1cb83be92e72e5c270895b12e525b62c585968f0f2e7c5cc853f14f51db654388110eda1e1c2f44437900225b21c7cb930c8222c41c743e19f4a3ec47e2843b08460ac413f83e1086e0eac7e04b0d9d922c2246fc64b11bd274e7008e090ba2274a585cf411ea9086e6ed821b1bb92c262ba8a610dc6168c76f8628960f11442ca88668daf1b5c578456f9c0215544d889d90add287e4008a1e8e0f2d943834a7b95ba2b2c489871714f52c162cc8866960730dc3034b018b5a162c2be4985930a0a141b94aff8eea259c4298839907220d238bc6c10e2d273e7148e2b0526273a55dc4510ead29c66da8b95136215bc3c189d794e2376a4b9c78b08f51f0e7de87c31f7d1ede6ed87b71bb91eb61d087ac8d7307a41848608872729141c94657844a205c4eb45c58b8a2e4a322c9070d72191215cc657057119864b982b88cb3195c32c43a792e61962158c3a705610a8e1d382a289eb13d43304ab789ea) (q (ReplayFast.packedGroup 6 0xa9c6968ba1172a09243788b99144e167c6098825023a350407284311832305a2c8c24d0b22043a22ec45d172a2b9c3ca87d1158203046e38c0c98332e842ca88d1173a2cac5cf4c17880216540864c138492073c000861911712b1609a804d021d217e1248ac511ee04746a08431054e34b45d086f1001a003c1958b210b422e7442f8b9e958b289c47b82a71a5a2e845ca829d158a2642608c2e51265303e32088b1180502d647f80b506cd30366e8821714f1267e20a8315133d30265cd843117d1251e099894697af295c40e49c380d22a2a221cadd11ae110a297c9c30be51496292852f17550d2e172834a8bd320442f447b38f66187a014c881111e2eb2012c029004913f60c684fd08f5234e5eb86d08d67234c7a3439f973a0e7c3594b7b88d22dea146c1fb02de0a32603c411146519762ca84510c2d196e32d865d138a3baa590c5f716412e163c58b84902b38dc40a8e20980b10c407289fe8b030a9c2c046f597362e5c32088b10dea1b925f7c39717dd300e34d8a6f0e7d2ffe172860697fb0c0c130497d910a1a245ab89728d3b205c51244478b8e172c5d541c192fa25ec0e084470d392fee007801714ad08ee11d87830c1d285e0a48519078927fe2fb876113fd17e65cd89050bf11b1e45086c7159904a603784310251252e364894a8f532e643d48249142e224c08e8d431146205c42947a99142205c42942738efe09ca307c31d0c1e1ea25eec39707a91d065cb818b0e8116de5ee85b6910f1a7c2d048739336221a0f1c1e310e52fe66e88a7897eb1f9420a8a3297e738fc5454bf188d611845644a17845638fc50b4769914a1da25f7c5f7177d2cbe0108023003a164c5b6421f843e2cba110c22117292fb65ce899b08512fae5cc88a30c192ace57e891b15952abe7108e3695272abc5598bac930b1634515468397363b742d18a92804b00941b1445b88b628aa13acdc9172e2e546da8274879313b41e441f980ca07fc0fc43c9910a1a0a003cf471e920f24003898497d32e6c17a81b884e70634139882882cf2e4c451869b02cd2f9e451869b03212f96031836486230c445d04be39e8e0f247a44b8197360b2429e8b810cd527965cd8edf12a2197a469c9851e9109d61018274866f295419b471b91a62e5a231c46313c91a0e341871a83e32e5c0ff81f097c307ec37d42ef85aa0bba5efc77f0c2d23264d185fc915b187447744d197260f7445688c88997118418b44bd9736074c3d382f30979088e11184cb09a2165a136c1d104da2c9a5eecc55126919de33b83e0975f2da444949179f6a19cc5d7436b922e0daa0b6c16d002e295c2ca887e97b72e4c53782669177228445d446d94ae11b41304bc988a21d1424b4b8797261a6c53488a30daa177a1b5c36b17351cee3c588a10e76213a5b7cb9f11ce037a222c445173d2d1e2ea80030da12c560c081d2862f145418b87d68fd32bf405cc4fb0fd1027e04f80b90be91166199833108b21a7a1e2c3c505c111660c3845894f70c7c5d148c78666231a22cc1cf08b22792510ca43168d1f7e5d0859308a22e420c1c5b308a2060a335c7df03a519a67928f410cd2232c3388a210cd522f645e8a7b1ea50ba62e78329164109ae04982e904d529c648c8b148a0f2e84538850696db1144170c1d309b20b82225c18d0316211a108c44b04210d2e315834b12712d261728b4896430e5c5904b63855a01bc0fc4b3d979224ea132c29904c9017602e81ce8f6b06a43da42c185822e52594c96118022e2a2fec5fd174127663b08b969073039c4068db482172a140854803900620e24d0c8a313b1202e59482748bff2e7452a85fe87ef0fdc5ce46d793421b5a2a7c99b101500ee01d8b9286330c642a74ab5956a2e62088c11117352c165c38ba0959b2cf45cc4991959a2e824b9c10916c522d64ac897290bf266c4c842cb844a22d20e0c1c110bd065e11882ca8327064c0cb4af193362bc2133c26717252c065b68b9893eb11a44fa43bf877e2e8255fcabf173922ce40088b2886f228c21b4a1f943e2e62428cb0117410c4e5828ba0859f0c4c167484f90a2213a397c2790e5d22be4578b988ec30cac3b0494990d22522480cb6f17310cbe1978900960f2c1c5d047ad88ce1eb238bc9a10e2d1b463688f46858f3e7c163402d86da00b41b1443382ea147421946a98d522e525ecc8170b5615ea5e6cbcd17392f5e10585d496972d2c5a88bac8f671ecc5ca47279742295c39344df8b4e0b6c26f4bd385ca126201dc4310075249e34f892697a3115c392474f881e101c47e42e185c2126213dc27b02e11b467a483d30e9d13fe5c986390da213fa5e7c119021d2f3616b83b883e301940f84bcb972610c403780428dd71b14375861d0795028e5ce841101460ee2169c2d305e12f266158936978f244c4944bc583d212a43074b2b93362caa5adcb5b17312dfe2188b7e8fa32e5414c81750fa22fb40ea4bc38f8a07be5f681ee978308943648400977f10444cc4b03973614f40378b0303710b3e17a82ce977b0bcc19a4bbb85920dc4055824e971b3d0433488cb0ce218f413f8571087628867e18fb5106e238c2ec8f5694332b745644985943228845d64579930a15e2591c621164626c22b0c30104462e32120c5610cf209042dd8f1c971f2e3c0e942d185a20bc2191c1d305be) (ReplayFast.packedGroup 6 0xd4a610cb95039e1b9c3e947db95ce143c56441db938634b40ed44f9961e1f6c27c4281850223ea082cf3f0cca3d5446588e30209307e7008b58983b16c42d68baa983716ec7998f3a92ef25844bb47b9815a1ee260cc98711dd305e0ff80650111304e5528e0100d1303e2d5850689cb3b4445d43f997420fe435784e50bf930365d08a57077d302e34f88da98131a7c48846a58d4a2e72600ca5d07f92f5e524866097873b4c2ba49df8a1e277a33bc8831f6a19da259c4b3183e12da046c8a31229021e04680869767187c2ed814113ad212e010802317360c542188b8085e3073c16682f0900b213440289171095076e5c98d4103b62eca4a8c51508b9225e4a888968e9f2d5409884f4854b1aec44082a4878f2e7447e874f078e0ef24e2c2a71b69270e6e389c2847b2c3c27c8131938a3b9a070c23d18160d9205ecb93017a01bc18080e102612ece6da85ae8f8b21343e2875292b32e6c00b80150bee3022495c959129e24ea27bc81704f209da153c2a714f213dc495858095c72e7c34d8ae2864711dc19141ed83da2e5a5d7c5db15b12e9e5c9810f0d761d240a94b91870e2cf25b4c9b1042e176a5acc89511f620e45a7c28114051a9620886a4964f2e4c6a087e30b512b3e53c874d023914de2ed874d0c3d06fe29f8537159d06f60de81bf126d13c654581b4864f2e6c19384f1039d14e62d9822b0a712b8e5cf8a6f01bd2ade2c085da8d0f2e6c5328686940738542ed48479142211a205c40b140526b624b8c010925031e4d68831018d1a3634681d0823b047453c84f712562c4a509cb131499270e58c8dd109ee36d4589498d89d22e724bac5af1b6913a64708b57131a13a24a5c9391a85241e32789c28f5717443638651154a2d3a297c7ab0a5d0a5e58c829689f33c0c27c49039e062ada27acf0309e9201e7808ab68cb7201c32d48f7900e3bb23f9c7f30cb522ee3f98eec912738d44ba48399c6a284a419ce211c71202e41c8e0c8e7720e4707400b9072002a073c0e71c191b1e0738e0e8ba3039c00542c18582174230fc2c10c3d16be1608e0a854f0a9c2d74649854e192208ec11d0b5d175e41985d682cf059c5cf42bf90020afa22cc1a908b119ae3358b9a8bcf0f742f341e58d8e2e620f1c1e503c51bc645d8b9888db11b45d046d790121cea18cc3191015144648186d6835f243c2884165835e0592117c1ab045d13f60c384fc825304a45c946a192962e6232ec65d1741134621884d082c706940b1422981da08a20a9c1531725182634986088d2b0044378426b8d2a204c350416d801e05b204dc09b04d51f864838b268f2729a442c8a3c8cc3240c3f045559c7e20e470a855516d2198447b8792886f092441c8ae3086e224a502c8390492281471f866115162ebc57149c38ca2270a5a7ca8b0cc1270e4e186608f271e4c5454103981e1bf40814b19823a192221bc11d086e350a571ce0f1c161692560c4610f692a9670a85bd155d2a6e09980a9021d28160058e0f0ca11e4e7078e210f2527f6180810e933f0ff4138c271173d25b65cc893991462d6a2aace150016194c32885bd1c0238320b1c18702c50e662aa8b4e858f3e7c33288cb0eca0b1a114c39904511ffe5c984310ffd065e0098196922f2e5c13c818d1785242e18a8aa491b7143c373850491a3105418f83fc8e4b1c945ca48c3815a166442fc22d1039209618f830c8fff2e4c0378a9a8f6f1afc5a34741802a003452b8ba68a230cb44828bbf173511be2e3840f07fd057e44585110259056e0ad815f10990c16030841c80d7115c5ca806b17660c145d1444d818212420f7cb930d9a2b8a0bccb970a7a062c3a082ad00de07ba0b2c16502f211bc22642dd972a0b7428a8b188d0f2e6c481896c8c131a1c42b8a110c1117b646d85ed14c10e6e17e839a8dc702b426b462997421654228822b1721161648d888d072e230c51e45398b32173c23085848873298437189c50c51096e21c853904b51d065cb806f0a7a1d0219ac2f506691bc600a86f08e1f08c452b86f185b22812301ca5511c9179e34d86028baf0ef41dd8a5d05ca24e21bdc1c116b20dea2c8cb991172166a22ec31f0b9e1412117c46f0ffd08861d2857a83db07bc0f6420f814a073a0dacedf1736196c32f89fd0fe506ce16f81d2820b20dc48b40e39b6a038c4428b9881c723dc1538d2d04921bc438080e31736303c5cf410397362aa427085d681c723dc1538d2d1742092438786f1023a350411083a5182a2e7c071899f14d203dc51e40e3974208841cb8b9d173e0e8c60a83a511ee04746a08431053a20341538d2d0e1e1c345ca8249173203943848b2b0c32165407181050206029c1fe832d065617dc477820708ba0cdc10781d081c70e841538d2d045e2e7c1d2839711ea2e741538d2d0ec20cac0718dc71ba2165453c8ddb0f6e06cc0da8abf049a15cc5a4422f97ae0c2a110c8f7023a3504218829d101a0a9c6968ba1172a09245cc80e510be172c2e38a27044202842ca881a844308bc02387610656038c6e38dd114f2376c6ee821b036608842c882a71a5a04140568401173a2cac5cf4591849a16442c5890a845f0a7440688f7054e34b438786f10e1a2e845ca82491732167c5138c13104a2b0419683150bce165411788d110fe040c5ce88ef08ba0cdc45c4ac191ee))) (q (q (ReplayFast.packedGroup 6 0x4f4090893089cf238c7fb84e68a8324fc4a68a76811b02345c944338a661184219441b865a106a286c801059513a619d88048237046c43d4433835225420d8c451036210ca22ec0710a7e1f3c0f644338a66143422e43c98c0623543fe43c1882e0c2a1c9c2e5172109766158758847b37445674201820e0f220e1c3290b9e2f4201bc801006d05565c985cd0ffe073a01bcba10386173c01b8885120a055456e860b15921b1436084fa82ab0eac7cf88a3172622943e5803703862e541018b9f1c7e30544828fcb0b463cc46e4800b0e622c646e88acf0e761944442866f16023d747d782010d1216ec0aa8ff7187e2a2c15c823d0e621f2c6e48b191ba22b3c39d81c3173e30544428201187e002c3288e3f15160ae47fb85bb006e3ebc5808f5d0cde0eac2288f9f11462e5410185cb0b8e24147e585a31e6209e42c98b0704ba0eac7cf85a31b9225ac76e8db50cbe2c4c52683c084bb2b2c6da8b13149a21e432d825d172601c42188bcb025630bc3ca425d9dba097211ecf1b0c5208f439887cb1b922c646e88acf0e7630fc005865115160ae47fb83ab08a23e7c13c80710a7e25ac0f68edd0cbe0fc433188cb0ce21ddc7e18fb5106e238c7aa8f3f184a3b2420b81750b2a1a5452b89ad094e0ce211ecacb15ae36d45898a4d10f2196c1f88663119619c43bb8fc31f6a20dc4718f551e7e2c3c11e8b1f1da23b74764892f07250f0643c825d963e2d5433188cb0ce21ddc7e18fb5106e238c7aa84331e7d080601b8885173e3ebc5808f5d0cde0eac2288f9f11462e4c452889b0f962e541018e3f120a3f2c2d18f311b921cc458c8dd1159e1cec5ce8f1d160e2a943d58a8b0402372439d8aa515162c643d58faf07563e7c7e585a312d63b7432f83f11fee36d45898a4d10f22c7c5878c45171908065658ad715c236d47fb86b31626293443c865b07e2198c46586710eee3f0c7da883711c63d5479f8b0f12162c7c2188edc818f2e742c9851d05c610341e08c3b062a20c416480c700a20d3a0e1cba1172a070c3e5827900e2115c48887f106620ccc1d18b0483872e842288b9f04022e7427483ab006e10fc7ae8155120a3f2c2dd86891e362e542d18f310f963724398827900e216f4451889b114a2e4c7fb85410b060e8c1d083a50e4607dc7d788bb082e3b240e1832b1dba3e7c1018b191ba22b3c39d800b1c7e09720e1cb9d14aa163c0e18acb0b92165456b895707a22ffa45dc30b17f6058a2c1c201173a2e7c27487cb172a00dc7e587311b922c646e88acf0e7630fc4518b93087e16ec78d85a31e62002c3288ff71eba17f45f982b90b063b243f983f1058e2c3c45d8ed10f51160e20b8c328a83228c5c988a5113600dc5ce8b9f087e3d740aa84e90b763c6c5ca85a31e621f2c6e4800b0e622c646e88acf0e76194413c80710a7e2bcc4b2895f03da0f440c58427154a268c2a08ec9082e30d22a0c96b1dba3fdc32c865f07e20b1c5f98c2484032e543e5827900e22e842a081a908c207dc4518b931602080419883330e4d08062998ba10e5608040fe8461072e2b042018513080e30742c4858285070ca414149dd86ca27722a0c0370a822b74482888515922a1c54287fd0c1515065d0845100e209e43e58b95188e00dc4828ba10b260e5c28385410d7614f43b181ed00f20d922a0cedd1c7e1b247ae8fcb1fee168c7988b9f1b921cc458c8dd1159e1cec2c189eb154a1eac44d88a517e6197c2a08ad715c21ea43598c4a8a831f2c13c8071159615044a681ed18523122625cb1f16aa0b1c219c433100d31262538498988f22143054365972610c42fb80ed06c93116792843394c23b9c76884331d91310678e8b0e8d23005c00a87e50d2130a617282e316792af65308902931729444bd893486cb00e409341858e3e2ba2082ca49121e1e4a05aca610ed6262c6144037973e3fdc5d08edf17363cc43e58dc90e622c646e88acf0e7609e44428071188a00dc30585cf157a1b2436286c11f9638fc5c98bcb1eba10c45be812b172a02d41968315030a310c7648aa50aaa3e7c54581b5131e3ebc29e83ab03da06040c388970bee2d5401c8365173a3c6c2dd8104816b09e44428abd188a2e6c5c9843102562f2c29e8347016a2c540f6436597421144597859303a615f401884af06c92c560188b14806f22144808b9517362e4c2188ba10f9609e44428071188e08945e58b7d006e0cac29e81ed030e17dc1858039175100de3648b9b0862278401b83a10e463102623c8850c153116112860a98872b7427d8ac8988314f40fb80b50d4d06163ff81850bed119623281f696e72dcc5c744658d4e17345e5439397262e7c038896312d20c5421889b50e5e2ae41c980df0e222d7c2324c25929a25ac6124c3f8c52304a61ec091088d1cae2d884350e5530ee171859300b130e658f84f8986f3b4411e4c358e1e17f2619c70f1751284e526889484bb36d4509825c8e63350c3988d4092172c3c11e8b1f1da23b744858ec8820b2c3c0824c318416225a617cb9309b205143124c2d8282225a614c5510c411fc648887f10d3d08f647b823c8cd33c743344c2790b22f5a612cef51dba2c421f4c45f07d10f065ce82e30b260f02611cb9d05c6164c1dc4a8188662e72437ca8117410c1600e801b17260c0407283048b0b21bc2c2435395ce) (ReplayFast.packedGroup 6 0x1b2461344e78cc61d9c46584e68b1311647e185890545177643a84348ba3158450445af84fe162621d84348847108c1d585608ad73b745cd85a30cbd0ad676482b4857715ac7a982ba8aef3d442bb4585910619ca2b8c8831f6d158641b86728ab720dc7db450d9e823d5a281cf3f0ccd13ce79f8f5689631744329449b8ba21942005c00b0ca111de327865088b33fdc31e44379fee191a21acff70ae1107605885dc88172f5420541058d7a041215ec0fb05790ffe006889e87d31b242c243538f7a2e820fac1f517310c165ee8ba08583172c39542a58a1e0d4a134c7b9173909664048b98845f0a945cc4165845a05920d2c0a3058105ae116822e826730e439840a3854e16ba01acba1006a228c5ad40a191461aec0b5409b86421a4201acb070fda3b2470a8d43163217442de865310022e7c01a85bb1eba046c7cf8faf0756026c2e78c151f9638fc1d38b951b6a1f1c10186c7154a2a2c3f980a110f23b4409988f70e9e3fdc0518665119619c43bb8fc31f6a20dc4718f551e623cfa099cf310265028e3b0853d172601bc764845101ca30dc78d8593072a2dec0518a5717de216c19c80990efe13a2099cfaf02360eac7cf8f5d1736168c3f68ec91c2a350c58c85d10b7a194c04d8e3f074e1f1c3638aa515161fcc76e898f16aa2e7c01a85bb1b6a2e5410180a110f23b4434181310cca232c33885cf1f963cfc7aa88e3106e3ed47e187771fed02860998a4c81371fb45c980e502362e5405081c3034a10b459d8989013506965c985330e56046c5ca850f0352084c0ba859504b102865ca8b9301ca02841d181a508622dec4ff425989e62f22050cb9510022e4c5cf81a50862168419287610a7a01bc22880e5053205d42ca8b7b14ae170c60280a10132095c19d885b1009069670a8d43163217442de86530fda3b246da811d0d8e2a9432c8b9b0b463b7432f811b172a080c71f8fcb163204743638f5d173e287c6e48b130cd1061e29e8b7282672c4c50f8dc881370e8c228850f0f6a14cc0548459030e156c2b184b101360fa2054c50f0d3e1ed2051c29902ea295c43b40358a3e00d2033c48d02e100d608d8b9d072e00d45c98431009226d40d7859308a214f45ca8b2f143e1a9c0d28bef01461b7c17286ed0de62b544998ae708ee0f143d38af680932e4c0728b9d026602a40968049076100d649c8b950406350c58c8035143e37246e88a79023611442e78e3f1f963ebc78e8db5086e2a040fa8a8b1d9224fc5268b9b0b463b74502865f07e20eac7ae8f9f1fee258415a8b8c806b24e45ce8411072e221408d8035172a244428683ff0a06143c597821317262cec21a858902ea17aa01ac885173a046c5ca8b2f08a2164c1cb84110a1a00d43d2851f04b209a45c98171060a0c04170841d00b2019c24d4035927238542de8d4316322e74442850d124a046c7e58b9f1b6a04743638aaf0069126e16d86b0806b17443638651173a164c1cb8f5d0a0e00d43d4813d1d920d7615c87f3058d0a5e14b8a788597278c4cc411b86ba2e7c24d8ba110021c5c1658c150a3e2e4c56e898d023606bc27d8ac88597221440082cb173e2e842b0832d131a243c4924561910a2004165835d173e2e844c68561174226341cb8add110a2004165843f0c121d6c190831b181915865cd880315d1055619a876117261b740aa4223844614f42b0818109691b7607286dc90df0fc4332480389362e7c3618801023613ec4878add15911b7623486dc8c6b1b245cf89570c690d76401880116010d661ae83590801200e4008803150e2a14550433588ce0cd2401c80312722e4a401c80309362e845ce8397177e0cb456e8ac89007126c5cd8add120a2b223e3cdb5049204744508b5b1a8507d64a58b12834b06940c381f48e873b24497449b8936173c5d0449b8e86126c5ca474397422e6c4828743172a2e7c5cd843315ba18223a1cb9512222e741998331181918263e389bb0dfa182215ec10705791a8e03886a2856b3b443418f2484b716c415a825a8d472e4c36a82668c6b2f5c40488588937070c5d0416b8c6a1d0c601403586362e745ca851d05c610345d08397172a164c22889b9184630ec01a87e50e4605ac351849a823722145e3803702351ffe538860b10a6200c3fe4229974208a42cc886e8dbf221445746dd8a7a2e4c2188bbd066a062c3ff817903c61c8c5b14669949a169454582c7160e21e2163cb9b0b463b744c78b551f5e0eac7cf8ff71da21a0c09886690b763cc416344438dbe1b7422149619c7e2c1c43c495f828216345b649578d9222145e380370541254630f8ad8929b1884584493f9d922e6c76e85a3162124be76886828f8f25f43e3490b9c2a189a100c6bb020208023aaca850905160e7688131900e04c448143c99ab21d546ab40b59c2a1dac53080b50c4204042c1413f94aa0f2409f48bb95fa29da404c80916011a463488c0c90f737242c047319dba2e6c58f873080bb17dc02e483182de1aa22f6ced31dce17b240ac59516511fc62ca89608ee3168c3b8445d83021172351c6a309b11f2e71588651c511eae0118021112d03f607d80fd12850426083810912851d6600c801b112d1cc62d18b0e8c07293471f88788aeb3b245868575120516265ce88fd0b121a9c05483cf0779160e0a08a9e827b1b1c40a8bf28243)) (q (ReplayFast.packedGroup 6 0x385470e84c71f5e224c15c81b507e2139c0998e3f10710dbe0808550869b34b43248e0101ce2714034849b0cb22e7c5ce8e09160e385470e8b971e620eac7d785bb1e363f2c7cf8dc7172a36d42c087650fe60fc42738c371c7e19ca19fcb9500c70c542d88451086216540ba8757082626b41a6833f094a127c1b7806306462b6c3de40ef9eba380469689c5173e3cc45d0845107563ebc3cd8431173a16ec78d8fcb1f3e19240738069093608c41168bf30bee0ae40778ec90fe60fc42738c370f5103be5ca859502ea1c3c1a680ee80af1144364859509d62e543c289a700ae0c8a1ebc3d717411ef659489ad0ff213043a2888b0a160dcc10642a99c0227ec3d58759112e26a415443c99b8e0f245cb44f9961e13e43d58759135223ea1a6c349069a1242263cd2d098d1ee67008d2d14c2044408487b30aa2050461842a982820aa233bcd2d164d0a7e14f86768d9f169c36747b795ae2bd459646739c0227147048dc7172e2e546da85810ce51ed65aa874f06f21f623bbce010f561d6408489a914522eba34fce011a5a16042ed869e879327ec3d58759021228a44d4826f1ab2355c0a08751153d0c665cb8e011a862e5470a8dc71a5a36d42c08777172627147048e1d15b20c643c183c90e551e6e0c48b98846f279c0f441899736062411b8b9701722e7a3a6c905117502e638b87e115fa02e218ccb971c0236d45ca8dc71a5a16043a689c51c12387456c87eb06311df645d891f14fd1dde6da874c8c2f380469689c51c12385470e8dc70efa2e5a2adce011a5a27147048e1d0c92039c034896711261ddc3d9452995fa1f8429444c7972635043f187b2846f08dc5ca8ba10b9e115c2ca89a5098e289c5cb44c78c2e141c24f84a707420e8c0b58c0a846f2e7c5d085951f3e062476e8b9b1c0234b44e28e090c92039c034849b1b8e2e5c7e58afd087e3d742ad8b9b173e062421f8f5d172e2bf47e58e011a5a2714704864901ce01a445087171e622c1c70a8e1d1c7e214c48388110ad613840ac8b9515162e842ca84510b763e7c0ba86cf135a3c6c26383f10cc6232c09488e30ece1cc447d87cb0f0608da2adcec90b461f8448286590cbe22842288b0707563ebc5ca87b5182a289c53f8e3f06723cc46da899d15161dfc2c0879b131e19cc5988b551da21d0c2f785750ab51ed65838e3f1c022714704864901ce01a424d8ec90cb23b745cd85a30cbe371c5cb8a8b058e19cc2c08db48f4b259c5a78892891f0ecc24747a39a862d640d28d591aae05043a889d68e0f123c1da89c88be31c1c2f8477d8ce616a447d8777879226122ffc3090bfd1dc63be89428d3f2c8c07f869e8be3371c2f88b96831306245cd8b970ee222ec48f891914fd026e5d0809b116d1dc65cb8b9d1742173c51383be8e9b34b43a685da8ecb259c3f587648633380469689c51c12387418c8101020e1e0c3b843199c0227147048e1d1b8e16045cb89d717660c623b8c55112a10c6618c898515b11d964b388930f06275c2ed475b9a5a2e4c6a186df04811d363be861f1766041c2a845f1941617c44d8472b9c02371c5cb8ad90be20c62383c78313611b7e2c683c911a5069636f8db503491bce76e877117351b862a8861e8bbb2a6454a4189973a169c5ca86cf172a2e643708f1d173a3b745cd8e011a5a2714704864901ce01a424d8dc7172e3b242d187e10cb2197c6da83f10b02062440b89b683132bf42e481890bba17ac5cf45dd9f963e7c78e8f5d1c7e2a2c49f83ab160e19cc7988faf0bb91b865128b968dbf0a0433946dd96b223ec2d486b18b1a26a2350c7cb0f6d0f8633a83e08d3f38044d88985073119ce70a8e1d11f62cfc5ac46698e86293a018c03101c10cd658f833488ab115429e86e10bee23aa333ca691229194e7cf866505860abc09442c7858e2e7a327c64f054d19467e5843a8c6b105439c422388b2088a2eec7430c7917462e188628b5f3b743a181f8855b3ebc33a8459055a0a8a0fccfaf1e6204cc3b388e3058a3c9479d81f887170e2c04445898cc6108c05e455b9e4e1822211c5a3100d0cd62d18b5483f322fc52c83ab03f10ab61d585dc844709fc52c85dc83f319c42c441a39e3a2e7445f8bb71e8e3d241e9862f079a2da42f7418b9f3e108a024c8a50e0d00d601a80490daa26820c1c1310eca04a205ec7671196238c0944049972600d405e804901ca2f2c13c86a082533e7c7d783ab0ba101260248035173e10fc5cd40bd97422e545c98ab102520ab40c585b3034614f419a8183177a2e3c05e872303f1068e01a8049173e10fc5cd412997262e5401a8ab11002156c5cd80e5025209e45034129972614f4160843100de084c094812b067604d409b813904461dfc2d68c1d100a23f428c885b03462daa2adcb9f009210fc01a43238a3a0c8a274c2790bc1061e3d185ae82ab14f43a34049806a012436a89a0809301242288ba080932004024411b8d4e2de40e940499726156c29e8b9502362e745d083970426039421882c102aa01240c38135110a2ae20c3cb9300de14f45978593030e0f140e9877f0b5a14640b8859710b613a4096455b973618d401a44238ab61e8c21d8435084609fa327c74d17f1191e21a827e8c7b3c94304c5031e76232c286860881fb3cec07e8a3e852f04743a682968c1319c44718a088bd7) (ReplayFast.packedGroup 6 0x2e7401f86cf172900fe01f8b9b00ae2e640658b9505362e7a065cd2d0c9238040318ec900ae2e7401f8b991c7e0e9c5d084510b4e3c7476f80e709b225dc5ca8b4116da2cbc28c8fcb0d7e06040b8828d04f60a141478e1511462abc54581b5131e0fc45cf8f310d36032c223889917c636d458782a70ece382470e88fb1da23b9c5308f251e76194a14dc8a30d760a6c181881704ed0a6e5ce8ba1072e0e5405584510b4e14f43938ba905360c142c3806d034e205c51385b104e60f1c0f943039742172c2e38b9d072e05d405584510b4e2144285808f077a101c166c447023714645e440cb97420e5c5d48305102e0c0a061cb9d1736074c1798b6701c20cb419585f70f4e030c16680a50bad00fe5d08b93173a015c5cd853d08a2160c5cc8b9d08a2015c5cd8b93172a2dec4ac8431072e173401f83f9019609e408d881710a5046e02b8b93173a2e545cd85bf173211442188397007e2dec4ac85cd07f2032c1558f5d08de3c7469686491c02018c764853d1c7e0e9c5978d43160e38541738a8b036a0fc476f898f058205d47e585a71f3e21440af8f3105760f1458785190a06111c4658be30ece238c09440cb96f62e4c4ac85cd173610c4597845100de169c29e8bcb01960f1408d836703761c8c1b280a5139100fe5bd8b93173625642e684310a7a0b040378b2f02ea11442d386c9121e00fc2e383f3068e06e4065827905560b8440b8276807f2dec5c985cd086201bc29e83bf181a205c51381a7007e2ed2170c5a710a215f41c384a509321e5461440cb972610c4597845100de169c5e5812b05c20f1406581710a320a3c61e4583862a103421883970b0500fe01f8bca8b7f015c5cd81c3172916e61b8824e8b3f2e6445186bb102e09da120c7150e320a741204567862a105c48443b58e1e012c1da44cf86e22ec21dac51d0d761c3c1da81a703ad10f63158336879b3804530876b0eb228ac2b3424181621e1210bcec91dbe2e6c70086791e8e3d241e983cd1446085c54f86a104810aa66a08edf1736282c154429b8536146c207896e876b205c5f54337921a0cda18ccedf10721e8408842459c5238ac2dc883f10d60912173c6491c02039c0348aaf0d620a5a15dc897118a0a145d841b380a213ac35541739c02350c08e8e091c3a2e4c696817311f620e400289a90b1a187a0c5ce01112a1e920b9c11d1c1234b470e88fb10721f2c370403f84f21ba43ee812f008a00fc1254105836605cc2df89ac817b3d7405e40ef9f3e34b4281862f055e2c740c58fa305761b7c2bb406381ce126a02bcb9f172e015c5cc8ba108a2165469686491c02039c4e280691c7e2a2c483879b1b8e018c35d88a90b9e3f2c51386190b3e0a8460a857d172a36d414e888f11021dfc0ba8581049a269c43f8b07016219cc798869b1512204432d81051eba031c52a82fd11aa1c64077890d02ea16541268707076a1f6c548819d10da10f2077c8f5157e07a43c4863c80c7350c5c98ba10b2a34b43248e0101ce27140348e3f1516241c7cf879b172e19ac7e58a27160e15f4173865b1e6203bc2dd8b9500c63b2476888f70e9e198c3b28d2d0c92380407389c500d238fc54589071726350c5cc866b160e0b9c32d879b174216545cb8a270afa3cc40778b9500c63b2476888f70e9e16ec7e586c915e2133c18c876707911d967ae88cb02522cc447185750ecd18f64328752818f3ebc5838e1507562e847cf8b9d1e3a031c59783f11d92085c7688c370bb6140c30488cb1e4a04a458488e313621a843b343c99e76194a077cb990cd62e5c5838a2510223ebc7988d2d0c92380407389c500d238fc54589071726350c173865b1f960eac7cf8b9d1e3a0fc45ca86cf1d923b4461b80ef0fc22cc42f58b0d0c7903be69686491c02039c4e280691c7e2a2c4838b931a860b9c32d83f1186e140c70a8f9f0f363b7c0778f251e76143415781291b6a2cc41e48b1c8c7b3d7431e43c9879218ba335cba10b9e015a30bc07116cd156e0998777161d0c6676f83191c2a36d45ca8d430f3638046968b3101de0f2479344cf9a862e4c70a855b1dbe263c17384ce85db350c7008ec91da23b9c2ba81310ade0bb45308d591aae082c3a889428b072e742d38b29174a0b8c02c866a867f350c19f8b9284a33e7c0998ed10ece3b9c471818b13663e8c33a88bf08b23cec13f8f25086a298421d875904a10bb67648ed11dce0bb2267c0ef0b051016203840487eb10c42e683f48733205c115882886df141c4f084ce80af015c3cd8b97172a143c5d0845706521f5c51388a717510bb61768b0c869b2f2424b814509b10cfe34f82a885db298461683988553380469689fb0552042410586bf15390b9e30b8b9481df3b4476f8ee70f7102de1b78a9e80af015c5cc40b390ca212202bc057172e289c1df4057973e2e5c7e58f9f1c0234b44e28e090c92039c034849b173a3c6c2dd8765173a2e7c2dd8f1b172e2e842ca8fcb1a5a192470080e7138a01a424d8b071e6238540778b2b0d92289c21f8d430a0e3b7c2ad83a107460ae40da83f10166289c5d2805681673b245d084511e3616545ca831902ea13ac61b8ed1049a21fc3b38ee70166194c05b8f3b05da3c9453087ab112e0b9c5c540ef97421e6c7ae80ef0cba0cfc764834c8ecb2e4c1c78b2b1dbe0eac5838f5d1e62))))) (q (q (q (ReplayFast.packedGroup 6 0x24141d68dc90c9e38245ce8b2f1a86387436e8c3703e63d7403183a70fe60fc41cb8f3108a23f2c1d58f9f03ba0f4c36f8faf0b52083e30480c7056907ce69686491c02018c7648b93172a2e8402b8b9903762e7c71f83a7160e385405e8a8b0fe63c741f8803f173a3cc40ba84510b2a24147e58d4314921b2453280491b6a05cc7688c3709d622bc440888f03e62b9c56b87f114e61aa4359895f06961d9c30f8979048a26c45848f251e76194a0f9cb9917262e5402b81bb173e2c1c364803f115e223c4408f1d1c7e385405e8a8b1d9236d40b98c371da229940248d2d0c92380403183a70fe60fc47988203120a3f2c6a18ab315963724579869f0d662c240f3c7671e4a0f220eecf5d1d923e7c78e8c370a06232c3b388e30251073608d8c1c8377015c5ca80a9974227d422785cf122202a4198833307462c120afc9b70b9e1bdc48841458d76228c2e241438b9e115c4f5410991461aec13b40ef8a32124424b80c109b6074a05bc0b70b51032e2168404817b350c5c98d2d0c9238040738069155e0b9c14b80b78f96286a01fc057173600fc5d0859508a202f45cc86bb172a05d420989ad097e130405b85cb0b3e06cc191850b111621fc14a874506e610245c140b7974216542288175135a2dec34a851d17360ed45d4865d07460c2c252872300da0ffc1f280b6817b00fc5d0859508a22ca45cd805717262e540ba851d0d2a2dec15b84170862173424a870f02bd02de5cd83150a7a0d8c22a806d0e421242020c01900362e0201fcb9f1732010435d805717422e545bd8ec9007e2e6c69685bb1656070c7ae8fcb1b6a02f44ac85cd016e1d64065832b034e016a065cedf1c7e192470080e7054e01a4545898f00c60e9c0da8b5517423e7c52b81cf1e62198c465812911c61d9c5878f1b014a13ac3c240b7973201045cd803f017a10c402b806f174211445ca8b071146165429e80ef03d60cac0d381b90b1e18ac065808f016e205c42940ef9732015c5cd8ba108a22e5429e80bd0582256402086bb007e2954218806f0b2a2c1c0e18faf1dbe3b2471f8d2d0c9238040738db5054e01a4545898f00c60e9c0da8e151c1238747e58b2b1eba16ec5bd81751f3e0c2c52b81cf160a214456f82410b8e023c15d8a2b1e6213ac5aa88fb0cc6021446580a51e36094205ec03f1742010402b8b9b17322e5458381c31dbe3b2471f8d2d0c9238040738db5054e01a4545898f00c60e9c0da8e151c1238747e58b2b1eba16ec3f182031a82264c30f8b5906323b443da81311f3e1994465812911c63cc43b340b782ea2e8422885950afa21fc252810880832e7c01f85bb00ae2e845ca8b7b0082069c5c98b9b08a2256452b8f311dbe3b2471f8d2d1a862c1c70a80ef003a0b9c545898f1c02080c2c682971c12387403784310a7a0b042e6872306162c142e380b703ce372436e8ed10b52176c18c81310ece1d6400c864900c60e9c00d89e516aa070c7e58db5067e3c9c1e440b7972605d42ca8127025600cc0a281430f0a06ec5e4404180ae2e5407781ff173200fc5cd8ba108a21c5c5bd8b9312b2173429e82c1038605d42ca805d001a08c41d188510afa2c142e381cd144a01044088bc70d8a1f3c27581dd15dd010601f85bb01de1d6400c8d2d0c9238040318ec91c7e0e9c00d89e51dbe015c5c98d4317322e6c5d08b95160e385400e82e71516263c5aa8f310cc607fc0e18fcb02ea3e7c53f8db5016e05cc02084eb1da204c436480bc839b07fc5cd806f0a7a15640f982ab095e129c47f80e109321e54196839281df2e6401f805717362e842288b95160e1c5c0e18fcb1c2a2dec5c989590b9a14f416084310b7601bc6a1820302ea165469686491c02018c7648e3f074e295476f811109b2023c24b84990f2a008c35f818102e20a3428d851905ca0b9c1478285118a2eac0a48a8b1e62197c14b898f1c122d5470e81cd037623ec0d387231da2295c6da80850082187c01980a5026226c40938f1b0ece27ec0f38f250c96372407741cd82e207ec5838b9b1742070c5bd84510b2a2e6429e8747144a289c408857d130e1dfc4998acb167a18ac3e483830df61d4c1b3824706760cac2fb830b0be904465c984311796057c13c881710a5023e26c808f03a504260e6849681971c5c29e8181098a0a343a3857f0f2a0cdc05dc1d111721e2c42740419dbe3b240b98ed11dce350c7008d2d022201040a0861e816f077421e86fa811f02ec24c40419c0234b41538e091c3a3b245cd831914c2187c08480b6807f00fc5ce86cf172900fe02b8b9b007e01945ce85a70a7a2e842288395172a05d45bd8041034e1c8c52b8353014a15f42e385cb09ae023c0dd836117921294170404197362e8402b8b9516f600fc00c801d0d4e05d45ce8b99072a09ec35d88a30082205c52b86e9019501065ca8175173a0e5427581df13920104107427b97422e741cb8e3f1a5a192470080e71b6a0a9c0348a8b1736015c5ca81c31f962dec0ba803f0eb23b7c0318ec9074e197c1ca84511e622e7c5838e1500ca00642d38b931a8605cc2e6858d0566017400680a504620d4c047827b1eba031a170c38101c10a6e5cc88a30d76243c5348971135613ac13b8a89102e07ac10789c884f72e842e38b9b0a7a0b042188451121e0fcc47f82e106cd032e02081de807f) (q (ReplayFast.packedGroup 6 0x3cc44ac81b906ce057c0e782f7095e3d742c789970afe2924315817b037a06445e2405f804a001c05c8a8517322a1c3fe859908d615f42d98db50efe173c7e58e3f182a2b745ca87e30d362a2427580d903d6191430e8bc7122618640ed8aef00e22e5c6e48f1d0a7e080c02f8b9716f616cc5cc88a30b5a1dfc60a8599086225640e780a515be03b4127824d010a048c06181ed03fe15640c684a7095e06dc42480e1070a0a241c0844680bf03747ae8a4907be06842a583f307d624d410582e506ce017c3d341bb8c9622f205cc0250b9e001c0cf8b97000e00942e7819f030e02e45ca8b9300de10c429e8b7b173225642e681bb065a24344898b67068e22e402141bb804a173c0038add1591067e5cc8a19144a120c4e5418795ba14b2021c85304f2010c0f68b15025502e601285cf000e2b7405c8ac881ff176428640dd9c2a380469682a71c12387476485810bb60c64792864900c60e9c073806915161fcc5ac8ed111ee1d3c098806d1a820aa4325850d11c60b141d58f310c5e2edc10b85851f4a11642b88186817324344898a8880db3cc42814025804a16cc32e4025800e2e641df819f173e001c5cc83bf173a29544708add0e2e076c5d483a5157e09041df8b9d14aa001c4708b99172a02e45d483a5157e0e841d1871715ba06ec5bd853d06161c8c2fb81eb00da03fc59e852f07ca00943ea82f70eda03720ddcedf01722e4c5cc83bf173a2cac7ae80070b763b2469686491c02018c0738b950376169432c8e151c3a228c35d87e31a8229544708f1b172e371c26385650cee224c3f9898f0ab60fc43328ba9074a0e8c1d08abf1b6a083c7688ee7048a1184298832911b509167e581f914c21dc41e6419f97362e7c5ce8add11c22cdc4828a550e2e29c40e8876d0c1e2afc0cf83a5181d090633f8b37044f1db434640ff973a29544708abf1726228c35d871715ba24344c388b90eda27bc07f872901621e1205cc007172a2e641df8241173e2e7405c8b9717520e841134241800e2e545cc83bf048225641138b9e84832e7c5cc8007172a0efc5ce871703b609045cc8b97121a244c45c8a2484832864230853106522ea41d183a111b5089e5bd8b9d15ba086c4dd8ba90c560e8c18585f70e46163a10dcb9d0e2e1734037843114aa2384196890f130e24244ca876d034e163c55f862b0faa2b520cfcb9d1422067a0afcd431dbe3b247688ee71a5a385405a833f1e4a192c317850d163a2edc1628a5902be0f82107cad90f061caa0d0cb9f14d22e1c524869b0d7613b40b388dd034228dc49d420d9c022eac4e7821b0c4d07ce7928f3b0a1a0b0c162862f0aee0a7a076c0ed0a9902de6a18b931c0234b436e8b59016e23ea0edca55150a2a1c0e88121930e22b207fc0ff024213ba0ddcb930fc635046968e09052e076a0d2cdb5014638040d28274833f1a14293415f8cf21b7c10b411186521f5a02bc5ff1739001e02b800717422e5428e869502222e6435d815f102e08c438787230096075c5f5415f80ae001c0888ba108a22e845ca8b990d7606cc275810482232e840038b9500ae2e4c0638110820b05d42ca887f020a1d5a088c057000e2e845c98b950d2a14740ba85950826105c0888c150b9611445bd880f135a073c2e6809d06461a9c02880610d560a543a2834d071504460038ba1172a015c5c980bd1751042635d8bea818f105c38740bd96f60f0201fcd2d1a8219dc29b4007807e02f45cc8007173e191435d88a3174211440dd881704ed001e5cf80bd17322e8435d88a308a216540f98f9f1e3a34b43248e0100c63b2401f8057017a2e645d08b9d172a38fc1d380e71b6a0a9c0348a8b0fe60fc4798815f15ae04442e58a6f00922b84228817515ce089c2e385950f2a12fc003866316f629cc16d829b1eba232c34d80c71f963824322890504061dfc08481291172238c47487670bc630dc0cf8c1f0da621ea0f9c57d102e09da0ddcba10b2a15f43bf8ae311d22a0a0afcf3100ae00fc76480bd17321aec5ca8b9d1c0234b432480e700c638fc1d38db5054e01a454587f3018e3824482820311460eb46e4858116b2057c40b827682bf3ebc78e8ec9186e2e7406383f102223f2c5d083971c7e191422883ab1f3e3804181815f102217ac7ae820e82bf1aec451827682232e841cb84510bfa205c08440c782be2e8205ecec9007e015c7cf8d2d0c9238040318b931a862e640dd8fcb174216542288b9502ea2dec5cf8f31160e385471f80bd074e2a2c3f980c7087e16ec7ae81f315ce1e546da87f114e612fc0b98ed111ee1d3c33188cb0252238c3b38c37026215d478d8683072e257c1ca848f075e10c429e861f0b9a100423782c1136204441a889cf185e08320f9cb9f173200fc0dd80c7087e3d7458385bb1a5a192470080631d922e4c5ca80571c7e0e9c70a80bd15161fcc7988203120a3f2c6a18f9f075a37246da81730d3e3b4458488f70e9e16220eec8a10fc202ea063cd2d0c9238040318ec917262e545d0805703762e7c71f83a7160e385405e8a8b0fe63cc422885951f96350c1d58f9f173a3c741cb83f103e63d740ee8ae71b6a1fc40b9895f1da230dc159850311963ebc094860911c63c943b3868307a6031a0eecf1d17262e545d0805703762e7c71f8b071c2a02f45458ec91a5a080c7008649007e) (ReplayFast.packedGroup 6 0xb1402188790cd105264828add024a2e744008885063a183c6148b3d14ba296c52883b911ae2aac54c8aa701622b3441a87050ed102d60188b9b0b463b740768e3f1d9234b43248b971b92193c363849b074e197c0128aa51516263c5aa851f1732173c7e585c70b962e7c2dd814902463d747cf8b9508a2051c78d85930afa3cc42d68663119604a44718767100e1d0c43c80b51b69051e7cf893f0cca232c09488e31e621d9a09fc8850d8a2f1c01b82a0824b2a1c56441239046030a076c031173624140a38b99004a2e7c07683d70e5903b60a380ed173e00c40b981471732009407689b7173a208c52a868908ae2e7c44280311736228409280ed024504960af8623027e04943884173936e2e7452a80250d12115c5cd85b306d20bfc47a82eb12fe18dc57e82f8824b1e2c092415f973a0c2407082fd04421b5c2d589bc82931b24578414781da2e5c091c0a9172903b65cf8025173200c45cd890502462bf43ce8ac701d9048e6968649172e372432786c709363cc47e58b9f173200c45cd85a31dba00947648faf08a20eac4dc8b9d1e3626342dd843f1f3e3d7471f83a70cbe0fc4273893f15162a942d9835681db26e45cd8ba9074a0edc070cb9d0d12295447a872d0dae1c5c1fb88d504d903764708b570eea1dec1cd81e880632c1c01880251732221436488010c1500c6012803108ae173c1948b99110a20043928b9711421782018cb95004a287c2aa8ec91c7e34b43248b971b92193c3638c1315161fcc28f8031173e2e644428fcb01ba36d45cb853d040619246e4864f0d8e304c5458b9300de350c40085bb1eba3e7c70a8ec90b02293443c8ed111ee1d3c27481ed03023cc433188cb0252238c3b38c370aea3c6c310859312bd037601280dd173e26dc4c640dd804a017e5cc851f143e20045ca8b93172e01bc02f4031806226dc5ce40b59a862e4c05181410b1a05240ba80ee806300c45cc408f8ece3cec47182c5008500c65cf8b070061017e56e88850c16178436286c1188613ec4c385c9037e1fd43e6891680630094400808f172a009402f851f006200945c98a1f120a01bc218817510022e742cc8885077e2dec29e8451072a172c2e385cd0afa1dfc27485e115722f2c48b872f185e1d4c24987950a8630a2047ca25172d00c6012851f1726017c05a8225004a25b450f8801173a166444284510afa14f4037843109d22ae45e581ed030212bc018808e816b009444288ae80bf0094400805f030e2a145438aa080bf009406e8b971002017c5808f5c80bf38fc7988025172a080c69686490a3e2e4c50f8dc90c9e36d40fa8a4d1a863b7c78e8ec910f23b4477380b51e4a3ebc02f40dd9002289202fcf3b1e3a16f469686491c2a12c476483a70d8e304c54587f307e2287c6e48fcb03ea293443c8c370a0603fc47182c500863d1c7a483d30dbe288c54f86210f8627ec33881bb0445010e45f8a590cea116413f843508760eac7e1402580be010c5cd8b9d000e2b744708b37004a173c5cc8b9f0187241438b8c428087010c5cf40b7833e2a14378404380be009405b8b9901862e5402f8b9d000e009405c85cf008502de5cc8b97000e02e42e7819e80872dec0cf8b9315ba238452a80dd12b2173429e80b7086201bc070832d121a0d1c5b388b90085038656e8ac88187017c012800715ba173c5cc80b9016e038448680c281c3017c012800715ba173c5cc80b9159103764958b6081872a0c5cc40b9973a1c5c0ed405f80be2e7a05bc9131591017e2cc800715ba00945ca85cf1732017c5cd8189040602dc02f8b9b004a001c2e78add0a5a2e6c3228a85151102de2968d4317262e6c2d18edd1a5a192470080631d9238fc1d3865f01ce2e640c480070e9a372432780691516263c5aa8e091f5e24147e58add08d62a1454388670ffa3cc470a8e1d1b6a02dc176869f0e8601b42f78f2701fe02e406c861d178e076c57788af13160f2c78e8af915e6220444786ff10861acc6ac81f281732a1c2d18ec909f617ac38b8f5d1e3a238c0dd862f058a29641f086791e8e3d243ad8a1d047e0ac202fcd2d0c9238040318ec9004a38fc1d385cf1f962e642e385cb182a16640038add01ce2e5405c846b150a2a1c2be8faf0ffa16cc2d68e151e6236d4153806915161fcc02f8b931a8605cc2188ed111ee1d3c0708007150a2e6454387fd0b9e2b740618dc9144a1bc44098bc70f9e2bba061c0070b9e2b7406189051596253c54c8b3c818734b43248e0100c63b2471f83a701ce001c5cc85b31b6a0a9c0348a8b0fe638540b98ed111ee1d3c1018d4317261a7c2ba806d16f63cc47d785cf1f96256406e84fb01861c5c4878f1d1eba057a061cb93000e25641018faf150a2b7427d88b9040a1c5c34c87231e3a030a070cb971b8e051c3a68a250de215d4409861d178e244c03681db15de01c43e08f1d0a7e37740af8f5d14920f7c2a583f3126a0b941b183670f5a016425784a5070e03743d381690429037669686491c02018c7648e3f074e039c0038db5054e01a454587f31c2a05cc76888f70e9e350c5c9869f0aea01b47d785cf1f962b7406c81eb03b6073c78e815f1eba0f7c2a582e5073d030e69686491c02018c76483a701ce0a9c0348a8b0fe638540b98ed111ee1d3c6a18b930d3e15d403685f70efe14f403787c50862))) (q (q (ReplayFast.packedGroup 6 0x8cc2fb87630c15060e0128ba1007625b45cc81a3173a06840c18395032624843b1832b14ad064e1ca8b9700de0e5c13c819300f627720c1c03b12da2e645cf81a3173a2e840d08025030609e4490876306560c9452b4183972e14f4037881703da01e41b283f5002a060c4ac41a3807625b45c941a18076009440b8b0083272e5c5c9806f04f221145978464831f0f4c5a385d50036188c0c4c3c509b22b9c6088498830f34b42c08db482bf2e545cc8ba1173a173c220815f03862e5a0afc03b17322214012881711421832076c39d11e5017652c867500ba02aa065c0cb0be100ee01d8b9e819734b45c98d410fc6187a055c4590876191a031cc1f04062e5202ec3ab1f8500fe1018ab680770094513803f17322e54487800715ba2e5c5248025102e2e845fb822d046200ec0038b99007e2e843648bd7135e02e42e78025172a2e845cb8231045a302201dcb9b0bee14f42cd8b9312b210c40378a570b9a1c8c02e8b67068e17cc2978bb50c5616dc01d83db11220aac1728063182a0f7c02c4063845a25642e68b9b0a7a0b0411885f717ee018c1cb80cb119a103c0558bab079e0eea05cc90f15ba292453a86eb188500fe01f8a270049018e1168231173617dc56e8b9d00de2564391821b0312295a01fcb97004a2e84118822d1732001c05c8b9b0bee14f40768b9d14aa00fc47f8959086201bc1798a570b9a0d1c5ca872302aa016c2c781d30c5608240af403f9a5a192470080631d9238fc1d38b971b92193c0128ba101ce01a45f987f301da3c6c1f88b9d0b7602e476f898f173608ac70a8e091c3a13e4332818f1f963d745c987e3007e3ebc18c8b951b6a3c941018b0b0552238c32582c5008503b67648b971a5a19246e4864f004a2e8470080e700d22fcc05c8edf131e2e6c29e822d046217dc0c78fcb00c638fc1d387f3045638547048e1d1eba2e64003839701da172c2e3818711fe2564218806f05e63cc452b85cd16fe0d1c52e829311f61ed45ca8db504061c8c2c085db02aa016c2c783190da2074c315820902be3c747d7808e830f00945cc881717261aec451827682bf2b7438b88e1183224c43b684a8811f30dc0368f25011d03b60128ba1045a08c405c8b9b0bee2e5c076895907e903b60128ba101722e6c7648b971a5a19246e4864f1c02039c0348bf31dbe263c0c78fcb00c638fc1d387f3045638547048e1d1eba2e4c3f1803f10720c645ca8db51da21ed4098820300da0aa479380ff11c60b140c98f1d0b763ebc0218f311e7502e6003818f15ba3f2c69686491c02018c7648e3f074e2e5c6e4864f004a2e84073806917e61fcc1158e151eba2e6440b89051f5e057c5ca8db50f52080c2c08ed10bb623dc3a781a101720e5c4828add046208b42fb818701da295c3918b7f0b1e297431585dc83431d0c211806d03422b744708b370185068678e8f2501fe238c16281a10b763cc479d80431e8e3d241e98a23143a08fc3e182b10ce2068c11141a18086192c2f7869f1362350c3e587830476028412e40ed8a7a1eb417a82e501d902e64828add01722b220c9c0ff00da238c1628faf03762964156415f97261aec0af41838bee1d8c0c1815f95ba2e4c0af88a30d3629bc1178beb16ca2d7c4fb888f0df20e44212418f972e00945d085cf046208b46048b9483131734297418387ea0b6c3d6415f920a2b745c9814511461a6c5378beb17ce0e443074025804a2e820a3cb9311461aec00284ed09de134430b40ed96e22cf205acec9173a3c6c4c685bb186e3e7c27340319b9211442c98b97040618842c6895f00620a2c0b840318282285a012c025143e03b460a8147173a1f7c0a38b9d004a00c45cc8b9f01da02d42c983ab1dba2e6c2d18e3f1d9234b43248b971b92193c363849b074e197c78e83f1154a2a2c49f806d0a3e350c5c985cf027e05cc7ae8fcb08a215f4798877f02be05ee42a8801120a221456e876d02922a9c54b8b4d16a62cf43828ad112f62be45d6837b10fa226c0c787fd088618520a4c76d0ef62b744008905110a25cc3fd867d14ee13ec0e88af911ae2cf4556897b0326226c549414781da30543148b9f0b762e5c5cc80ed0b9e02d45ca8203041600940188b9b027e05cc7ae8edd0b4638fc7648d2d0c92372432786c709360e9c32f8fcb154a25f428f8a8b1f3e2e4c6a1898f16aa051c78d859312be16a47988a4d0cc621e44658ed10e86060a05ac0ed182a02d40a480b501da30543ef8b9f004a263478d85bb173203b42e78b97027e00c45cd81731eba34b43248dc90c9e1b1c7e58e3f182a30fc545893f1f3e3b745cd85a31c7e3b246968649172e372432786c709360e9c32f83f10cca232c09488e31e621d9a0a4c7df173902d605a8b9d00623b745cd85a301da38fc7648d2d0c922e5c6e4864f0d8e126c1d3865f1e3a0fc40128aa5151624fc0368b990b9e04fc2c9851f1a862e4c5cf81731eba3f2c60a83ab1e6205240af417384b217aa0afcfaf1f3e34b43248b971b92193c3638aa5151624fc5cd85a31dba3b2424d83a70cbe263c5aa88cb0c1204a479288e30e861d9c43c86df12e905265cd85a31dba38fc7648d2d0c92193c363849b074e197c5528a8b131e2d5478e893f00da147c6a189051f962b745ca8faf024a080c2f58f5d029203ec08385d50aa21d9c2d488e3149a) (ReplayFast.packedGroup 6 0x16f469686491c2a12c401c8b9b004a3b2421f8f5d00be1cb41d58b971b923ebc32786c7182604f432c87f3127e0fc433288cb0ce201e45cf803b1732017c396803680f33f2c0558fc31366238c798876680bf00e45cf803b00622e645ce882300be2e745cd89050e2e1e74070830905fa267436b81dd104e26f202fcb9f007600c44c683ab1f5e017c7e58b9d173200e45cd843f1eba3e7c2dd8f1b174216f469686491c2a12c40128ec9172e372432786c7182604f432c87f3127e0fc433288cb0ce202ac7e189b311c62c2c79287430f51017e01d8a1f006f2e540548b96806300945d08b99007600dc34e8b9700be01e45ca8203041600e45cd85a31dba155432f8ec91a5a19242de8dc90c9e04f44c78b55173e04fc0b98f5d12da350c5c98e3f0b8e172c2ab8fcb1c2a3ebc018802517422e6401d869d172e017c03c8b95040600e45cf8b9b0b463b742aa865f1d9234b432485bd1b92193c09e898f16aa04fc0b98f5d12da350c4828fcb1c2a05ec091814916ca2d7c78e8a9716a624fc6da87a90e0a27a4036874300f63c942f780ff0376238c03f40319f3e257c2d486031da21d0c098806d119600c46da407f858a017203ccb95004a2e843d480791f3e2e6401c8b9b0b463b7401d8037004a2e8434e85550cbe3b2469686490b7a2e5c6e4864f027a263c5aa8b9f00be04fc0b98f5d12da350c5c98e3f0b8e172c7e58e151da21d0c098806d119600c46da4079807600945d08b99006e1a745cb80391736168c76e85550cbe3b2469686490b7a3724327813d131e2d545cf805f027e05cc7ae896d1a86155c7e583971c2a2e5409182031f5e3c7449f8db50f5201b43a18f2501fe238c162805d037617bc03d8d591aae1d4405a4031825200c447185ef1e4e03fa01bcba1004a00ec01c8b9b17322e7c02f803700f2221429486c1162d01e64598f5d1f9616f469686491c2a12c47648db50f520a9c3638c13027a0d7201bcb951d9200ec2de8d2d0c9238542588b971b92193c3638c130cb200945d0813d0fe600e402f8fcb1732164c03c807f114600dc5c98d43011e082c05c8b99178e00e45cd803b02e62e7a05ccf5d172e080c2de86491c2a12c46e4864f0d8e304c32c813d0fe60b1c4af85a90c05023e03c803b172e009401c8ba100be3f2c69686490b7a3724327813d1d92385425886c7182619643f9808f1eba0b1c3d4408f9732017c5d08593172e080c01c8b9b0b463b2401d85bd1a5a192470a84b11b92193c3638c130cb2009409e87f31dba263c5aa89051f962e7c524843f030e3c74301893f08a2063c798874303cd01fe76482bf1eba0b1c3d4407b9c7e188203ccba1172e00e45cd85a31d9200ec2de8d2d0c9238542588dc90c9e1b1c6098659004a04f43f98edd131e2d5402f8b99173e0e5c1ea877f00f225f478e893f00da01ec01b8bc702f501ee5cd876d00f63d7440b897d1e3a3f2c0c8807f1e9227b439e8acc80ff16bc3d440799732017c01c8b9b00762e7c7988ba108a2164c5cb82030b463b242de8d2d0c9238542588dc90c9e1b1c6098659004a04f43f98edd131e2d541cb8885102e023c7ae80b901f6041c10080790baa350c01b8663178e01fc78e8b5701ba0af205ccadd166602d656e8905063a183c59e8a5d05ca090c1dc408f8d8602e203fc03b173e00e40128d2d0c922e842de8b971b92193c09e8fcb01f6041c2ea85510b52180c2d7407b8d8602e202fcba10b9e017c0128817144901e642b869317f9017e5ca8ba1172e009437b891080b70b94569403f972e372401f4039972a2e84012822b1742009401c832b064a295a01cc025173200ec4428ba100b6147c03c8b93086215b45e08b99004a00e401d8885173e2e8402d869d0a3e173c02f80790d923d741128f9f1f96171c2e585551d9234b432485bd172e3724327813d0fe6155c2b485bb0f523b4447b874f00f62e4c2188407076612643fb84b90c4a0aac5e5407b9e3630dc33288cb0252238c798876680f3205c305405b97420094115803b143e2e84012805b064a0cac52b405b973201e43648f5d00761d8c71f8ec91c2a34b432485bd09620e9c0128ba1172e3724327813d0fe63c6c1f882251e6227841d083a30e46158c2b981c31f9625b45c9806f0406350c1d5853d02aa00946968649007616f45d0813d173e3ebc05a8a570c06016c2d48141171d01e601d896d17262e5c0378b99110a009440b860d04f201e41b2807b108901e6012803b17322e7c5d08885102e183403c8817160101e669686490b7a2e5c6e4864f027a1ea47648ed111ee38fc70a84b1074e1fcc3a7827912da2e4c3d48b9703863f2c037853d03da01e403f83ab1eba3ebc79880b480ff03b41fa4039804a00e440b8a2480732e5401c817917322e4c012803b110a205c4804039972a2e6401d8b97004a25b45c9843100de2e74442881700fe19bc5be8039072a1c8a03fc193172e080c78e8d2d0c92372432786c709363b240c180251c7e0e9c6098a8b0fe60fc40af803b173e25b45c9806f1742171c2e5855f0ad2350c0d08f5d1c2a3f2c7d7853d0aba07dc0f886d11e6201fc2d486031da2023c6da894c80ff07f429e8d591aae05040a586a705e601fa0c9c025173200ec442881709d1060e0c18025102e28920c1cb9517422e6401d8885173a009440b8183046a)) (q (ReplayFast.packedGroup 6 0x1e201ecb95172e2e845bd80330b3200942e385cb082e02940198b97004a105c5d08b990b9e2dec003803d1082073c102809c807b2e842288d2d0c9238040738b971b92193c0348ba11c7e2a2c483856b1dba38240198025082e08a470a8e1d1e622e642e78fcb081a0e5c1018b7b173e16647d78db5007e20e4018803d1e3a1cc4036805f102e08c452b87e505ae0b4c5e68059047238a44d888530bda09e4451889b1e4a350c79d80ff01563d7447182c500ba010c0dd86df0de5017e6da8ba1006616641cb83391a5a192470080e7172e372432780691c7e2a2c483856b1c12009420b82291c2a387401f883900622e7c10185cf1e623b7401e8f1d0e622dec003807f000e2b740128ba1006616645cf8b9716f60e5c20684171732173c01e86c900be2e842e780070a5a246c27d8a490c3a114c2a08a99127901fe7ae80b5006601b41148e151742173c1cb8b9f1f5e009403f82050fca073c16b86cb094a298a03fcb99000e2a1454387fd115e223c44080371c7e3f2c012803909c2350c53b869f15e617b43598f250ece3cec47188bf00fd02d656e852c814b2e6c4ac853d00de10c418a8a57039e0d9c05285b8815738045cb8d2d0c9237243278e091c2a387471f803f1072039c0348a8b1e3a1cc401980251dba26c42f68f2501fe3cec483856b006201b45cc80371f96080c5d08b7b0b32001c7d786c9123629d4457805f15e6223c35982c3058a01742bb862f0de61634621845308ba074a02fc2050d3226bc40981cf083a2f3201ecb99000e2b744828a55018618745e38541168900e65cc8a6f11461a6c35d8a830542036c31d8aa90df21cfa019cb951732009401980b5172e2e7401c8b9b00be0c54218803d10022284442877913b62e844ca80ab07fa0d2455d40ab973a1a2405581e4816b2e8401e805f004a00e45cd895916f6159a055cb9d16ae122202fc03310022c02019cb95004a2e8401c803d173a2e7c02f80ab016a3f2c7ae80330b763c6c05c80ab00be001c5cc86bb004a00e45cd8b9d173e289440883150e2e00f45d08add130e18645f88a7f016e000418b81ad0356242205ccf311c7e34b43248e0101ce27140348a8b1dbe38246e38db50b021e8c0128b9b06f2241c32f83f10cc607e43b58b07166102d65cd831508c214c418b81ad114e06ac201890905ea1eb419e8944815700e45cc8b9f00be228401e8a7d0d9213ac150802517362e840558461062e06b4453807a8157223c4408b9d133629145d08a27000e29dc43684a101621e12019cb9d17322e7c02f8a25102200945d084130e2e289c01e80391736096c29e895916f602f42b385cd0a0e153c2c580c70065017e5ca8b97174200f401280bd082e01ea01ecb95174200f40128039143e305405a8b9910022c0201ecb95174211445d08b9d17322e7c003803d144a2044513885100be173c60a85cb0b8e1c5c0128039017203746da8d2d1b8e16045ce8b9f0b763cc478d80391dbe00945cd83791c0219240738e3f054e241c32f83f10cc601a45458e0917422e64003803d144a204402f8f5d0b9e3f2c7d780ab1a5a04cc30c87a281571d9c47182c500863cec7928b0701561dac30c8b3081bb13ec0cf40c788ce11a42e68b9b062a10c4037884b11fe105c0f1834709561274356837115be233c5c0403397360c54218806f0db6105c1a381cf06e20dcc56f829505562e04093816f0066095205ccb9b062a10c403786db12b2105c1a381cf16fe0dcc56f834306820a544188b8080bf2e742e788a10e2e29144cd86c911e20a845bb805f14ee223c52f8a6715ea21b45a5830f09422fb44158b5f0e06236438e86310fce2a4c108403d9742114401c8b9b174210c401e8231174216545ca803917362e5c0378ba1004a171c2e5831510a20d1c1b98175099d02d65cd8b9700de10c418a834712b22dec1a28b7e807b00e45cb8b95173600942188b0305ea2e845bd8723007a073a055ce3f1a5a19ca054c2371739023e45c8bea80f322ec48c877c80732e745d08b9f1e6201e40038a7117321c5c21f8f5d011e173c7e580390efa02745ce85bb1e3634b43248db5054e1b1c70080691c7e2a2c4838e09172a080c6e48581183e196c1f88663004a2e647d78edd0e621d9c47182c500863cec79285ed160e385401f869f1362350c7148e2b0d7602840d98948811f2e845ca8025011e02f420b807a813b241453b8c4312d624a201ccb97007222ea047cba100f22e54012879b011e132c45381ad00f5023e5cc8079173e2e7438b80070a522e5a03ccb9f173a2e840128689173220044428079182a287c047407980f22e7a047c08f14e22d5c57f8aa0811f2e545cb841716f6031c34a84510b2a05d42be85cd039e26b404e849f094e136403084e903d901ee2288b0504c20b6429a84a514c501e65ce8b99087e22144008e3f0d1216ec69686491b6a0a9c3638b951e362e847d78025143e2e5c6e48a050406160452685a515161ffc06384331f96105c7ae845107563e7c0b1831106163cc443c865b07e2139c39882cf0acd018e17e87fd1181017e44e8881054101261878a41147900ee7008b971a5a19246e4864f1c1219dc03140399232247c45087af116a1e6a018cb9b1dba0cd2012c025006208ac5d0403794da0122018cb9f007600c44c68f9f17322e742dd8f1b1742) (ReplayFast.packedGroup 6 0xd450f8b96828f21bc58588cb11c619c44d98131027a051621a827e82832e74184870b0bf504ce28c81e082470f7453288d081ff1aec37a40ed86d62e6a020cf1b186e03f4076804081fb3c6c61b87a11e362e743b384f301fa1212065c4d917a5031e589808881872e4c535815c80b7181c02d85fa817b2c2c60d850c816f17bc05a40a58892179a051c4331729002e405800a8137050c39d4089942601ee1408a03107101b60b681d280631d9c07f85bb0061019647182c502c50146239848b0af5012e063895d024500e657e89548067168c55e40319e3a28fa003c039000e2e840188025006608c45ca84cb00b2229c17a8144806700940188039000e2e845ca84cb114e2ea2013cfc10281001e0198b9317321aec0188ba10072001c012884100a20efc40b8beb181a0c541318027172a012c28e81d680a32e4c1df88170b3500ee5838c12800f00cc5c980070d762e62003c033172625b471f8e0100662e4c5ce8b9f1742019479883a1074601447ae80071162159469686490fc635044e286c71b6a028c1598b95071e3b7c2dd8f1b0072009401883791f5e2a2c04d8907036a0ddc01d851d160e38543d980cb13621c8c22d4065974200cc0188039000e2e7c0128b93173a0c540288f311eba22c469686490fc635044e286c71b6a028c1598b95071e3b7c2dd8f1b06f2126c7d78b991c7e25b45458e0101360ae40da8377007614742ca8b0702ea01ec1b78e1500960a7435480ca80a300cc5c98b9d02aa2e7a01dc133161e1d9c47182c5149628fc79d88bf14b219d4098815f0545001e5ca80331726001c0198dc90cee34b45c987e31a82271432486c7172e080c05e8b9d00a22e7c2dd8f5d00623c6c012837909363ebc5cc8e3f0a3e2a2c01d82b90cb636d40a58133161e21bc798876711c60b140b188bf1e7628fc5258edf0c8a030a003c96d000d01465ce8033172605545cf40398072173c5d040419196238c0a44039816e00e478e8ba10b96171c0128031062a3cc45cf8e3f1a5a19240198b930fc635044e286c70a3e38040348a8b120e2e6435d8db50566026c32d8b9511460de47d78b971b92052c1018133161e03b402080331726147c5cc86bb00622e7c0038bdb12d6256c53b40419dbe01445258a3f01fe3cec020862f014a2c1c70a4041963a0b140b18bb70aee3d741f5806d0082234a01cc0b7004a00c41bc8b9f0b763cc471f8d2d0c9200cc5c987e31a8227143638ba10a3e38040348a8b120e2e646da82b30136196c00380391dbe2c7c07081551eba172c2e38b951f5e2e5c6e4814b0406292c55e876711c60b140b188bf1e7602d402880a5160e3852028c53d004a0c540198b931c521f2c35f87eb06e2051c5c081d30d4e134403280510e9202220a5cb971b92052a05bc0331726147c0038b990d76186405b416394b219d4098827f02bf10d41d5813c82ab2e6438b854f01b603e42c8414b840615ba0a4c9b30ac204fc09e864680732e64538803880632e6c0198031071e2e7a018cb97004a00c45d08433172900c65cd803300620e3c5cf4049838a072c024414580220054389414393862c6411e41419f8a145a09fcfc3086d04f67e1865082673b4c47b41319f961162094cb550a05048e27a850281db0fc428140e196aa198a06ec4f50cc5031e27a86648147028c2d240bd949a169205cc439120502d65308f2681570c8c0c440a584de1bca050c419081502765418b98813706945ca407f82862e82036c667172501764e88024808705145c9403d8a760b02018c033172625b401980311c7e00ea018c033008634b43248d4117261f8c4e286c712ea169401e8bf3006100f65d0803d013a0e5c5cf80071c023d746968649006635045c987e3138a1b1c6e489750b4a2e5c7e58edd173600945cc8e3f172a36d40508a8b04062c7c2b785ed084601b402e8f1d14e2026a02ec03317262e5c5ca82030d7636d46e487e31a823ebc0128d2d1e4a03fc47182c500ba06ec31481b31c2a28ac37940439a5a19246a08b930fc627143638dc90b5225d42d28b97093601fc021409d80662e4c5cd8b9f173a001c538809b973200e638b803880ff0ae42b5405f920e15aa021c18b04062e5201ec03317262e6c5cc86bd12362e7c5ed8b870c762e6435e88af0b361bfc408879280132bec004403380be010c01e8033004a1e1c04d405f972a010c0128033172e00f420b869117322004580404380662e841cb804280b31b9c26540438066009401e8ba10b32141c5138b97172a010c0128ba1007a00cc2cc8507144e2e5c5ca80591082105c52b4059973200cc012803d01362e7c21f86c9174216642838817045622246da8b95144e2e5c118822d081a10cc3f28417181a1ab427b859b05ae2f341698f311a86016411c8e290155010e5cd8841082e295a01ec03d00862e645cd880100662e840128885072e103421883151782182a021cba10b9e2e5401980250d9e00f45cc8801110a182c36286c109f62b74296403f950e1e2c2f4403d97322e8401e8033004a00fc5cd8841144e16641cb85cf0b8e172c2068ba508620c545e084eb172a017c0128b9b062a10c40198ba10b32289c5cc8397081a2f042758b9500860d1c038800714fa24a405b405f96fe11a40b4887f05c61364531404386e22eec0b78252807f2e8401e80070b9e)))) (q (q (ReplayFast.packedGroup 6 0x1a643ae406b8f122e845cc88a100d618fc23d80a280d72e841cb8b9d173e2e6403584fb044d01ae5d08397173a0e8c1d083a50b9e01aa039ca6f00e6048a0beca3f02cb05945cf416785aa1372061cb930d1e030c426411b807a084c59d811b007a2cec5d54093972a0a642628b8b03f611c4049813f0e461e32027c1810896013c0e9406f84f2228c5c9843101ca01bc57240bf817e13420b2cf310b7628520b0c83d13f905765ca804d0fa104fe0af8b7b039d04ee23f8e1482732e4c4918b9e809f0cec027412f83420ef2093c03513ea057c604407f973e2e4c36a807e82330f7453285a080d71654003813f00d5045e00780110666301a07bc8a104ed03b60a48006819f0cbc18540c382c2054a060c007001a004c0748824809f013c5c940a1805e2e5203fcb9317ce059a027c135103d00be5cc8ba1009e2e5c0178b9311521b5403f80c11736030c0508afd172e2e6c3208a6b11521b54372871b123a05f413b40c18b9e0594287859508ae030440b857b114e1f5a060c04f172e00bc2648b9281431a5c5cf402f80fe0cec0b2804f172e001c0728ba10b9e052414c81191742045c5cf80070b9e0f640ae83a107ce030407b85ab00fe0cec0b2804f172e1a6c0678071005e07ac1978b9b15fa03b40cf402f800e059403f833b174203dc2d580c1022e0f9c1d085cf07b205745cf869b019e01c42308699009e2e5c45083a3005e02841858a57040e05ac2be84fd095a2bf453d8b9b037a06dc5004119973a10441cb88c305d21efc2cc80ad032e2e6c5cf8699023223b40e7881709be1a043f44119835a011c5e7813a819f2e8423085cf01ca06a4097812714ae04dc09c857d10a2149406784cd0a09045e5d08457174203dc2e78bd9009e2e5c45086c904ed030607b80071742173c072807f0676013c5cb81ad114e02642698bd91142214a017c0f71742173c0278b9708ae00bc4538bd91142214a017c0071742052422b80c102ca173c2878175134a03dc2d582990a0a04641d0802f032224b207bc0071742052414c85cf0142059408b89a50a1e115c4ef82e50376045c0038ba10292115c4ef82e50b9e057c05081ad114e1b9c4c884df102e03dc34541bb8a0a04641d08191105a1e120c8c14902be08b46104119893e098208bc00711c22e84050811702320ba407b868a82332e7c0278b9717362bc428886d90fd1045e050800717420524470882d0532205c3c240f78d921c242e9402f853200ba050c0a1102e22345d085cf01ee266c5cf40f787c62e72050c04f172e22845a1407f80fe2e82041c77f08da028203fc083000e05240af86e70002115c453804f172e22842e785fd00fe098440b877f04ee20bc4234083800e05242e78165038a2e7c0dd80f70322001c0a4829901ca105402989470a2a173c0b28397015a230c3df8ac5021e046408b808305ba11840d4809905e20c020c8cb9d0b9e132c21f8b9a81ef03dc00381bb01ca2e7c0278b971142173c0b281bf072e166417487bf17360f74230853915fa170c0c8868716861dba0dfc0f7037e2e720e2c9a50a1e057c22b850503960e840e287d28397115c2e7849f04c1071622b85950a1e05d40e78a570945070e0ba82990cd906fe0278b97114206dc13b40f7973e173c40b81bf102620440dd804f172e22840de81bb000e0ba45ce85cf01ee132c0db40f7973e06ec00382e9173a013c5cb80f710e506fe5cd83bf087e2e720deca2d146a001c1748b9d054206f43868c18837b173c26541bb973e173c0b2804f172e001c5c986d514d2099c27f8071035206ec40888b910b200046068a01173906ee5c9804f09922e5a0d4c1ad01d604ea0b2cba10dee0fcc1f68ba8809f013c5cf415d8a26254a05fc749021d01b60728ac4809f001c01a829903522e8402781750a1e165422b81c310e206e45cd8a65017e0574185816500d905765d08457006a001c0af85cf0d5e302205fc0070666231c35186b6814311842bc404f800e013c51c80a1009e266c0038a37145e22345ce8ba1082202b40ae8599077a02fc1728411053203940568ac51742173c0d48533077e2b7440b8a53156a2a6c5da40a1970e1c04457404f9742173c58380070d922dec230890f009e0394463803d061609842d680a114d225c2050ca490cc228f45cd83dd065201bc14188cd0a120282027cba1172629a4451869b147a290c5ce83bf072e166440b85d0803f006400f8021009d06e62878175089a1e020dbca3b146223bc376802483671cdc30c82488357371c59a8b96834b202c034824883472b1c3ca41a1817e09a20cfcb9711421a641c6847a80a316544c8805115d9064e5c98b9f0d3607bc45c875c831f1cd420d8930831703e45c2418988ae0ca439240af8c8602ba0c3c90f1441060e3bf865c82f72e6c3d38be503a505065cf81d111721a643c88b9d173e0c2434c844517be16ac0a0842882f32e7430384a1169211d402d408184e612da03ec08100fa092a01ac035000d05ce0738069155e2ee45fc416f973a0b6c352416d8272107c08741698962126c2de8e0101cd058e072894682bf16543a0415d973a104413440c1934a03044ef4035806a2e62054ca550151052e22b85fc80ff165403f40279366009a09fcb950532014c3774027827e1e5c0134145972e2bf45388520804f009c0a241499732) (q (ReplayFast.packedGroup 6 0x15f45138b96813b03dc5cc4093973201dc21f8b9e810f1d8409f40619f5e0192028c007053201dc5cf85bb1e62165470082651e360ddc46581311366238c3b384f9161e1cdc3d587590275012e0568595053205d41258e3f02c101163f984e50f4202e406e816e807b30741304033973200645ca803502be14f45bd829900661d842fb8c15027e0bd423c82ef090e12040ae803c806700cc03b403d806a05d44e980670abe2d72019c03500322e5456e87ed02be2dec14c87610bee04fc18582f508f200f424384810fa201540c38032807b001c0284033902e2e7c29e8b7b180a02045c9402d91961d9c7d780fe80332e84228859500ee2e5400387ed173e006409e802d041606042628b8b051a0b940838b9b0a7a1d84043813e805b01dc01a8ba1173e2e6400387ed14aa024c02284510b2a006409e85bb1f5e2e54093815f1d9238046da880d01ce126c71f83a7053205d41d58f9f005a01dc01a8ba1008a00645ca800702be2dec22887ed007a001c01a87ed1d9238046da880d01ce126c71f83a717422c1c70a80d701aa2e540c880d1139e2abc54587f303fa034c03b8a5508a2165400c813d173e16ec7d7812702be2e6414c817507563e7c4828355087e032c6e482491eba1aa40ef87370e460a9447d80010dd613945448d43162608345e180330096232c09889b311c63cc43b3403d97361d842fb813f0002256423c82ef17260b940e9814d1512013460b83891226260a016c02d120a0d5421f80cb034a3d743548a8b0fe6032428c890514aa16540ba800700020a9407986eb10220274547885304f2046c5c9803d120a0644228800700c22bdc09a812b130210b449d82e50971046e0b381d2819304fc39187610f3e3b745b6898f1e363cc408d402d806a057c5bd8451173614f43b085f7027e256417a82ef1726074c037869b0d760324016410794aa241459988e50752041c34286930dfa1ae208dcb0f06ee05ba049c019172a2e840c88007006a057c2288595113222ac44b8171050a307404940cb800e01340658a52808b00d45d08451000e1fb42ca8019027a01dc5cf85bb1f5e2e540938b7b1d9238046da880d01ce126c71f83a717320eac7cf839706163c6c798876117363b742d183550cbe06941bb8a8b127e1d9c15781311366238c1f48f5c803301dc5cf85bb1f5e00d45d08b071c2a2e540938595000e1fb47648e011b6a2034073849b1c7e0e9c5cc829902ea0eac7cf87eb10fe2abc3d48a8b0fe600641cb81231e361d8461b8b9b1dba168c1f487a11eba051a00cc035172a001c14c817517421654053824b050e0064010829110fe205c5cf819100ee2e640d1855f0b62069c5c981cd000e00d414c81750b2a029c1258045050e0064010859d0fba039408d842d02aa04b20d1c007006a2e845ca81750532165443f80a70496011414380190042205c2ce87dd08a22e6413081a310a609e445189f90fdd051e51f8146834f228c34d81a88347172c0c882cc83432954529413d800e2b9c3ca815d09b104a61d5813c80632af401840e181c204a42dd8c40830b00bc7ae407780ee2e520b7c8cb0121058670089a904fa242a099cb39168e291a097c265102e03da05dc8c302be1dca043c2f50965021645080ba80fb02142b4855f010e01f425a40ff907604c2064c3dd034501de03b8035143e2e5a048c8f9026101de5d080770b962e742c98191072e001c20888c302be0994056829902ea05bc40b83b104961c7c0e780cd008e043c51280c901222e5c47e8bab0e4604ca03bcba1173a0e5c0038077173603b4461815f04ca05bc0d08817030a073c5c984c913b101de5d08b9d072e001c2088077172603fc0038b9d01da289c13240ff972e00d4461815f015a0a64097816f039e011c0b081a680ef24145d08b9d0b260e5c00380ff17422e742c98397000e00d40af8265015a0a64097817502de1c8c1d8824b14ae01dc02386a70df503fe5cb8afd0a0e2e7c40b8a6f09922e741cb8b9902de065c0c280fe834f069c5f041a385421c042ef412f973a02b42cc8397082204ba074c1a31595029605283bc8133001c0748098831f004c1cb85990b9e08b44764025831e00920c4c5cf031101260e381c90091049e00385cf024d00e601c8b968363290c60041a98efe16cc426411b8236001a041cba10105016e250805a827f00d409f41a19642001a0c5c0db031504260848b9880d701ac003419f85d2001a018c031173d065e22f86ae8323084c003417d874a2e820a5c17d00c90526034890709e103ce38b8a550dd60742040c081097502ce05983a1174102ce0598397174102ce5d0805787de025c0a48b95173e001c38f8b7b172e03945c9869b1732228c11280f300ae0a640c18b070f1202cc4d340f397322e4c451892080af2e5c079856500ae16ac40e413d936604c63388131027a10d413f4149800e205c5478b98824708b41854097874a2e8202ccb950246025c5d083a300b1048e091829902ea2e841858820824700bc20a831f001a00440d480eb17460d7c1fe40a38292001a039c14b174101ae5d0807300d606c45cb40739742173c05080c1063e10541fd80eb132101ae5d080730b2a01aa039c457174101ae5cd8ba10b9e15f42bd8b9f00e62bf45d08397173a0e943bf8b9b173e2e64482879d0b662284300806b1026) (ReplayFast.packedGroup 6 0x27340498548807b003c5cc807b003e028c5ca8451000e03ac0568599072e104414c8047165e2b140c8817502da043c077859d026e00f2007c00d00ee238456e8007120a01744dd86ed115d0036003807b00120e5c031800d001e004403a8bf480c7018c03ac0750109018e03d8b9900fa018c5cb8afd00120e5c0038411181a100c0008521173d02163678b9480fb01f418d832100ea303203ec6cf172901ee05085cf072e001c208811700f6100c19884570e4d01ee5c983970b9e001c08b841117321664056818f0d6a1dfc29c8507173e205c11886f711460df434d8be7110e249c112808d018607a45b788e7014901d600385cf0e9a2e5c3f64063800e1fb2004c0091741018646f8060803f007c5ca405b872e10444798197146501260538aea807f01dc4708add000e29545298109021e105402e401f9742028c00f80070532029c5138784803f007c78d8007007e2e4c0518b9f009201dc52a8ba11e622e5c6e48b7b00b614f43b0830b1712256417a87ad064a0b945b881130031016e1e98ec91c02350c58c80e708ee38fc1d3814300d22a2c3f9837704122e6c49f87671f5e01dc38b843f1eba238c2e0805315ba23840ed824080a73e7c094401f800e00fc5c980a3173e012414c807700b629545d088c30b3200240298411072e2e6c4a381af0e2e01540238b890002018c00380a305322e8400f8b9f0fc205d433d808480c723bc5cb801880b70394003405397de0e5c118809e807f2e840518595000e0a640538b9f0d36228c00f885f02be05d440d867b102e21345b280531146001c053881b102e0a6400f81750cf6213c0c6869b0352114403b8add11c200fc486899d150a1844568853f103100fe4518007014e206c40b8299003e05d433d884f0d3621343ee815f08a2217c03b805b120a244c5cd89bf09021eb40e78761172e00fc031405b80ee238456e8817000e016c40b88a31519016e084805d082a138a029c05300b6228c0038299003e19ec427878b0d9a09da02dcb970031014e00382990fba029c03b800111aa24344ce871f039e2954023810f045e042438484150822223c303805d15ae0f4201fc00701ea03e401f808502ee19ea025c30b0132073a00fc22b003d01260038053053210540b14045973e3cc4070404180ee1aec02e861d011d00ce4508612805b0a640ba8256805709c44cf80b30b4100a631686bb1731006e00d8595172a05d40038a1f144e043200dcdc71b6a20345838e1502d216540048e3f000e11441658b931a822c4c00d811d013600ec54582b9012601ea00dc00700120b2c5c98b07173222840148b950532165403b84510056273400d8055009a011c26c879501d22b2439a853f005a2e4c5cf869b173222840be8c150166048c185807517be081c27f8193033a178a016c04901161dfc04383dd097a100411280f10c5a01f200dc02b1d9238fc6da880d1b8e37745fc86c700762a2c5cc8b071142001c00482cb1726273476f898f1c2a35045898a0d02d20ae43f98029172a16547ae807708a20eac019820b0036008c35f84c511f61e545cf869b00823054059802d00ea1c5c7cf84ff1885010603b8b9f0b76263c3f987a11e6203745cc8faf02ea16540c880091eba001c22880490b9601047cf8755024a19543668aa3102e04bc42882bb1e3603f40a540418fe600247ae80070756010402289f3009500ce0158ec91c7e36d44068dc71bba2fe4363803b15162e6458388a1000e00241658b93139a3b7c4c78e151a822c4c506816905721fcc5ca82991eba01dc1d5889700663e7c016805b08022e7c79885bb01c2232c7d781311366238c3b38b0f1e3602b405f4093972a05d4003829915ce1e5410f84d880f73ebc5838b99005216545ca80091eba38fc22883ab075a2b2c5648edf036a2bec57a87bb00f61dfc513857c80f72e7c34d88a11c2a05d400382990b2a01dc1cc864d10923804132824d134e218443588690e6e02c42a389d700f62c7c0288f9f11c22a5c057408b8afa2c6c25d408797262e7c34d84ff1142062c06f82fd033a064a02dcb9900123d7471f83ab044a195c3168faf00a101262bd86570e7100b671f8077072e2e7c7988f1b0b760ddc27c802c806738fc6da880d1b8e37745fc86c700762a2c5cc8b071142273476f898f1c2a05a415c87f300522e540048f5d00ee001c56e8755024a3ebc32a86cd154622e40978e01173e3cc40d981ab0c723c6c03d85bb06ee0dd427c87a10f121d9c024402b973222840148b9502ea001c14c85950322002422880530a3a26d40ea8b93139a00ac003829908a220540458add0eaa049432a8aa3102e269a015c2c9069e0b7c0e9802b043208741a3842f085630743a28bc90afa1e543aa8817024a14aa014cb990052047c48688b90b2a24140198a25172d01260998064807b111c01e40339736001c22880328053001c2ca8b9908a224144868913173622e404e8033172d002648780070b2a11440498b9b006603b40498b99172e021c03b8b9f172a05d4003829901721b8c2ca824d016221fc004899b173611445218b2b0f6e2e4c21886c9009222bc014870d141e05e402d8607003600745d284a5093e2d240bd87b08173289c5cb4087800e03b45ca815f01262e6c22885950afa08b42fb8b9900ee2e7c5958b93086202e45f480868173))) (q (q (ReplayFast.packedGroup 6 0x6400a829902ea20345cb8dc70e6e039c450883300be002c545837711f6232c3c1805313ae238c0448767162624fc6a181050a3a11f44e640119736003478d800500123d7403b85ef00c1003e5cb8dc90406031a005c00500ee2e7c2dd8f311736003478d80a31c0200247ae8e3f00be01a41bb8a8b11961cc40484005960e2e540028127172d00162e78005144a205c0c14005972a173c002800b17260ca42988461005e0074009801711b5002e00583a10746001419485310b9e118446d8b9480172e7c5cc818b0d36001419485cf0016003c450800713e2037c00885cf102e01ca008c011000a001c26482fa802313fc17e81930eba01fc09c8199033618cc08a81570ebe08941838635126d002e2e78b9d072e002c3bf8420801700145ce819f17262e7c5cc818b0b9e0ca434d8397000e27c4005863309fe10442cc80ad077a0efc40b8be70892179442c805a801f0624002400b973222840038501001e2492002cb95024e001c5cf8b9b0016173c002831f00d608b45ca802f061a06b40e1400b844a2c92002cb95000a008440b8b9f173222845cd86f70b9e2bf43c7802f001a2e744708231045a001c610800100220e84290846d010604642018a5d0226241401b81590bf20c24349815b0352149c5a881c0800b028c0108817173e2e6c0068b9d0b763c6c7988edd0b4638fc7008dc700163b241d3865f06ee3ebc5cc88a11c2a00147cf83ab172a061457e88cb0f1e19c46da87a9101a1e840b98a3f1516059479d80fd0586009a010c461014600142e7800717520e8c1d08b95053205d42878049114e118c6104005973e1654002845703722e5200ec007019e0bea007c22517aa00aa002c5cf000e00b45cd8329006200f41cb83a307422e74470800501ca10c40d88b9b08620ca45cc853105e62b745b3836d064e01c41bf80c5127612cc56184fc800b00c401e8397173a2384016800f172e00145cc8b93115200e456e801d007a0e5c04b8005007d0076020803115ba2e64007803907ba2e4c01e8397173a23841d0802d17360ca40108023003a173c29882f3097a0db406284b3031a015c01285b4808307a41ee8397173a0e845cd83290042008c00e85cf0a6212f45b380710a462b0c02b81b1127500960a78024807f03ec08080a9173900e60518b07005a2e6c230800f0a6200f456e82f3072e2e7447084c3172e2e4c34d8b9911520e5c5ce8097003a001400384bb09661dfc2b18553031a021c3cc85e50ea600e44a481e904be2dd40ca885d155a184c5a8886c80732e5c5c988a9007100f605085cf000e00b45cd8b9905f62e4c230853105e6130c0408817175100e608a85b4806300c42e780a10182001c20a802d17361ce407584d3065214c41688a7b172900c60168b9b000e173c02c402d960e003c5cb8461173222840068b9d11c202842e7800714e205145ca850f005a0bec4538110805b143c003800f172e2bf45cc890508c200345ce8021003a173c051879d02be076416a8c21040e05ac11684fd119218fc0a040159b6a20345ca8dc7172e2fe42a289c2801f003c198833308c2173c4fa830b1609003e5ca85cf122100362288007172a0a640068905015a01dc2088b99002a01b45c9802d11462b74007822500621a6c5cf403182a61bf44dd400f80ee00340038411015a2e5414c801500da00b44708add17322e4c451804d001e24145d3896d13760cec46180410002012a016cb99002a01ec0068599008d00560038b95053201ec0068905015a16645cc801f00ee104401c8b9f002a228c34d8043001a168c71f8ec91b6a20341898e1502d20e9c0168edd0cbe028c70080e7000e02b403d8b99003e003c5ca803115ba104401c8299120a01dc4708b3d12fe28ac5578a8b131e011400a8f310b320e5c13280bb02ea06440ec881714ae00f41e1824b0a3200fc13080cd0b96165a021cba700aa010c5cf8a6f0d36241403b8add11de1cd44e089c713aa1814135894102162d82021ca55015500c62cc8b6d01762e2a016c039172a003c00380ad0b322e6403d8009003e0e5c20882cb06b20d6c1928a57005900560218e3f001a3b246da880d062638540b483a71a8604743638c1315161fcc5c98f310072001c5ca85a31f5e01ec0048397002a005c5f78edd0146263c0228031007a0992018c0a31c023b747988db5172a24142d18ec90b3200247ae80771c7e0ce43d487a10062238c03282c502ca014c05a8add11c21d342f78b3d172e37244bf8203162628ac3134043801e295c5ca800701460992016c02d00f60034482807715ba238459e894f14ed00b65b6848d005900f62d885ad001a3b2400a8007173201ec004801717de3b744c78b95053224142d18faf015a3d7400f8077072e10443d4855f0f420fec018809511c60b140298add11c206440ec85190b2e06840874039862638fc0068ec91b6a203470a8169074e001c0728d41023a1b1c6098a8b0fe62e4c1128b950b463ebc5cc807b00123d7400f8077173e3cc4537808d0e6628ac5cb8dc9006a2dec1018b131c02135438f85db011226c42728bc3008a00c447182c5026229640b28395016d003e0068599173201ec0078451007a011c01e8b93001e11440068599173201ec00f807712ee2b9c00c803900862cca023c0031726228c482801f00ee006401c8a550086) (ReplayFast.packedGroup 4 0x350c0018edf000a00041d58f9f1f5e002c0048f5d1c7e2e5c4e18a2700a22e52001cb9f000a00045cc8019172e2bf448284510016007c03b859511420d5407486d30126136430d80330006258c31f89690f1205fc18482fd084d00060078b97000a2e7c006800b173214f400f800708a216545ca8b7b0ec204fc1858001064a1eb417a88b905de12042598067010201bc0458b930efe0394218804e801b0364006400f801e0364006400f800a1d5453f400d80ee295406d812080172e7c006800500ee002c5cd8a711732241456e8015024a1b32006cdb5172a028c700801300162e6c0028e3f1a86003403c800e801b001403b85bb1c7e004c58380a31c0236d440680e718262a2c02f8b95001638545cd800d1e363b74398886f002e080c00e8ec90b462b743d08a3f017a0044010874d1b9100866a18e011626176c4d887cb0f062cca00ec0170fda001a00bc00b1736001403c8b96802b2e645cd800b114601dc538800704ee22bc40888130e1a0542009cb9b1732001c6da8249023a350c35d80e30e9620444098103173d002e0518e011b6a2034073801900261ea41d58faf1f3e2e6c5cc8005003e2e7c00a800a80272e6400283ab08a23ebc0518f9f160e38545cd800d1e3638040048f5d003e01dc71f8007173e3cc42dd8b951b6a)) (q (ReplayFast.packedGroup 2 0x34000803500522e5a000c00f1c022e6400688a300063b7c002800107563e7c7d78ec9001600247ae8e3f101600ec0a48a8b131e2e54028881710a5003e5cc800d11461aec07182a0801b028c0018edf1d9238fc6a1800f1b8e026c4e1803b1516263c5838e15163205a41d387f30019003e0008018801b) (ReplayFast.packedGroup 0 0x2e840058001062a2e64002801f000e1fb400d8b968003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040840000020000080140020000000000000a0084000000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040840000020000080140020000000000000a0084000000420000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040840000020000080140020000000000000a0084000000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 86, 91, 101, 103, 157, 170, 172, 183, 205, 230, 235, 242, 250] 0x4040840000020000080140020000000000000a0084000000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j14.mp hpred)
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
    exact (j6.mp hpred)

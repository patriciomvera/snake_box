import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee2e45b897)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63ac658ab)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa213425845) (leaf 0x11620c05803)) (.fork (leaf 0x16629451883) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822fc5789f)) (.fork (leaf 0x1c619c31823) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b22844c889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc33857) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1141b9)) (.fork (leaf 0xc217c2b84f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023c4778b1)) (.fork (leaf 0x16a2744a893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61cc31833) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xea1cc1a833)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1131c5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x110a1f)) (.fork (leaf 0x17e2844f88f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xb4561234)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 27 1 3 (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba16c2a84d) (leaf 0x121812))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14224447889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e635469853)) (.fork (leaf 0xfe1bc3384f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xea1541a815)) (.fork (leaf 0x16e2a4538a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13a26c4681d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1378be))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1f63cc5d8b3)) (leaf 0x3b85f0b015e2a85308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x10218428821) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ee35c63857)) (.fork (leaf 0xf21d432855) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d633c6584b)) (.fork (leaf 0xf21a432849) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x4e01c)) (.fork (leaf 0x1822844f89d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1111e9)) (.fork (leaf 0x15226444809) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbd5732e4)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x16e29c4b837)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e234467851)) (.fork (leaf 0xe21bc3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xda1a432845) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021e43a839) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63d479873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c63857)) (.fork (leaf 0xf21d439835) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc214426849) (leaf 0xda19426845)) (.fork (leaf 0x1d62ec568ab) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a232462889)) (.fork (leaf 0xe21a433829) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e23a472869)) (.fork (leaf 0x14622c41803) (leaf 0x125643484))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb8569236)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722dc54839)) (.fork (leaf 0xfa1742a84d) (leaf 0x122894))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de3ac5786f)) (.fork (leaf 0x340580a012223846010) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021c436869) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722a453889) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa324628c3)) (.fork (leaf 0xde19c31827) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e6394718a3)) (.fork (leaf 0x102a03) (leaf 0x11de34270))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1f63cc758e3)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe619431823) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13225c4a889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c23646b859)) (.fork (leaf 0xf21dc39857) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x20238440861)) (.fork (leaf 0x1da2c45688d) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d61bc35863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x73066)) (.fork (leaf 0x14227c48821) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19623c45883) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc157b2f4)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xf617c2d853) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19e27c4888f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21b43284d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12222408809)) (.fork (leaf 0x15a2a4528a3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1d432863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x114e22442))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2c45782f) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2b45582b) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19231c62889)) (.fork (leaf 0xd219c32849) (leaf 0x12b826))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2022043e841) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xb6565234)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ba1742d84d) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23bc678af)) (.fork (leaf 0x16224446889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235469895)) (.fork (leaf 0x1de1bc3382f) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xee15c1b817)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a631c61883)) (.fork (leaf 0xde1a433847) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1181f7)) (.fork (leaf 0x1422744681d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xce19431843) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1e634c59873)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d432835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb615429843) (leaf 0xea1cc2a853)) (.fork (leaf 0x15a2ac5288d) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de344678c7)) (.fork (leaf 0x1d21a432829) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x6604c)) (.fork (leaf 0x1c22844f899) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f63b4758cb)) (.fork (leaf 0x13623445883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbf57723a)) (leaf 0x1ea2f45c8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xca58d240))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae35469893)) (.fork (leaf 0xde1ac3382f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be35c6785f)) (.fork (leaf 0xfa1ec3983b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x10aa13) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x16e27c4c897) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be35c69857)) (.fork (leaf 0xea1cc32835) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xee19c2b847)) (.fork (leaf 0x1762bc5588b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d234464889)) (.fork (leaf 0x1d21e434867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb214424809) (leaf 0x5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d239464869)) (.fork (leaf 0x18628c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba56d236)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722d454839)) (.fork (leaf 0xfa1742681d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1101ef)) (.fork (leaf 0x1a626c49883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1722c454889) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca35462845)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da39471865)) (.fork (leaf 0x1021fc3d83f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xb255d2b8)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1c61ac33863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1422644a889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1dc39857) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61ec35863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2402803004003004)) (.fork (leaf 0x14227448821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13a2444688b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc357f23c)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2dc59837)) (.fork (leaf 0xf617c2e85b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63ac5586b)) (.fork (leaf 0x19e2444788b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1ac3284d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x14620c11803)) (.fork (leaf 0x16629c51883) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda19431825) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc2b837) (leaf 0x114621440))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc5382f) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2ec5983b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf61cc1d833)) (.fork (leaf 0x15e2b45588b) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21a433865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e26c4781f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2022043f841) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xb5563234)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfa1742d84d) (leaf 0xcd593242))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1a224447889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e635c69893)) (.fork (leaf 0xde19c2782f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xbe15c0f817)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x19631461883)) (.fork (leaf 0xd219c31827) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x202384688a1)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1be35c678c7)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619c32863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d42a835) (leaf 0x134838))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb215c2a853)) (.fork (leaf 0x1622b4558a5) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c6584f)) (.fork (leaf 0x1d21e434865) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5702e)) (.fork (leaf 0x14227c4e821) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1922a444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11d80a)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x120890))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15e27c4780f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x130830))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xea1a432825) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3545a875)) (.fork (leaf 0x17a2844e89b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021e42c839) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x16e2644b893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1d439835) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbe15c27847)) (.fork (leaf 0x1762bc558a3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d232462889)) (.fork (leaf 0xf21a433849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c460881)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14624c41803) (leaf 0x126645274))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb956b236)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1de33c5786f)) (.fork (leaf 0x13625c49883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xee19c1b827)) (.fork (leaf 0x1622a452889) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca354628c3)) (.fork (leaf 0xce18c23827) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021f43a83d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xb155b2b4)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd619c31843) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722644b889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23646b859)) (.fork (leaf 0xf21dc33837) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xea1cc32863)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844f821) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1962ac45883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11e88c)) (leaf 0x1722dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf616c2984b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15e27c4788b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c234467891)) (.fork (leaf 0x1da1b43284d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x15222414809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca19431845) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762744d893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1be35c4f897)) (.fork (leaf 0x15e29c4782f) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xbe16c2781f) (leaf 0x124818))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x20230440841)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a433865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1e23a4728c9)) (.fork (leaf 0x20220438841) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x11b806)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822e45b839)) (.fork (leaf 0x1ba1742d81d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a228448889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba35469895)) (.fork (leaf 0x1021c437869) (leaf 0x105603262))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x14227c1081f)) (.fork (leaf 0x1131a7) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a632c61883)) (.fork (leaf 0xee1a433847) (leaf 0x129822))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17a2744a81d) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d6394718a3)) (.fork (leaf 0x1f61ec3583b) (leaf 0x138840))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1da3ac728e3)) (leaf 0x1822c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822f45689d)) (.fork (leaf 0xe61ac32863) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x114197) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ea1d432855) (leaf 0x110619430))) (.fork (.fork (leaf 0xb615429813) (leaf 0xee1cc2b853)) (.fork (leaf 0x1da2c4568a5) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61b435863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x6a054)) (.fork (leaf 0x1822844f891) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1f63b47586b)) (.fork (leaf 0x13623c45883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc05792f0)) (leaf 0x1ea2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21742d84d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x11018f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b452825) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2023045f8b9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842c851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ae34c4b857)) (.fork (leaf 0xea1cc2a835) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d21a433829) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7)) (.fork (leaf 0x14227c4e899) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x15224444809) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xbc5712e0)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1722d44c839)) (.fork (leaf 0xc217c2d84f) (leaf 0x123816))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x114a27)) (.fork (leaf 0x13a2644a893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3746a855)) (.fork (leaf 0xe618c29833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x720dc1a833)) (.fork (leaf 0x1d22e454889) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ca31452865)) (.fork (leaf 0x1021fc3783f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xb355f2bc)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe619c31823) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b22644a889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1c23646a859)) (.fork (leaf 0xee1cc33837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61ec3584b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844e821) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d638c6586b)) (.fork (leaf 0x15a2744888d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc3d802fe)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee2e45b837)) (.fork (leaf 0x102159) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f63ac6586b)) (.fork (leaf 0x10f18d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21b43584d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x12620c09803)) (.fork (leaf 0x15629c51883) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xea1b432863) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22e44c889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1dc33837) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2f45d83b)) (.fork (leaf 0xc217c2b81f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1aa2744a893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762bc568ab) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x19e324638c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f4768dd)) (.fork (leaf 0x17e2844f81f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2022043f879) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xb4d62234)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722dc5a899)) (.fork (leaf 0xba16c2a81d) (leaf 0x121892))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3945686d)) (.fork (leaf 0x16224447889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2bc548a7) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x18e31461883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023846c8d1)) (.fork (leaf 0xf61cc3585b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1ea3946a8c5)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf21d432835) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c6588f)) (.fork (leaf 0xf21a432829) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x4f01e)) (.fork (leaf 0x1c22844f89d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1f63bc768eb)) (.fork (leaf 0x19226444809) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xbdd742e6)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x120810))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a233c48851)) (.fork (leaf 0xe21bc3382f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17e2dc5783f)) (.fork (leaf 0xda1a432825) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021e434859) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1da394568a5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1f62ec5983b)) (.fork (leaf 0xbe15c2781f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x13e2644b893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1d439865) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214426849) (leaf 0xea1942a845)) (.fork (leaf 0x1d62b45588b) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b232462889)) (.fork (leaf 0x1d21c434867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e460881)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23a4728c9)) (.fork (leaf 0x18622c41803) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb8d6a236)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722dc4c839)) (.fork (leaf 0xba1542681d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16625449883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021c434831) (leaf 0x106605262))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xde19c17827)) (.fork (leaf 0x1d22a453889) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca324628c3)) (.fork (leaf 0xee19c31847) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023e4748b9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021f43d875) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xb0d5a2b2)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe61ac33863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422644b889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235c64859)) (.fork (leaf 0xf21dc33857) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd219c32863)) (.fork (leaf 0x1da2b45288d) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x79072)) (.fork (leaf 0x1822844f821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1de3ac7186b)) (.fork (leaf 0x19626c45883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11e80c)) (leaf 0x17e2e45b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xf617c2d84b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1b43284d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1322240c809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xca18c22825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17627c4e89b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17e2bc5382f) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc214427811) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762b4558a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a232463889)) (.fork (leaf 0xd219c32829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc778bf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x2022043c871) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xb6d66234)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742d81d) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16228448889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba354698c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1422741081d)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c631c61883)) (.fork (leaf 0xde1a433827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2844e81d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822f45a89d)) (.fork (leaf 0xce19431823) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xea1942a835) (leaf 0x110619268))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbe16c2b853)) (.fork (leaf 0x1622b45288d) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x6704e)) (.fork (leaf 0x14227c4c821) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f63b4758ab)) (.fork (leaf 0x19623445883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xbfd782ee)) (leaf 0x1722d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da3ac728ad)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ae35469853)) (.fork (leaf 0x1de1bc35867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x118a2f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2744d895) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1021842e851) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ea1d439865) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe214426811) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a433849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd214424809) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1d239454869)) (.fork (leaf 0x13224444809) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xbbd702de)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f22e45a899)) (.fork (leaf 0xc217c2d857) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1121ef)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61ec39863) (leaf 0x1328b4))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d22c454889) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12a824))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239462865)) (.fork (leaf 0x1021fc3b86f) (leaf 0x139842))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xb2d5e2ba)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c31843) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1722644a889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33857) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023e440879)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844e821) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1d638c658ab)) (.fork (leaf 0x15a2744688b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc357f2fc)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16e2cc53837)) (.fork (leaf 0xf61742d853) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15e27c4888f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1b43584d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x18620c21803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ca1b432863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13e2744d893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23746a89d)) (.fork (leaf 0xee19c2b837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc4782f) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xfe17c2d857) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023c4748b1)) (.fork (leaf 0x16a2744c895) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1722d41c835)) (.fork (leaf 0x1d62bc568ab) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21a433865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2022043e879) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xb5d64234)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1722dc5a839)) (.fork (leaf 0xba16c2681d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23bc758af)) (.fork (leaf 0x14224446889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2bc53827) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a631461883)) (.fork (leaf 0xee1bc34867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x112a23)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1de3ac678cb)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe619c32863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e638c69873)) (.fork (leaf 0x16e27c4b817) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1d432855) (leaf 0x1348b8))) (.fork (.fork (leaf 0xae15429813) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be344678c7)) (.fork (leaf 0x1d21a432849) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x5b036)) (.fork (leaf 0x1822844f899) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1da3ac7186b)) (.fork (leaf 0x11e23445883) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11d88a)) (leaf 0x17a2e45a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde1ac3384f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca19422825) (leaf 0x128820))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1be35c6789f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ae2644b893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c4b857)) (.fork (leaf 0xea1cc32855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc214426811) (leaf 0xde19c27847)) (.fork (leaf 0x1d62bc558a3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b234464889)) (.fork (leaf 0xf21a433829) (leaf 0x12c828))) (.fork (.fork (leaf 0xd212422809) (leaf 0x20238460881)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f23a472869)) (.fork (leaf 0x18624c41803) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb9d6c236)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742a81d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1a625c49883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x107607262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22a452889) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e63ac71863)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11f637270))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb1d5c2b6)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619c31823) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b22644b889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21dc2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x610a212422843084)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc2d7e23c)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee2dc53897)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19e27c4788b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c234467851)) (.fork (leaf 0xe21bc35867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca19431825) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762744d88b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1141dd)) (.fork (leaf 0x1021e43a859) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x14227c4e89b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1762cc5583b)) (.fork (leaf 0xfe17c2d81f) (leaf 0x124898))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1aa2744a815) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x133836))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba15426845)) (.fork (leaf 0x1762b45588b) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d232463889)) (.fork (leaf 0xe21a433849) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc7c881)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x12622c41803) (leaf 0x125643274))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb7d68236)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xc21742a81d) (leaf 0x122814))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de3ac678af)) (.fork (leaf 0x1a22c448889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba35469855)) (.fork (leaf 0x1021c437851) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xea1941a825)) (.fork (leaf 0x1622a453889) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde19c31847) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17a2744681d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0xe619431843) (leaf 0x12689c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x117197) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ea1d432835) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf61cc2d853)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d61b43582b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x72064)) (.fork (leaf 0x1c22844f891) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15623c45883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc0d7a2f2)) (leaf 0x1ea2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc21742d81d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac5686d)) (.fork (leaf 0x12223c46889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac2782f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13a2540e815)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023045f8a1)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2744d88d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13783e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1021842c821) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16e27c4b893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1ea1d439835) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21c434865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x87)) (.fork (leaf 0x14227c4e891) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1101e9)) (.fork (leaf 0x19224444809) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xbcd722e2)) (leaf 0x16e2cc51833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xc217c2d81f) (leaf 0x123896))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea35462895)) (.fork (leaf 0x1e61cc31853) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x10f1c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63cc7587b)) (.fork (leaf 0x14227c4d88f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11a804)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1c61cc33863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1722844c889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1b235464859)) (.fork (leaf 0xee1cc2b837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61ac2582b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14e29451883) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d638c5586b)) (.fork (leaf 0x15a2744680d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc4581300)) (leaf 0x1722dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x282a1e2c7a50f522bfa1decf11099a3c4a1ddcf5d0ada3d7a1d8cf6d03963dba1c7c38f15c50ebe3f287e302e10e0e4928382873f2ae4566438f8d9e2e3c368438d953a2bfa1c5c0f702f90e263f087dd02e10dee1bd8ae0870f2dac20840f181e205c21c2c747142503e607c87768707248c0b8419383262b921c0c795172e1e5a1bdc6b3171e1ac21bcc777172e1dd2111cd650446359a1a7c361082d0c1e1838aec869312f45ac84be868f2bac19a8b5706610cd619a8aea868b1f6c579432f8396165a195cae5026614640c443298a32146c3ca4327831e1f4c3878706864b04cc25b432395e61f4c5448a6c8643063c387874d0e0d0c4e0d3826086230f8c1ef8178831b0634572430f95122a341c9430b88ce153a184c6b715c10c0e4b48302860f050c4a3830392da05f2180c6bb15c10bfe5a387f085fb245448c817085f7084459a820c85eb240c575414395da250c0a1894685e30db41b4816c85c30bac14342dd86760d040bc42db9f1e3e7a12fc25f1b8d0b6612f8dc485af097c6e142d584be3702169c25f1b7d07460e88ce285a3074467042cf83a2337a166c1d119b90b2e0e88cda83d307a466a42b983d2334a15bc1e919a10ace0f48cce854707a466641eb83d632e214fc1eb196d0a760f58cb4853707ac659429983d632c214bc00b195108161028c56852b081462a4293840a314a148c20518a1036e06d8c3683db07b4613428f83da30920f8c1f11831075e0f88c1683a730240e981d717f50a360e98bf685132a2432687f0850f1084208428595ca1e7c5c3879c85030dd40b6427b95d6145c13bc2c7065909d63d187150ef90186030816c84bf36ec0008dbc831306245724249936626d40b8424395d20c5c01f831e84431df45c0877a83eb30bc618808d8c9e023457641eb995a063c65741e99992332c09bc13715e1078e6728ce703ab055c3a48ae483a3335c0e18cd8839f326464b8c6d165631ba005c00b1926320a005c2210486081462c81e5189607d461d81ed185a07ac0e881d503c607a40e7800b1f3a3e6c5de400b80162f2a0e7c1cf17b107a60f48be283c7078c5f841d583aa30020e8c1d1182107ae0f58c1e8487316c6354221840a079406d8c7f190231b46378c5b18ce315c6248c37185e2c7c61841d383a62f940c18be683a7074c5f44205989a065462741e581b607d461c40db840a08840f281d703a6302c6068c0517f22fec5fa8be901b62f9a110c1f1183508160f68c2883eb07d40f881eb183907d60f68c2a83e3304c0018c1483db30840c38c2283d707440f28c0e83a307540e88bfe83ab078c0ea8bee83c707a40f18be083d307a40f58f9b1f322eea0f5c00b179107a60e78bd683cb07440eb8bfc83a307540e88bec83ab078c0ea8bde83c7078c0f28f991f2e2ee20f2c00b178d078e0e78bd483af07440e98bea83a307540e88bdc83ab07540eb8f971f2a2eda0ebc00b178907560e78bd283a707445ed81d303aa3e4c7c88bb283ab002c5e041d3839e2f3a0e8c1d103a63e547c98bb483a7002c5e141d197a2073e56e8bcc80172b645df400980122dfc00541cd80122df400541cb80122dec00541c980122de400541c580122dc4005400780122d340054005800a2c3c00341c3800a2c340034195800a2c2c0034003800a2c24003400180022c1c001418f80022c14001418780022c0c001418380022c04001417d95be2b6c57d417995ba2b6457c417195b62b7c57b416d95b22b7457a41659566002a0b1caaf00150586555800a82bf2914005414b947e002a0a4c9a30015051e4d0800a828b236c003414391a6001a0a0c8cd000d04fe4658006827b2324003413b915a000a09cc8ab000504d64548002825b228c001411b913a002a08bc73d000d045639d800682271ce400341118e6a001a087c731000d0406397800681ff1c1400140fd8e06000a07dc701000503e637f800281ef1a0c00340f58cf6001a079c673000d03c631c800281df18cc00140ed8c5e001a075c62b000d03a6314800681cf189c00340e58c46001a071c621000d038630f800681bf17cc00140dd8bd6000a06dc5e70005036600385e50009035e00385e30009035600385df0009034e00385dd0009030e00385db0009030600185d9000102fe00185d7000102f600185d5000102e600185d3000102de00185d1000102d600185cf000102ce00485cb001502c600485c7001502be00485c3001502b62da80088157164400440a98a660022053c52d0011028e16e800481430b6c002409d85b2001204dc2d70009025e16a8004812b0b4c002408f859a0012045c2cb000901d614f800080e30a4c004406f85220022036c149000901ae0a3800480d30514002406782860012032c13f0009018e09e800480c3045c000405f822a000202ec1130001016e05c800480b302d400240578166001202ac0b10009014e0578004809f02b4002404d81560012025c0a70009011e0368000808b01ac002404180d2001201fc065000900e60318004805b0184002402b80be0012014c05d0009009e02c8004804b00b4000402380560002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x13560c3868709a913060c184d688872bc45188a2f08861302202c18f080911860c3809f00e5115e0c38460873f049c22b4119831e053c0978118801300241cf4627830e0f9a1f4c3e915c50c4e13483128c4b2b8435a8b890601188e12c8b3704b91886325819510762604342454b91320024519899d1599151e579854b16de151a05dc1950175187e3cc8ae48c3b1e7c572461b8a962bca2a1c54315e515362a68af2896f12dc57846198f362b9230bc79d15c90e4e1c98aec8c0b0004457460391fa2baa2dbc1cd0b6d032e0658ae08c031acc57045f98d622b822fbc6b515c117d60ca86848be7251457642a180020a822f8c94715d917be4808aea8bdb063c08c439187222bb21cac39515d90e5e1cb8aec87370e6c576439987322bb22f5c1c30e7d17a60c38072818f031c57040c981922b82066c0cd15c10c5e18b8ae8805f060c0174315862a2ba216fc00505bd179e25c8af08a6b130457844bf897e2bc225ec4bd15e105360e1814c8393072429a418b83162b922f2c18f0e0d0c7e18f8ae8863b0c74574431986322ba22f1c1cd15890cde19b8aea865b0cb457545e194de2bca2efca7315e517765358af28bb729d457945d994e22bca2ebca6d15e515162a28af28bab1b5457145d3830e18ea2e8c6d915c5173e3678ae28b9b1b5c57145c18da22b8a14ec6d315c50a4e00485c0806f00dc57441f1853a0a4c6508ca3039e320c6448c7318b607c2149c2930b9a173c1498c5b03e231d462e82910a5a07d414781d70a7a0a345f98b1317e9173e1498c6f18e6316c0f845cd98da31cc62d81f08b9734543d58d168b930d84188839c8b8f25ec4c08afe8b8b01040bc453d8a7a301a1ddc3bb1ec5170e1dd8f6085270a4c64741f583ea30ca296c52d1881155617582ef05c6155450345bf942e28741c645bd9e7a3cfc2938af08b7707f45978200868738bc1a18e308b7335944138d668b6b39fc4b78e80812b2ba418b8095063116ce00281788b63368413f8d9e8b5735cc6ba8d651ace35645a48d508b3725f457f451b8a362bc22cbcae906370c7c588831a8b2b0ac457645938b0e02641034591841e081c25f804d08b9163e30b8ae28b03286c27e457995da0c442b8caed06c210841cd419183222b922b6c361082915965448a8d15da0ac424d455f882a2d74207455b945e117c5034555945e2baa2a8c2b10ad6126a2a4c96b12ce2bfa2a0c2ad0992127a067cae1019e2c44065453f8b0e081a25dc215041d122e3a6875302e10fde1fb8af286670ccc57542978ec21d8c0b841eb89762bc20f4c525091507960c185f683a31d743ab817081b70f841ee8afc801714fc2a081d103d207b466381eb0016316c06d8c63052e073c63b400b852e073c0f28c7b1922002c655454183c633c229fccf31a010a7e0f18cee83db0a7c29f8293192207b40f28c7c8a7f329c1498c8d19050a4e0f68c7918b607c60e98c5e83db074c06d8c6483a70a4c29f854103da07c429e81d28a8307d461a453f8a5a310a29ec53d15c6300c30b8c048a7b2bac29e8ae3180a1854601453d95ca30140288c028a7736b40038dae8a73379c0028de88a6f2ba46fa82ef1bed14ce5718eb907f23aea298cf33089a3cd21ddc3bb1ebe156c7ae43bb87762bca14acf7f039a3e02102cf8700123e220f2c0db18d2081429681e5188d036e14a853103ea036a298c52d188907d661781f515c20224618452f9bb62bc41648dd88477359411d8d668a5b30f40528c3e8a57325c64c86f90dee05f228fcaed06c60a941cd45118bf61aca286c17d032a05e2283c5fd0efd13fe00082e909fd140e55a8a1d141113fe15382a089fb283c5d38a0889f7191c3f844e59352138e50d8a0c89bf120c26844d78d1217ec2fb44d5923e190c31d44d38d0e1a240b8435d86ba2ba2268c8e10821133e78884d31e2503b65728799020203b40be44b595da12cc5d4894889672504576410195ca1124080879889630d7c1aa8178844b2b9444787250891087e1078207013205e4112821f15f912b62c384ad00c7018c257c09902f112b60958456895339fc740840113062bb2252caf314d62ea4539428186e20a0224bc54915e5123e44486ce89170b1c25b4485935626b40b84483884e2ba2240cae30da603cc23cc6df02f901a6574831f0486128c24d80a100d205e2239c6b915c1118e098820688c306ac039445f91ba237c0b8445d8992132c0bc40f395c61b4c07986ce88b709641318b4b10b111664a18aec88af085c1074063840e08340318455843205e2229ca1f05620c5a228c97f130a05f2227c1fb163607fa226c50d15d111263ca8ae488870b1c575443f95e20afc264843789822ccc25d422b9aca08ac6b343bb9eba3d7c1dd8a8b15d910be3ce8b830f35107e2b5839286630cc4575440b9a3634ba204cd65043a359a018c03115d103ee4a58aec81df03bc07d8170871b2a641c644078ac607fa0c6c6e10f6e228207ecae503262ccc0c640f981fa03e2202c7110e0d100e7a381c91e91100673f83e51d010ffe7298e6687fb3b1c0e28ec887f73da41fd43b187623dca1fdc3b11ee10f361e68aec87f3267c22a8aea87ef15345a0854284b7096c59f825687e31de4088877687db1d4455e8a0e87d3267c309838e87cf1a1c31d43d78aba15221e6c39716a60e621e3ca0d1762) (ReplayFast.packedGroup 6 0x1cfe576808307c60f321face7f07ea3a02385c2490e151cf62c5857d0e4d1cee57881eb16ae12fa39cc6fb03d51cde68a87b51a2d1cd62c4857b0e4d1cce69d8d428e6315642a745f18c220922228cd651066359a07bce7f08a23a0207ac0f701ea17c2397c2c5096d1cb62948ae48e5706ec0de816c8e5306bc0d8816c85eb2bac2f78ba505e91bf65788efd077a1a147848f1d0df9162e2c58af08df7131c37d47098e121792393c5d917621782386c81f0e191c6638c8af08e432bac1fc85ef021b184c57141079932325c083810d02f11c762f281708e330b1421b470b82e21c2c2f2470d904a2bfa383ce771d191c166e482b51b95039e0aa825681c3039c07085c081d31ddc074877c8e07285c50e8afe8e03122c50446ff9e7a14a479f46fd8ca214cc1d88653051a0fec15c46fb898a2bf237cc82302f91bbe3778af085070a0c57e46f7882a2d7c20846f58e821d140b846f39a8635622e9c6450ba51bbe2628513097d1bb6571899715c6199430985ce8abb15742a246e995c21934437860084cf099c138825c8db3218c36c46e79222243c57f405580b20154066420d84162cc410646db90be1b663a188588daf2bb415783df0735146e28d85170c051b560ad815d05011b4e10b812704211b463ac875502e11b3e05285ce8d9b22cc46186048d972b9451487a90c3d1b1e13c82628d8b180c2f7813f01d91b0e3a7874b02e11afe235846902d911fe4db8af308fe2bc222bc37508ad1af63ad8a2f140d0c6618c8b5106391aee10c809904151ae657086490dba0c2235bc85f0d6b1d4442c46b3832e067418846b1950a175a046c08d15c11abe59083988423083c59482108d5b1d4450d8a128d5715ec578447d858a0a8223dc47d08f605b2354c087072510de21b8af088af027c03d84568b031d442c046a795e62a0c4d485d68d4b1a442e946a3935e26c40b846a1918e181215ac2b515d11a767468e8f080239cc34dce551cbd0b5676d8eaf05a9193e7428e988c8f143473a46419cb639d231fce5b1cdd18f671a8e4a8c770a3c70f46399c12387a29dce091c4914de29d85368c6f35ac6bf46359ad63612319c2cb1aa918c669f8d548b6334fc6ad42a3854634ba29cccf71a1d078e0f18d088a6333dc684452f8a5e193c743452f8a1a191c738450d8a1a18fc72e450d85a618f472642d3856616c471b42b3851e14e4710428f8a1a0a3c15982d31ba114362978e0a851f100c147863b1b2d100e1f386391b010f9e1aa86371ad90d5616586351aad0b2e16586331a810b2e15186311a610a8e14c82cb1a390a660f182a31a15078e14c81e319f106364368007031901ce0c3807d037a01ca16dc35f1216244c1aa850c85a3249432081870faa19841f341d383a60b420fac1d3191207d42988c9e8533074c14c82db19150eee20183ba8cab100c32a46518ca2195234ccf0f1e451a5e7868f228d2b3c3c79046859e1a3c82341cee31df11a067718ef68cff3a9416c467d9cf63a4a33dce7d1d2119e673d8e908cef394c73446759c563902339ce2d1c8119c67158e428cdf38b4721466d859e385212fcd8b04bd19ae6c6825e8cd3358c6bb46679ac235da331cd631af1197669b8d4a8017002c69342d199120a620e9c2d103a63182168cc5d18e908167bb820485733dd4102429f9eee3dea146cf751ef507b60f68d10801707b40058d1283e30a3467d41ed8cba0a7c16882b903e207b4662465d851a33fa32bc28d19f908167bc820487633dac1d843bb9eb60eea32acf590775170e7ab85c28ca73d542e144039e62100a328cf2f080514f6796853c8a673cac29e452d9e4e14b216cceb705b10b5e75a82d687fb3acc1fe85331d810ff61fe8ece8c9f39b4323ce590c7f392431ece330b63387429cc52f1c0d0b3e6eb82ce859b375416642b79ba60ada29bcdcf056514be16985370a7237342978ddc8a7314e46f545378a6e37e212fcd9d04bd0a6e6cd829a85233664148453b9b2a0a3a169c63b05a614ec6c985b11b4514ee29d8db08c7735f431ccd690c6f354c31acd3d0c6734b4318cd190597341c151c1e319e90a6664e81f483c714c40f182cb054632fc64d829883c7078c6744531990e0b6e62e8c7083af2fd40eb429597e6075a102c2db040a0a547c24205840a3e3216dc2db0a620a547c14531840a3e2a201c4031e8a14c479d440388063d3a29ec53d1e8614c479c453d88063d32296c52d1e8214c479b452d88063d2a16cc2d90a663b1216cc3fd1da50b5e16b85331d850b5e1fe8ed085ab0b542998ebe85ab0ff476642cf859e0b542978de485ab14e46f942cf8a6e3802166c2cd059e14bc6f142cf8a7237c2166c5371bfd0ade15b82cd0a5e3782166c5391bdd0ade29b8dfc85670acc15b852f1bbd0ade29c8dec856714dc6fd425f84be0acc2d88daa856714ec6dc429b85b20a6c2d88da8853714ec6db429185ae0a442d88da6852314ec6da428f85aa0a3c2d88da4851f14ec6d9428d851a0b3c0f88cc3056d0a360f18cec83eb07d416682b3053633020fac1e319d5075e148852d03ea0a3c0eb828d0a7917fe2ff803715c118be75584291d510fe61fc8ae289af122c22f81710c1e135a2cdce7f1d0212a42cd41cd839a2ad4562462d830e01ec039462b884215b2314c4fd141e149c57545078f4e141a2b2ca850ac9))) (q (ReplayFast.packedGroup 6 0x239600d80150621238e45a894c91c32a242ec48db953e176223bc47508ee05b246cc7d10bad220e44187db0db1235e75082d686472bcc4da832291ab184c22448d382a62346024802e919f09ac1328afc9197232c57948cd93522a0c2ed48cb922e2a243e586e291931c9445d48c18bfe0c5a45fc91715e522f62fd86da91771c4c2f246278c86189a45cc72715e51e363d386188e131c7c3844471837e1e32237c46f08e205b2317c62f0d0118567028e0c83fb0d641ae8afc80a3014430a8ae48097012c02681fc91673a24458c87f1d3a0ff2457c9d11e25069668a81a51a2d016602b805b03f9014e029805903f922b65708309170211ca3c5c7a70f1522ae4428858822b04540be48a9803a006c0838ae10dca2b8a2f1ca8f0bc50d76717835d1c61121624288b50c090d667188e2f06b22ba2453ce2f16c638c2327c64f05a9186e579854516da186a2f7c6130bdd1cee57884cb02561cea452c1d1140d0bbe17e85d282170bbc57441058df60414085845c845735646b742038ad6021c101400991320022111c22b04462bf222ac21708a9228e57287a30e46185a2a4ca27145a15222a3caf30afa06b42a3474580660c5a198caeb06662d5419846118c221d143b4c5fb03c911463b4845102f9136626c8afc91431d1426044638b0e118a41ccd651072359a44fc8791de52276324817c91372bc428c84b689b7136c5784897916a05c244ac3d516aa0f4a157c2af02f102360e28afe81130224046431b80060fbc0bc409d95da22d454180fa812f025c04e831a8f132ba41588068869b0d3457e40f181be04ec07846af9c3238ec70286388a3f031c02980c886c72b944408788854b0d8c15286af0a3d11e636e847891272ba41588505062d222e571829d17161732033c1f900ce07f23f6c13703d5049609285ec8147028c0bc46db8e36286c3bb458f91121b6a028c0510b1e2baa3dfc5050aa10a5677e86850ca20ec414a8f091e3a14cc32983fb157e1fb237fc1cf19051bf62ac878c87232bb404383910ad62d941c9467f838605f22f9caed0f7e17ca14ac2950df918be317867e85ab1bfc31782d48a5b0a5429643fd8c5e0ff232bc5bd0cad14de3828536851f16f438281d7051e389215bc705056d0f9e2de81d707ce3612166c705059919b6382866c83e316f40f841ed8b7a07b2286c1d70e0a16f42868e6e856716f438281d7056518ee0eb85bd0e0a18ea319c5bd03ae18ca1aac5bd03ae0d52169c1d70b7a1c141698e4a83c7075c2de81e2880716f40eb8402910f075c2de83e71afd0a8e2de81d705450a662de81d70531073e2de81d7039d0b2e2de81d70596356a32ec00b0cb9191e2de870503ae191a328c2950ca10eee14a83ba8cab0a5432a453d852a14f2299c2950a651a0e37f86828d031bfc34042d78c5e0b5a16cc62f1d4e0b6243fc6ff1dbd21e637f8ee090e71a34347817090e31a34347824890db04c42f6486b89de11341e3486990c2213a433c14f02a605b2432caf10266083a42ec15b02ba05b242dc4091ae5211e57180d50c0e120241ec5070bfa1e9c4234839907a20e40be4853888a103a427c8890eb62162164c2c915e1213648e891f02e1212e3bf884797261de21e6caed06c20c441e648439c5e0b6c718484195c2109c41fc033018d20ee57480330631033e5708269019d20de2d78abd0c4520d617482ed02d90e4657680870ad60e42419caf30fb62a7c2ee456d884615b2418c2690c4520be55e86bc905b0ea41d582068dcb32643728c9690572bb472b840103a520a62c381330411209e2d482e0903b1a8c0b888b51395206e0eb85bd0532102c15185cb1a09206619e833f15f9205e16e82bd066d033657080c916360332100c0810432080240acae504f204cc0c841c18fa2070413c82609023380c706434f88460d3a3dec7bd1a29202e71c8e3b0686380c31c47f58762194c1fd87ec8fe716bc2d284a489bb137457847e985d61e762138387870e104a005c5bd19e61fa400546ff9daa11fc76b45bd9976048c65e42958b7a2bac5788f3f0dfe1e720ebc1d70bfe0a52317c62f15d11fbe21a8ae08fdb3df410247e983e207b23f3c5170a011f7e57882c7007b145c25b4031807a00c401741e983d22bc23ecc9db13b205f2294c5290a32282a3ebc5290a322842072c0e501d61702371caf3153e1c9a370c6e10dc62bfa3dfcb8901f51eee5758ae5145e184c0e886c4807700c401d802e8f6f146428047b58cbe189a3cfc44515d628bc390479d945e2b923cdc44d09160f1a161cae10dc221ac18042a985520b0a301caeb145e184c301479995ca012457285250266054c0c4470b82e2074438f870a85870b0c15044358f3210d4574479993162bb23cbcae30cca0e3a1c0c38115c91e56222840e8f1f2b943d187230c3901b625b84bf057e01b40bc428595ca1e8c39182848f1b15f42a740e784f2039a39ccaf10b0e1ce23c5c7a302f91e263d2861e8f0f3c7478f83bd1df63c123c2c2ed05d21caa3c1c8b10c091ce616487388ee73c1478c41a39a2a068c68b476b95e204a426583488ed335944188d668ecf172c682853083eb142c0fa476585620c520fac5670b6d074e72f8e731d11073e0e981cf03e91d8617682e90e511d7e71c87599c1a388a3a4cd150f72345a065c86f051100b6065802d018d) (q (ReplayFast.packedGroup 6 0x15720cac19502f92706095814c937f27f450185d6937b0d84170498d8502103a429c37710a523b64c98afe8e3b050c07a817c8e0b10840a146eb814a1352329ce7f07d63a022dec90b02f9075e32781d70a5f100472a42d58ca60fea0ebc6eb18b6263438e82d50e0a075c2de852f1d310a5647682949037263462d881a8c7b1bac31e428f931a316c38e828e87cf316c4c683e68cef1bac33b43ff8dd60ffa286c6eb18b6263438e850c8c77316c4c6863a8c67316c4c6863286ab316c4c6835483c7316c0f1440398b62634201488798b6263444342a398b6263415141cf98b6073a205c98d08150b2e4c68c5b059519764c6865c801726340058d371a99191e375898d18b61c7432343b191da0ec21fdc8ed07f526e63758e4e936f263469a49b1931a34ca049c6eb1ca101de04980770bd126be2b785590bad028618f8243014211523facae90a2a117447b82428df3208437c42d3932e180a159c98d0dd6316c159863d132a0b4a3ecc8ed0caa1fd226dc4db032a1f62003c00715f926b650d87511411269e26d85e69137161c44d40f38c2603cc36249a595ca184c517861e8c6b18d414849a3826e11224d0c11f03f1267e44287c50d6d26660998210932b38644538e1a91db2bc47b285891ecd16ae6af85aa8d671acc47680da84731b444448858846b08e411a8178931f042c207844515d62b8c26f868b15c1186e0d9861a931b34a40da8d2a90b735446ae885a9317109c208496795e60dcc2bf84a395e6259c2a1449f89462cbc24f49838b5e16942ed4981913e3c224bdc5ff062d1d16219874492f300cc22949778c6e14da039c09f06ce01ca4b9c63f0c9d25be158849892d735941138d6692d323dc20b439188660e4214ccc5b15c6320c37282988dff316c37f493b9a8a356449d47318f62389a2d1c16d013e0f3a236c46d0b460dcc398496796ea125a117c2dd045e20624aec445083511ee13f884904b5046623d811887232bb415883908a830ab42a08b2f094523de20e88f68cff0fbc4bf867e855f0abc188817908ba0b7a258ce2f096238c24acc2911ade360a267ce2f099e38c24a9c06b02f1254641588b0929b0e4c02b839a88c72bb4326846285231c7414845378e3a14da14dc71d053519ae38e866a84bf1c7412f42b38e3a0aca31dc71d0c750b4e38e82d288c72bb454484588377118c0dd467f8cfe05e24a5c75b1112187a4a4cab515721b824a3c27904ad1c7e38f85e502221e82452ca2f1149130e09984c2809f0f6402783ce928b15ec2c485de883710841b0841a92872bcc54489170bc12416345886110b102f606080bd15ca184c48248bb935a22ea4a0c121099612823c6c5b51cd51cce6b985ab0b721cca2a7c3f501ee000c22e44dd8ab215ec1b981b30a9d07e62b581f889b7136c26e81788c172b94305878c927f34543e08d16927b2b9430988890201244e71789131c6124ee2048d6e822b03a408a877c8ddb1bb44478ae29273182c3d3861e913b22745764935800a05f2032c7d10b1d00f6578803d0a2e019429a4933842e07fa496c0a50415173e33085ce913b227418348fd95da25a447e403d807a2bc23bdc7a30ef524a605b80bd0e821c44392869091372bc4099889a924f086c10a8afc924304dc105491b8fa61f540b845eb8e2a20843d185ea92230ddc2ee487795ca09e40aa832a88e72b842398b810d711c766c8826f1b1d07b643b81ed0de234320f6c1ed1a451bc668a8d171a0a2cec68146eb9c8e0ddc72245278a4e2bc2348c6a30e3902ee37586f102f90166348869302e1014e09881ea8097014c02c804b0175243e5088b99140d243657881e90a4a0b1c484cb730bcd241e57484210562090a479c361088a23ca086cae504fe043430f442988522ba2479c2e311e5241657281d108911b1e0d386c68d6b2af4442868b0d69240e345885892033a2474585b51cd618fa186c30d067123fe5178384825b1e8c38b877c813b04b4576809d1506050444e845880a3014457148fd916e17ca475c0b911d523e622f861091ef109457e48f584d20962479c421083123c6426848488e72b8432486dd08e523be57189970f2d23b60cc81a1062123ae24584c091d3359411a8d6690ff2bb41cc8b2107351c0654188788c372bcc2ac861a8cd3286c38046638cd2198c6b28d671aba35445a4487995e6175c5cf85da8d071a4434982488d03047c08c45918b222bc216cc2d90d050ade16c868085230a4415b487783da3492341c8790d050ff643c8ef4859f0ff47428e9e859b0b3438282cf1c2d1ece1668e128f630b3470843fd87fa21fa16bcea305ad1cb62008aed01ee1ecc3d8859a8a4f149c5758a350e5909be137887715c12076541881c80db01b45784485817e1212177c0bd05dd239e06089b308be0ad430248698d1621a23cdc5050f3521962d4826902aa1b1a154c2f306d20aa2354caed0ad61aa2004ca2d0011162e54f858b10c9211e069884691432bc45178aeb058e149c25b4721888a0b8c20b46a5888a1c82322c505089a1d4427e44ff8f9e19143524097812e2ba226cc60d1141133e48584b1122619fa230cf111e26133c26c4431837a0dd423041f5886207d225cc46906e20b1427f408f95e2023c05084b88f9b1f34387874b0bc90c6618c8ae88f7b1ef468b45398cae14e2393c72715e5) (ReplayFast.packedGroup 6 0x1d841c3463d810a172231dcd1f136118465058bad140d11f641a847c8b470a042d1460195e626a438045c38132084a2dfc10b01f1152e71c89b88a872bcc54487d50bad07de04081f68a5f0b8c3ce451b838602ea28ac351124d143e298840a89ef021c2e444f39cbe39ca278c33b05bd082659e820888b7116c78944eb88163512274c88911a90f56205863086230d8418883d489cf39fc74083f509cd0fee2e183fa89cf261433f44db86c2105a263c9a3041512be71c89b91cbd12ae40589b8894f08d4002845087b339cc45943d587b20f5415d84ae890b360c14840a3881635146ac404f87b2013c051447b98da2b845718c830dca18ca239c5330fb10b062b48afc85430b04150446d8ebe26e2201c4030a6d116e27384e902f10e1678884db1e250ca655e89a90d590c5e49c8ae48593398473989010a5e3a220f2c05902e2183c0f2402f806600ba12cc171039b198427f41cb8c760acc31e81c58686380a0a0c6390c7904f60a0813d01f503fe3e387c902e103e65748427062d03ae5798a8911b102866b282291acd027604e8af30366027457984f109e60dcc2a1857b15e10276050809d0d162b8a04ec1a709ee13cc12d827f04b20994135809d09ee13cc12c826b04b609fc578851915ca1d1c28b8aeb0a2a143c27a8ae30c260ca409b8587038a03ac1bb840f08760fa4493892c81d713cc05084f704b62b8c578827f04b21464572851715d61d1c293810d0d0e184c19486890492286c07f8a8309e613d409f826f143607345788587026e13c42758a03157203ac16481eb094d03ae50d80a10a322b9428b8aeb0c261a24132826f0a2a143c27584f50a3612144c984d3078a03e40e580ea81ff284c22f80ff08d9071627a84f109d6129c24f409d95e2146457287470a2e2bac1428515014213c427584f509e6149c57186870d12184c4d282250f4e134c22f813f013a127c37d843b08261074574409d909a23c457489bd0139019655e8064814313d405084f3139e13d405084f316d6272209fc9cf16d62722077c6d300c5029e002847881430284431826f09ee13cc12c81a68143069c4e980a1123e0ddc38287b715c61d1c27980a701de029c4e980a11752247c1bb87b715c61c14309874713fa280c22f884f15e213d427b84f30a4e14642878515128a089422d825b081e09ac13f83f90876249c05e86cf124103be308884d04921c24077813f13b61ae209fc17d0dbe1fa457440ef95e213d42798517081e0fe43cf813f0c05029e4e980a1123a1edc38284f109d613d42938a5f14ca029c57184f713a61c1427980a1123e149c3db87470c26117c07f89d908f61122053c611070a0e2450d849f094e2bc2050c1a7014e2b8c27b89d30e0a13cc0508abd11ea11cc55a8ab914061edc309874709e213ac27a852715e2145c28c836301de2b8c3db87470e0a2ba427b89d309e6028455e88f508e627b44e88a030c222ec427584f5150627540be88b70d9a180432181710e22272c4de89e881df127c26e84a7111e269436586c513260f141c68a7b1171029e05089d3149e2b8c27b870509e62af447a84730f6e1d1c4f689d1140618445d884f109d613d42938ae915e21464053874713a218444ea817d116e180436680ef0eee272c4608145084203ea053c49f094e223c1c488a302fa230c3c140a18142274c38287b715c613c427584f50956184405389a904922bc424f86430f6a129a053c4ab01421edc57187050c26274c3a384f109d613d427b84f30a4e0e1450d849f014e2bc428c851509ba131c25383630bba116c2df81c5119d12ae57189d30e0a13cc3db80a10c261d1c27884eb09ea149c4fe8af10a320d8c236849f09ba129c4df85dd111e2a7454c8a7f0d962bfc3708993111511b635386ab08d9028627989db15c611cc4f189d30e0a1edc27884eb09ea2bc42a585150a1e2ba457186df08e6274c38284f109d613d446e88df0712161c05088df11ba27bc4fe89d30f6e1d1c27584f5150627540be88b70c02278407788c1139610844f440a1893e131c25580a08a9718442a589a91366127c1c484a68a971d1c29386130a320d8c27884eb09ea13cc1c28a1b142e287424f84dd094e2e7c44788790a961b1453d88ec894f12ac26384a70a2a143c050c0a10d7609c43fa49e9828a17ca4f3ce2f0dce38c24f1c4f109d613d427b84f30fce2bc24f0c9ef11ba237c07787768e0b13c427584f509ee13cc57587e715e11b7e2fe86df0c491806300870511811ede57284eb09e213d427b84f30f6e2bc24efc9dd02e11ad63ed86b493bb060c26b40a18422086c05049db8fd22ba24ecc4eb09e213d427b84f30f6e2bc2050cae90422085447b80a08bcb1c942f249d58e8e286c09648f9816a23e24e9caf303662bcc27884f306e6150c2bd8af0912311e4312487d90fa224438149d18f4e17f43bc47bb87f22bac5718ae503a2184c44783e9044a196422f87ba8ebf386c5758ae91c0a0d0c3af4135826a180a4e7c43508211d5e3ab87251175272621a84128d4322d435049c787ea05e41f7ce7f07de3a02405ce1b15d6383c711880a863739fc74083f5063603da4e2c6430f69270e47e889c92f722d42f9458d8b1a15f42ed42359aca08d46b3484788f2211c30385d1971a1742075cae911ee25ea071c0e301d6187a2aecaf306d6)))) (q (q (ReplayFast.packedGroup 6 0x972434cabd10d103b6571838f0cb603b225ecaf10a6a2cd425e47c18f821de24d1cae308f205f432d85cc891f2b8c3068693091d1aa657682b10d511b6e041810988ba127a082c2f715d5040e0828109020611721c9c86f0db501f6576842300fa0e4a4bac72b04ad25c60c880290311257604283e3072d17de2fb8af2908321040b6494d935226b24a5c8630e8620f22fbc7af175e20ca239cf5108e516ce57983730b6509ee575844504f50c0631283010bee022421683928a1f340c5728cf30b96143a4a1c97112ea2bfa489c32b032200a403648bb95e222ec0bc403d95e20b1c01e44858f6e1212481ce8b11611d76035821086b7085c3ae43578b2e0d4e10b821906ae0d4c1ad817880d3253403448d190ce2342399cd4310b6357c39948e18f56066c57248db85620e72466c45d113705e422a89c083cb117c0f247b78dfe195c686863b1a8a0b2c3db840a88eb2bc416284751135001e0038e7e910f0594370429186aa0a423f7cd51110d0ad615a80fa885b10b43f741a380fe17a204dcd151a2e172c57281a30135224e57484211125230e3ed85dc886f2bc435f84368d5b16742d08afc88e73bf42398af088171bfc32b8d0d0c7614c420586ad1a760d5420486349177117415e8534915f0484265849c8bb72bcc54185da9123158c19747138da60a0c38946d9826614fa025c6710095178e44486d88bb71a8c2eb4371910a230a1a6caf30bae176c0da858a869722143ed884685430dc415042bb8aea083a141c33b057509ce1ff8678847728842f1422f86760d041174235857a179a118cd651ace08ec11a823106960d32119c273050508be119822e85770aec19b43f195c21a2c43183f115c2218c448404b88aa012c0bc44c38b0e130a42bc5cd17221702261c2c7098521560978280908f218c48147af95e61f6c46d477382aa16a4280409b833605e2045c09b0116179a3b3caf30fa2238219cc8cd15e50bf60bc82dd04b3010c19c423795e23bf41de877282b30bf412c415182b20542119c237046605e23aec12704250ee64578f108097020402543b587720ed4196422b845612123aac5390c761d9c4764671842e19c2389c0630663010c1a0833082a305440b646718242113a0cec197033a05e22d3c5a7157a2bca228ce1915d619d43388e2f1c62244c713890b0f62114414dcd6f05351a6654987130d3222ea23ec47d02d91c2641184fa8ddb11fc503422d845a053228ac85510ae281a179c6ff05e5143671e809287e725dc2dc851483af14340eb42f38a7218ea150c2f30541001e74083f3000d1b4621387208d732bac70d83430d710a7e50883c70eba0922102c29f0409173e5728ae30c26265c2e786ed044a0162148c6350e120a422e7c8890eaa1b4402c85ce8f5b034c42342d785920b5a15cc7b31c4d0a3614682b881c7038c0be455d8f5a1ebc57f43d78aba2ddc1eb493b906a202a2a2cb770a891a864d586a09273073c29849299c7a23e2490c42108210f5e1b583d687f73bc47828f1f0a660eec14683fb05712456085838691e325dc29d44bb84e212ea477c54b0fb2244c31c883912ed14b65718613111e23ba1fdc3fb0a5a3c641de46ad9a76350c2d886ac8fef39e4746454788ce15642a345159a760d544bb840886af249c1ab8514845f08bc11688188d331fdc3f8447387fa3c241de8f1d0d3211ca0e3c6070c3d04660e3801302311ad605c80c111e11a0643186b48cef03043ee89288cd716a43f441af88d606bc34042cd8cd60b3212fc25f059919b6335866c8763097c336429f87620a7a146c3b10519024e04986769203024c73248f98126398a0f6c1ed136d0a6e6c4829a91db34844d845898b122bc227bc42309ed23ae171895c8ca7194c579470b92361c2a36fc6df15c11a8648a86a091cf02dc47c47458e8a2ba244dc89b15e10b4e1698aea89bb119c26e48d992962b92432c5af082102d605a88ea90570f8c2c38361088a026416383da85df02d4177410d84f204323abc0bf11cd0a961528aec8c6f069c43245378f8e1d5a154c46905510d261a48af085930b2441541078c6e14da05dcc99192e02ec08345e39312178a443c8870a6d116e22d8f1091871f1442c488b840e0134107484f9ade18d23dbc7b71275145628a8454908f2b8c06a884690170dac14343e7930e2bfa148c3e7052111be23785448ba3196c2fa448195c611e42e884808feb102c2d841d39caa074a31bc633081218da329c91b1285166e1268253040d001e32980070b351f6671d89b88f2b0b8c3ca47c995e609243af47bb88fe119c3af47b78e1235ba3dacaf30d5621e23cfc3610842105a3cec8f31ca90a5633c8e7705290fa632f87ba817b2b9444780bc87a32b8c44783e880b7016c1e8451b9932325c28d81068ebf2bcc55e80ea8e2316bc2d285d715122bca384c5b91aa11c0638085368177001405d45b395e606fc2d284a283a7074c45842299c32388a113cd651ace20e411482270b651c161fe8f088e030f5431b46bb9c0a2ba45758e1b068605022dece2f1c62244c2de46af9372229c35744dd8b4a137235cce230a951ab62048d6e817b1c9405e461b95e6119c30d43eb9cfe3a041f583f315f9186e30d8af28213042408246ab93660e244e28248852b3a3431788d7113e0a52343c3e915d519fe6c3829a8c87) (q (ReplayFast.packedGroup 6 0xd2a0cac93f03291e0655e894c85071114141472f9a76102420143ed94360fb22e6c2ab01dd0a76571829d0b9a02944b7470d8c1a0c0c4bd81708c93192457246d7957a2bca324c52503110cce16e82bd06650e4632483908d0f01442938793031118d638d87808bf318cc2048634815b02b457945e592863a022eac12112650c4622283108ba32bac17189b08a07254c10844b58ea2211a259c8d515c9049628287e6823b04740924475889a1414507442980720c7220cc56f0aae215a205c2b10ae1101657683610dad0276282809d0a010e4636e896d0ba1029e0538178871704cc2c84113823e21b2071c93d01c5044608881130fe10de63978af086171bd42f242c59c46082e2a588af1c6107be050883882a32b9457881330a3211d404c8151122505961c88aec829715ec1854145945e2bc457282c50649046e0918378821f027c36c40dd95d20ddc10587cd01ba247448f848b1352286c50686690b5e043c4c5879505da0ba45758a2f15ca1ca4418410f8416247448f89a901ba19a42458a1b141a2b845748ae3021e0bb4171876115d6135c517818f15ca20d441b81ef0861043e48e820b123e26a406e86690b5e0ddc5708ae915c61c6c3268a5f150a21bc17f80cb0916286c506811b10ca103c2698b8f085a108422283270bf22bac09b810f0bfa28bc5728145116e1be4464411b923a082c48f89a901ba19a42d7837715c22b8c52f871b01962ae42458a1b141a140c542838b085224ac4c3841913960fe4222814b02ca2bac3868aff129228bc08d85d515ca2bc40d380a501bd0e2e48e820b123e26a406e866915c22b8c52f871b0196193455c848b143628342818a850dd222b42fd8691021e11e445b89cb0296221a0a2c9cb096a05141c540df84f21b6206ec91d123e082c2458a1b13520ddc085840514be246c27e80df01ba2bac574844511e9101608583770fe616bc48c87f30b5e042c48e891f09160ddc38d8a8515c221bc32682ff15c61a1c3f98ae10c9a21bc571871b01962ae455a8a1b13522a144118821104a214c38d8ae10196208441187f30b5e0ddc326886f15d22b8c085891d123e122c50d89a9150a219420780f1171e10b4202842107f2102c2fc87fb01c205f445b89cb028a12ca429c6df02fa22dc4e589cd0e1a1b844294687834e1a1c1bb810b139d1a1e1bd80dd081e1a4409b821104fe09e45728af10d0e161c496491993162ba2429c98711591fce085891d123e082c2458a1b13520ddc27e8aeb088a105c3f98405885a247448f848b13521c6c202869101e2037457484270dd11fce1058a1b123a247c24589a909fa04dc3f98a1b135213f45758a0f0a4e2bc42c382c71142179c5b947f395ca2bac578858712191f361058a1b13521c6c54287d110be2af44d6858107da2bac29387cd026e1fcc17f893113962bc42c389188fe704dc222810b10be1f4448e891f09160ddc42988130fe6103a429c10b157a0ddc429821104fe09344c7885892330b1c26685e690a7094c42947cd84162af44d4858115d611144d6810b0fa2247448f848b06ee1c6c3e6869101e2037457488f5882e109c21686e8919309e40d382108d471ca447a420b9232082c57281550b52096c13c420b8e362ba43358ae110de193454285a915c6270417f8af1123a0ddc48f86f5041619ac57082eb016e060c34485fb0dd210a420c844509ae2baa105c84d0d461a4446481370b0e069c10588ef014a157c343c4450d0d27063358ae105d624741bb891f12361f4c0c186890bf61ba42148419088a135c57549198b520ddc48c890b15d124665788ae1157a1c6c3e8885f150a193417f891f123a1b0c571885f0fa21a2c45589050bc609fc57281a7133120e641c800312d605e22fac64b0be900460198010832b1d240ca809a91571f6c45541d58ea21d1c0ea894715c917163a381d50ea22b9413c82608b6f147c2e2831884db09b42db40ad93522462055cae5145e0c5a037c06f015602b457e495d92a604a40bc43cd95da108c1e6494186ca175a2edcaf3123a176a48cca8510ad1dce175877292170bac4c548ef84fe223c10748d1814a19941054817902e05e2104c209040d22be2a588ef121638ba350c7150f721dfa2a2c8dd0d41125e5798545092d168e2c385a28b3f167c457489395d20bac44944e184361382457c44705251386270832e8f8f00ec0b6427b95e621340754105820a09ea3dbc01d002a069c256450f8dfe143a100c1a704d20802389c94116a222ba37ec1ed19e607c234cc71315d5102e3e3869885230a44205447d850211f214bc1ad0df9079614b81e485470a8c3db401180222342242c2a3090921a63e8886890eb257457644c38a4a130a141c28315d5178e34585e286630cc457543d787ae2bca42bcaf30bbe2eac2eb454790ae2b8a11dc875047507362a38af2823324640e6400f801e04622f7c5ef15d5006600c8015013526fe00f801b0135138e3a384e292df09fc442820685572bb415583df10fd15962b78a890aca2bb45b9896e864b149c57885870649062e293818a80eb2bc42c3843e80c31d1c1e3402580ea0094030432d866e00ac19648c381b621fa246c8c315e507fe09081fe890f123424388c093731c5c11049b78a4e283a4d8c2dd0669254e0c8897112a50cd6575833516320cda4d5c26f10c6) (ReplayFast.packedGroup 6 0x134421d844705d20bb43c28af1028a04cc2c38999030e20b435f88670ae21bbc03782628a9b15ec233854c86130c244428ae286132bc457489c904fe2b8c5c886c10d92015c571864d10c22af426a8145021604fc1c384270611272628c84650a0a1dca4e2c817097924861b08920828b2bc42c381330cce2bac41c890f0d0e054c12886d9013e219c35f814491c716241cf806289db11fc276844d09f9236e2b588da8a23247454188e2816f02dc05c85109383340c57288d503c61bc24d8c4a506a91c066a884090e0126b66ac8995881225624c7ce7f1d020fd40a08985099d25f61438ae892f716d47358e72823b047421f817892eb0fe4362445989ba2bc2216c42d084211624b5ce0f0a7508ce119825a929f17cc2e3817c8d631ac4579494384c22ce412e48ed9e22275c78942c99cd60b222dec5bd15d20d0c57544b189622ba2456c50d0922024a35acae902f20b742cb457f95e2132c2bf45b395d611142928277030a1a622cbc427128515fe09585e68aef1384277c2b105da1d12270c16d0d7e047c2a844bd925222b4248c9951c450f6e4a786b4802300440b6436795d20cec2cb41a3813e0d9c0d140c584de03142fe837a854315dc270405795e615fc2d9403195e20b1c28b82f708ca12f402b845d15c6111419685a90b0e1f7c09b866715ca1d1c517879509d209fc1ed84ef09220a84018897487b72bc428b846505ee16a428082f7088a1b542d4840e80630574018405781322bc42c3896b088a0b1c02b83db06ea23b4574496b95e210c457488ed8b52119425c885d02491bc62e584ea88832bac19e8441066d00a65728155102a00a443b42c18ac60b0231dcaf10266161c48645398a7218ec47686f10a611b1e43382690d8d257622b8834929b09fc106494985ba250e01a831892671e640b649318fea2564204492d99e607c2495cae319061b940f1492599e6073a48cc44505c61e7a439ccf30c610a0e57582e3050512f657885170979144643988630a21244e2e3878a92031d0442d44f18a620f52203cafd124e101a250c2ad09e112762508b51093923ee6a8840911f3356414d46678cce2bc2115ce0515d224a445688431c4626fc4b58e0d09d608aa0e7c1cf0c7623b4378893891ab1d5441242f399e6172c179465d99e6195a2c8c65d0b2117a637f87410cc6216c2f4438b87162bc2456ce3f11f1206e71f8900812738fc04947b39c7a2402337c7b30cdd205e3d98e288f631ec433746fd8dfa351a3a5c6fd1a91002e37e800a83db07b46a3474183da352237fc1ed001516c640d85b08c63206c31846579036351229cc6ff0a7117e637f8656839f073c29c40b38c522352057c0af01650a8e15185f882a3027c0a84725902e2baa305c95d15c9176e3a588ac8617182c57940ff81fe0c2a148c2a305210c5e3a0872483530c5c57241138352044a1f6c9a907d913862b184e085cf02fc2ed401185ce004214bc467052d0fce08583f2883f247c20f48ab909a1c42411cabd0d0622aa3f7ce0503991f6657582e304ed164633185908f8b0ddc36846a98d0601922f4c67f04bd1646411825e86d30da41b68af105e21afc39581310b21073637e800b0f8a07342f4866d0d5e352435447c59a8e198c33687330d5102d646f80b48f2b1e545724755839e195a354c7d9039e320a2c1caed05e21aa20e6c583076235ec57181cd1a761d443e2885f157a22ac34186930eaa0594252827b10260c820e6caf103991d5626e8af08b032af44d485808b07160c64181cf19e61d5205ac60f01691f6667987548d5f354420487e68ccf04cc4864597855a165a2f4cd510016102433345958d0231ba2c1c00b1a92198a27ac38310650d5657884dc85570d54155420b9c32388c575820b050e380a1f9c52709ea0f1a034cae906ee245c2ca806885570fcc3f741bd95d20ac43a2409195da0d84155407980f202441b681bd0bd10a4e2c182928b77007400a826908aa02040d385ba82970dcc0a542038242115410142878d721abc2a541f9810e07e2009c013001a0bc4143430b82e21c3c18546398a961f644ca8638894f006449f84a68d532bb421986a891eb149413b48d589fa2824085827691932bcc49285f6883f1f844e2407f95da01fc20f48b787f2105a41fcae1010e10cc134883e915f2bc409584cb03d522b63f18889108d182e54f83890bb90c5e18b8b950c15224614685ad0409221e293805111f609da392c725064d079e0f382129103042c20b486d9cfe25f4740476795e6245c3b34853943608820e2ce1b15d619bc33a81c50f6109de575844504ed20e64d98249136a2772412cae51a06172c40248238e6619fa404caeb088a1a62107c1a7043a083a0a1c867128d03d60a180f50f1513a62748ae4900f0ebc2f1450f8a1e18c22f2c5e51cfd19ce57882bd099212f224bc49715e119be3378673132a389a298c6ff0a6119260998648900b343431d4765906a109c2084671900a201c22445b78ad619c208ec46b0239131e3a884fd15d211343b2406d92e201b40c840c9819202542db420d841a131a3fdc46708e11fce138827d15f902ce0598927112118660d3826904b9123630f88090c310b965798abd0919049617281248fcf35746b9404f865a013a3e6c7a304411c8e440889915fd17ae39185ea8f2b28bc25947938d86))) (q (ReplayFast.packedGroup 6 0x15c576437980162bc428c828b15d10dbe3a78768851714143b941e98516167a097c12f03d10cae028861306550a8e47c882d0ccd09463a4893f1161091616385a2824f39ac093419388ba130a0c3c44505c6106a093c69d023a39da08fce6b0cfa19e473b84011caa158208ec7b30922206a07ec4a910da03f2005c00b15e616940058af3037e259a084c9ad020d03f62ae872c81673414298400b801601ba053c09907c6225202bc37306ee1a9a01cc5a508e1002e0058ae8804f1afc38c400b95c6049c578858702661f4455e875104f2047c3408905097209443db8ae3024e047c4348d0500162bac5788abd0ea209e41bc8c6d0bf223e43a086630d02216c1b084211aa21b942c084010fa239ac0c98e050cda009c226864509da33cc294883900ea134404d8e9509fe320c37c85a5014a0a8c7a884d51cae0912013cabd0ea21604340886900ae2bc4099858704f2064c29384210562009c0ba80a708fe20e40c38109093e042c22e80390239029e3a8836110be0e64487859b04a6042c05280b31182241c45b85470d42029a013caf102662af413c842110d21a042c082b1032203f4293836f08fe127c013845c86df1d441b0827915e213f4487810b09fe114c483879f004211741d583c106dd09461288867013e25ba0c9c27915e2161c09985bd0a0625c44a9878504a6117441481930835009e013802b0629047e5758ae108660d841bc873f001f047c0074379957a1d440398af10972219c1b08433056209e442f8587026611f41bc844d0c8a1424276850b0d06208c03a806500da148c29483f309a21e7c21482530876087a1bcc47d157a1d44158807306f22bc425c8867086609e42c381330fa216fc1e982b108d6125435f43d3823a0f4c036411d95e212e443382b10b0e14a422983150f0a20d4022811c892b20d43a2447d957a1d44158807306f22bc425c886706c210cc13c885f0b0e04cc23e844d0c8a1424276850b0d06208c03a8065032203f4291852907e613443cf831904a610ec015821e88fb2af41bc87d10b7e0f4c1bc8af10972219c13c8133032203f42938af10972219c2c385bf01f20c544878785106a00ac23f811c87a7163c34186bc86f32bc425c88670b0e00cc01a86bf08fa1cac08e437195e2054c43386bf06f10dbe578858707a6027c21b412795e2161c0998aeb0fa22bb41b78ae30d0209e405a8127109a1c3c10780ca86df2bb4575849515c6047c5744127816a1f443408af1024e02d41b78373052d0dbe3e48627014a164a13dc75110e20a1a08fc75110be247c57884b904f6208c12485930306027c3958867023d09ee570842715e212e455e87d1123a09e41aa83770b0e04cc4d8827b0ea2217c1b888130642016213dc4ff013e0264433827b0a4e28bc2de836f0a0611ac129876486df12dc03683c106de1af213dcae1084e12e455e890f0732237c123827a89ff161c09986d90b361e141c3449595da2b8c574800f957a2b843e8800f15e212e43a8885f1046164c052809f09fe219c12481830e56047a007c42715e21eec2c3813301d61c441b987fb0732149c25f8495001e10422c9c2790b0e04cc104436f8906220214ac36f12810a1e4da824908be1da2122caf1077a3b9c792866f126a0ffc14a41938782179a0c4c37306ee21e2035ce0f1c460a1a02bcae300d62af43e880570969049e54487d1157a09342d282530f921ed437586d88167049c3ae819280d72ba455e80510ea22bc4570885f15c6109c25c87d90c26183c099858704f202cc123824504821a1c07e839908fe0924411843f030e164c4cc806b02f201142cb82ed023d02ce55e875115c62bc402887d90c1e2b843e8885f016626d4341824910b21b240c48164873324544874189909a13fa059c4b915c202cc433825106ea027c31640b3957a01443a880b30fb2191413c81330c1e184c25c8ae1084e062434380fd0a46243c08583870b4a167413d8aed06c20ac43598073037a241c1cc86bf0db509ee12982790b0e04cc42f87d1157a2a244d8827b031e1c3c19088130b36266404f88f591ea0bfa4d6c0d9003a146a3eccaeb0a4a1f622decaf1057e13242f340b3943626a4059421d9ace08746b2401d803e007425840c38186034c2de40d981ae03642de495d802a005c25849359c0a1582424caf30fa2212247cccf30a7122c649a809a85930b2445848f581122102455c51f05b910464ae8410910b23d4575447188ce11c231cc6391cbd212655e80ac873735441cd482d99e6195a3c8cae905c60d042cb46f99906073c57186e50eaa2404679865711f513ee37c84fa8853011421446c189d623ea333cd59132915ee424805688e30dac2ab847089f713ec0be42438a96206a084c243021114ae3a4852a8ac338344e244bd9c0a1cc425e89951c1905663078158873713ac4d6430989d61fd20a2c53b0c7101c66a188f880af015c575806f95e2161c333405780ae2b8c30787910d9201bc0288ae915e222142c38133097209fc43082530b4209542ce859b133203f40c4809f00e2144c0a28aed06c2108415886b30736158408f8afd05da10ec20b41458c9a135454482ff10721c3c455411f8d7e05b4098811f0bd901be571830915d22bb4158888511e62bac210836104fe01bc576836115e2155c3fd406f95e62af4413855f070e) (q (ReplayFast.packedGroup 6 0x1194158809d0f1205740ad88e5010a0bc41ce44ff84920c2a170c3610b520b8220dc6e505650fee70c8d3b00d6172c38043e98b960f521ebc8b30e0a03941af403980722bcc0d98aed0b4a0f5c57840af86b207f437d80ae86fb0b9c177c2ef06f90d9650d8747141d00e65728ae906ca2bac517803914361d1c4d48a0f0b5e138c0858aed08420e1a1b6cae315ca2bac51783e907a10ba61748af086d7381415940f395ca2bac0798ae286cb16a457489bd15d90ba677e83fa83733bf446b87051e3a39ac08f81d705b23bc434284fe81cb0ef4578403980722bcc0728aed06ca06e42d28af2837306d4576856b092d00e65768ae901ca00e45758ae515c206dc17584210b520e1a0dbc7430fc61f945d088510ab6239c1244039807216940dc85af15d23a5472b85f91a7607b42ae87331af619fc6a18ae50b96340c6798531126224d457587471e4a16441e683ff01ca3864174870100d6397c0db42e995ca28bc3f087dd0ce217c42ad403995e2395c70c8d3b0aba350c57285cb1af6340c679853112622ba457680e503720ac4210807f05d21c040358e5f1d2a17e40f687330cfe24d47928591079a0ffc77383bd00723bf42b242e995ca1d1c5758a2f0fc21f7422f83c7089a2bc421084b9070e0bb427041b98b522ba44de8aec836f3b9c5788efd077a106a072c2e906d62bb457482e915e603940dc81b712750dae2d28af281cb2bcc57682b1101610841b582ed00fe0392174cae106da0ba42d38ae50bc62b8a1b6caf10bf234ec0f6855d0e6635ec33f82e906da08e45728e050cda172c5748d431a062b84679853112620ef472b83cd07fe16bc7928ee71d2a16942c28e951cae24d41de85cb1e4a3b9c70c8d3b0b262bac29645938e0201ac72f8efd0835161677e855286db16a4174429786d60a5a174caeb0b0a2ba45788aed0562108403f8ae50e8e28bc1b6810b05da0ba41e3844d09c10db64908aec80ff2bb41b6807e8b0b2ba44de8aec86f33a541bc45838cf622cc31782ca8837106c57645658802102a2aec5f91049154e72b8aed079a154a157c2af02f115365798a9f0a99155e3a5885a8aa724d41ff83f68a9b245c2ec444b8ac61ab21fbce6b08020fda1b7cefd15e23b9c1de836e8527112c2d0829289df0ae421941e789de2ba2007c00f03ce09e41894547891613f2294c1b50f961b62281ceef1e3a13fe11b81e90a7a079444844f59e4a0d7a268c67b0a9618bc268412f95e20ddc1408735025d135620f883889a31a1472f82f584061fdc17a42af857e0aba004ca9b0011131e1688c6e83cf2ba40a98b3715e212e443381e68987383408f812706f1079e04f84310b0e04cc39581e687ef19e41fb42f5840a235c17a44b783ca081224ac2d1107112461fc856c87f71a5c1fd447d8aa609b2238c5c70be9066e1fa84ce832304a40cd819088df33cc29c44619e4a14ca072c55708dd038627d80e501c21dd222cc615023910ce30a88ac87ef18bc1fb442988fe119c419441b88020ee633d87f7056e0ee21bec20306f9102e33d87f706f10ff673980c3095d0da667981ce86bf1a5c1b442cb9dde0bbc165878704060d7a17ac98105e90fde38383b887e7079414643cd9c0a1ec21e1c28b1ce618bc12083b98d0a235c1c5c20313020df610282f59e3a0bd21bcc62f11ae0dbe342898106d3080c78e835f851a0bd629981e4859f3a2416742ef87fa1a52173c3fd1e150b5644f86948597227c78542b59cf23a3a145ce770cf9090673b8e8e84731bfc33142039ea219420f4cf510ca907967a882d4835716244d340b1802e080a057c0b1015d0546594815083471f3c177418b8b0a07a20acc40b15d905263248ae4828f153457941258b2e2ba2062c43501890466232812482272a142b240b980520b2a05bc68f06dd020e05b8ae080fb06ac0d14069805216c2022c46b022500ae05c82e6805314e432b400f80de2bac5788ae308b22bcc55e87d10016217c3a8802b06f21d9c48b8a89064603ac3dd81190b122a5c54d845f0d0626cc3e48239107221640ac81e5030621ec01b8ae9008a003c28c8028808b2ba421382790ea22bac5788133157a01a457484270ea22bac5788abd056201f4293852905ea1e6c50e804480fb09e41c583690f0a094c4c5406980d2149c29482f50f36287438186e7028e052415a831480d32bc425f838b08ba090428f40458dce0c52015cae915e22bb403e806908462b8c22c8af3157a09e4575813300160ac401a808310d202d416882490c8a131c2df80450056062c487408395e20d7a03ec4650a320a2c574406988b22bcc3e88abd15d62bc4005807d15d22bb4571845915d62bc4099837d001601a41dc801b01060f321dccaed15e211741b0858703d60f0c1e5859b0abd01f6576875109da2ba415884ef00f90d7e576883f077106f61af8ae880fb2bb423f86bf08320db403e406991962bb457482b108462bcc54f8abd0fa2217c3a8899f10461a4c48888330832191427a807d031e20d403481bd0d7d0f4e232851905150ee60d7858286ff0ffc33d437d801621242d2837d001621241b986f7084e2ba21bec37d00162124578846686fb2bac00588490b4a18dc2c08af1001621242be83f706fe0df4363437995e62a7c3b3408d877223b4046846085df1a34177400b86f2002c57884648733) (ReplayFast.packedGroup 6 0xe4579855903722bcc1b9814715e106e62d28af283530a6c204413d9cd6397c73988b312060fd41f7863f01360daa071ccf30b9613c2046c4b902d900e601c808d157a2b9457580e30fca1f8c12b40e395ca2b840468abd0bc62b8a04ec1a7097500e65708ae315d600e40468ae5145e1d6c444868b15e206e43f287e308be03cc4ce899310722b8c3f18ae103522b843f18ae5157a1f943ad855b0b52211422f8a2f1426184c46c88890d16287405a83c50ee22ba41d78a7b0c4a0bac04e86dd01c604fc09e878283732b8c5728abd0bc506a605a884c83372b945178747035102360cd808d05b626a45728aeb145e2b8401c84e3052e2b8a0cdcae503362b840d381b90b5e0b6c5758a2f0f4e17f43a3810d1356212a0cdc15d1caa31b42fc8d3b03da15743998d7b0cfe350c6a88d590812256449a81b9011a3a542d782db13522b945758a2f15c200e47928591079a0ffc6818cf30b962ba450d874709c614c470283fb0216397c5718c830dca0dac32082b50336160c2c2419b91ae34ec1b58e6b0c7e240c0eb82e71cfe3a044c2819a83af235c735897305cd02360dc8aeb15ca2b8c046888f03ae2b943a3815d15c22bac01c82db15ca2b8c046841f111e19dc30981b9050a1b2c5728613150628bc4d48ab9156a280c05a8363109a05c445a86cd129d023657082db15ca02343a38aeb15ca20f41378ae50f4e069c517810d12850236572874715c200e40ae82db03722b9457482eb0b5a02342c287170f46214a046cefd1cd62b84575815d1caa0b6c0dc8ae515c62bc430985ad145e2ae455a89ed06c6160c63685f91a7607b42ae87331af619fc6a18d0319e614c457285cb126224d470c8ae100722ba457186e519060aac0358e5f1aa210241b58641056a3a5446b8591079a0ffc14582d90c7e240c382869705d603dc3278ef11e0a3c7c0f4827d04e20ba40468425070d0ba678c853d077622440f284dc83d32ba40f442e79de20b9c08f82d905d116165418917027e270a2c1c7170f99075e50280aa833739ac70c8aeb0c9e066c0eb41b9837200e416d8aeb15ca2b8433b8ae3083e095e4d4845f143623fa0dcc2db15d62b9412b815d15c22bac01c82db15ca2a0c57186130372245c4cb858304fe0e3c57288fd0cb61e2c33089570be622d437a89a48b072ba457881e884af28bc11bc9a906c907a625c825683733a540ae8e5518da17e469d81ed0aba1ccc6bd867f0812350c6a88d5912b224d470c8ae100722ba46818cf30a622b942e5870100d6397c2c883cd07fe2bc457186e519060dac32082b51dfa235c735828b05b218fc48187050d2e2b942e58cf3081234ec2ae8d431ab225642fc81ed0e6619fc68180e509ba3c740f4889103ca381429e81b9046e25740618ef109ce193a12bc5a9034e250c12b885d0862027c0ed82fa8a070d7400e895d0b090b6e28185830b5e2b945758a2f1e4a3b9c63685f91a7607b42ae8d7b0b221ccc33f83cd02ba39541ff80391a86340c5708cf30b961d1c2988e05126224d457186e51d2a169457883bd05b6397c2398593083e02f441c855a8b2734ec6a884090566320a239c641056a235c2c985b50cf622cc23945939cd6047c31f862f12060df6777837c88e718bc23945858fe612b22c1cae50a063c942fc8d3b03da15746bd85910e6619fc1e6815d1caa0ffc01c8e191a86340c67985cb0a6238144988731126a2bc457182db1dfa127426e42db9c3238147068e2315d22b943a38aeb145e0fec2a5888f1c5e38c400e895d134a228c16d87ab00360484265889a893b0ef474a8ee71cbe0bc42da840a85970ef432082b511ae137416585b50b050b2e735811f0c7e18bc48182ca83b311740ee81d90939140e5788ae51d2a3b9c63685f91a7607b42ae8d7b0b221ccc33f83cd02ba39541ff80391c32350c6818ae1077a2b8c64186e503c6140c6a884091ab20fa44bb89591c1e33cc49a8e230b960dac4be8e610c820ad446b8e050b0a39ac08f84dd0c7e18bc48182d51dde0b9c0ad45859d2a17e469d81ed0aba1ccc33f8d431ab2256449a8ae51a06078c1f489771c1e3864711897d0b960dac7308641056a235c1de8ee70b220f341ff85b50cf622cc3178eef05aa0b9c26e815a8a072b8457186e519062b945758e9502ba39546bd80391a7631b42968e6b09ba2b9444783bd15d628bc77385f903da15742c887330cfe0f341ff8e191a0633cc2e5874705220aac0d488a31dfa24d470780f70516388c383862f12fa235c3428e5f130239cc459815a852f19dc20f845e82bb057414b89a915ca2bac51785030b5e0d92281cae515d6057414b89a9145e138c574810b08420e1a17ac3890dc50a5e5788efd052e169474a815d0b5e35ec6818c6d15c22b8c3728c8303c60ef47738f250bf234ec0f6855d0b221ccc33f83cd007238645758d4315ca172c4988ae9057210cc67982ab00d611641fb85b50a5a19ec6a8862f08120dac3428e6105e90e76355841f017a156a14bcaf11dfa05747928ae50b962ba47028409052e31b42fc8d3b03da15743998d7b0cfe38643988591079a2bac6a18d0319e614c449884331d2a0ef47738ae515c22b8c64186e5055601ac22c82f10aca14b47308d5106d50bc674a83bd1dce1374261415d95d216a44de415b9dce0ef4281409d88420bac2d4856b0a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x7ee23287be832f26f4576419395da05641d6839c828f31b41c588a91a7633cc29c8d431262051c06b82508297249c15d88ce828f34ec6368cf30a72350c570838b0a5624c203fcaf100fe1374579407f95d62ba417180e315e214940d7807f058e12e4222827705020cc422083350e5205b419f81470b42167411780770ba211740948121029a011c0cb844a828f2bac0d78277088a0a042af404795d6111416381af04ee0a0425c872902da01dc2e8812105c60cd41178147029607ec2b9804680ff2bac1fd859d15d20f3c19d85a104622b8403f8af1077213740c98ae30dca11947928c6d0bf234ec0f68cf30a721ccc1a183bd1c363b9c1738c8300d20eec14d82b9059a0714286846d05e10f3e5748af115d6038c1718525079d0fee5748af101c606bc57582e30a4a0e521e7caeb058e111419b401385c6004a1ddccf318da2b84372806912b2213c6bd86310d0235420c9c0e315d62bc42928ae905c60cc40c943b995d611141dc40138552004c0b643b995d62ba457880e305c622140718aeb15e22ba40d785af0abe0124140414b84ca052a0c9c219032501fe5788aed15d20ac457580e3035e0aa4210807f04ee05b2119c1f504650de62d7837886672bac1998178859724d416542f9803e238444d427795d6149402482f904ed08662c381a704f204cc10c85c2876b0654380439d8842136a1c5cd3b19e601a41c5439595d61114207828100920ed20fac26b03e90e2e4ac840886fb0504164436f95da0d842b58875080a05e2112ce7312ba12ba042caed0ad602141f18361072907fe69d87f50351051e57582e3066a174411781fe81c7051c07185a515e5038e0a38ae115ca00e457180e315e22ba42d785a91e4a16941de83431c0a17e469d82e703da1574399866d1a86340c7738cf30b9606dc05a87470a621fd46bd81a912621ec47068817115a0dbc74a837d1cd6246472a8561044a1c0429d854b1cbe3bf41e1436f95da2464574422595ca28bc3098225109a0dba1becae50e8e06dc6bd80b50b963c941a18d3b122e0dbc380853b0a960bc21b7cae5145e0e72122c44509720912178c5b51dfa0dba071caf11d2a0bc40a385a91e4a16942d7803915d2381463685f91a760b9c0f6855d0e6619b41a18e1b0cea2b8457186e51a862b942e5837d11f61cc428689191caa24a47028d3b0aba350c2fc81ed0e6623ec6a88d5908120ef46818ee719e6038c427846d1cbe11cc35d872f19050df657281470b52172c57883bd1d2a3c942d285af00722ba470285f91a760b9c0f6855d0e6619b41a18e1b0cea2b8c6a18d031dce2b843408d7b0cfe1cc4286837d00722ba41a18e050bf234ec17381ed0aba1ccc3368e1b0cea2b8457181470b521a046bd867f0e62143457285cb15e20ef41788f250b4a16bc6a18d031dce16d477e836f08da24c4679853086fb39ac48c8e5512523bf41e18e5f08da24c4679853086df3a541a187b30772397c48c8e5486d70b5c1c542f180722ba448c8aec85d3354420480e3109d0b9e0f6823885cb149c48488a085b7245c20f84fe859738343838e2311ae152c27982ca84af221c30e405388d6014a0f1c11d07ee1a6c1e141ad884201fa0c3c43d0825051e5748039028e2bc408cc11905ee111436a840e828f051c30d8af0829709ac40c4147834e051c2ac814b15e1051e01c8ae905b62b9463685f91a7607b42ae873300723c940a3818715e2172c11c8e050cda2ba45708a9f1a86340c48b81ad1af6078c33f893115c6320c29687b11c1a1b94236881703d2095c35d8cf305550b6e4798aec84af383440b811d1d2a3b9c12b41ad957a220c43882e4830f34ec6a884090aba350c6ac8187109e038e68180e315c9061e0c381ad0ab2052c578429798da2b845718c830835061e5748187052e2bb2165c67b116618bc1be429791e600e20c3c0391a7615746a185f903da1ccc47d8e051c1a205c5748343030e35ec57285cb1a06078c380853b0a96047401c8ae9052e23cc72a429780722ba41a18e051c1a061c6bd8ae50b9634ec68181e30e0214ec2a58e5f1a7600e4792855d1a8617e40f6873311f6381411c82cd0cde383440b81e915e23a541de81470b6a3b9c77e840a84af39843ce82ca83c733cc2984187830e2bb457488f30071061e01c8ae903c6061c72a41e39a7615746a185f903da1ccc47d8e051c1a205c570803915e208e4166866f03d2078c236811d1e4a3bf424e41e395ca06dc57141d798da24ac57041b98f1e221c4514047808e0f3a0a3c1b915e615641b9814715e106e60f18d7b1a7615746a18d0315ca172c12b8ae518da00e40dc8ae115c61b940f18af10b9613742fc8d3b03da15746bd85910e6619fc0e28e1b1a060ae40f48cf303ae0aac6414257926233cc29841e98a1a22b41a1881083c72b84571868108122bc401c81b91c3634ec2ae8d430bf207b439982391aa223ec6ac850f059a071442782b915d20d0c2868e1b05723c94702846d1dfa0bc20ebcee71cd6386c15c8e0f095604741458127056e3a5446b8f2506dd06e60dc8af30ab20dcc0a38af083732bc401c88a71e4a34ec636855d1a8617e40f687331a062b945708ae319061b940f18efd037235ec2c8867f0b9624c4702866f1c1a205c45682f10a9614ec67982aa83732b8c5728ae1036f2af40db85e28073) (q (ReplayFast.packedGroup 6 0x1c6c50d80dd0b5e2ba43b0863b15d62b8c20f80b5103a26ec16f40c595c6107c0d78837018a042c1718b5d05da2bac14084d7082a1b341fc80e0818b0e1c09f80c50e390b7e09f846283bf070403e8af30b5e2b945748ae111e62bac571800100fa2bcc2d78bb103822ba45718ae115e6107c3e588f315d62a14437871b01ba02d414485e1104220043fc87fd0642117c0b886cd09f611e430485c107f218aa000c27915e204cc2c3864d150a21bc38d80b5034e06ac10382ff013e246c0008142838301f42d781a715d22b9457884b9035a050a03ecae515e22bcc574807d036a1f2c0d58587026609e4103809f0972219c0ef81c085b72b9413c815109f2039a06bcc8318da34145708ae30dca0a8c24280d71aa10b5e57989a901ba1ac203ecae515e22b84571807d15e62bb4544806f15d602d411489b3136a20e4269884d083e174c39a80a5026609e410442cf931e0b22114c86f15e62a2425285d7128a21343878321051204dc3fe8279041d01f657482cf15ca2bc4579807d04522a2457089b315c626d426980b51072213420f85d30e6a0294099827904110b3e48c8aea84532b94579807d13522bc401d8ae880fb2b8c5798ae904522a242eb82951232247c48e892f15d6209c574842115c21934437848b016a0dec27e81710bfe063c229883500f908a62008e6b18da17e45728d0508de1d0411c8d7b1c0a0ec46418ae115c61b9432e85ab0cfe1ec472b83ff0cf23bf45788ae919e60ef41e9803b1e4a2bcc57482b115c221bc2108e5715c61b946418d7b1cd631b454282cf0e360f7c1f18e951232026c5758e19090a158470682651c4608a44a882c50a9611ec26787091aa10b3e542829510fd0b2e0938e5f07b2091215dc65f07a109ae16480e581ca08a206bc74901ad078e73581e284cb39ac200870684b331b45708ae319061b94318406395c22b8c3728062846b2bcc11a85dc848b08a40724215823e398473585610e0e0b5c31f864105b208520a5c26b029508561678214846b2ebc2ec422991ae0b6410ac70506be16bc17740fb95e62a0c48b895501f507ae222898c83c30e6c3ac41d995ca2bc4292897112a6117411a41b7925213420d5c2791331029e57582c706c216240538445065a0c4409581aa8367205c45640e389b205c206bc86f127e094406b84fa81b710043fb40b39c3619d40e2801d01b206540ff407f801a2bcc0d9800d15e616940068af30ab20dcc24b406398da320c439400d95e22b84071807f15d22b8c26e84b9001a0f4c55e8e951e4a06bc1de86e51c0a3b9c63685f91a760b9c0f686810ea206dc6a886af046210240998587043209e40d3866d190611bc10882090962350c439809f11f63564427816d04661ec4706879908ba271c2568817115a386415682bf00c613b405983c9077e0ecc2af82df0b4216741a940b39cd60b2c72a856b084212640f085c880c7161c21f40498812354469d8c6d15c2320c14c863111e20aa2006cae101c601fc5748ae315e20aec0d780b308ce11fc63685f91a760b9c7028d7b07620f4c74a8f25077a1b9477381ed016a0764024800d03620dd403b80630e6619fc3d8858704f201f404f8e550db20d6c1ff82db096239ac1228efd1c321cc449483c31cbe152c7118e0d0716320a057c76d0f41018e6798538809307640718ae915e22b8403f8ae3057602d40d780b308d22dcc233847f1af61b947028c6d0bf234ec0f6883502da219c11981eb0e6619fc099858704f2069c19882610b42167402482db0462018c1088209055a0afc1a983b305bd01260378e190e623bf413285870bf234ec17383b10f623a541e98f25077a3b9c7358c830716383421980491c4639541fb84590a960d7406d80ae83d733cc29c40499c1a3bf474a83d31e4a0ef43d8856107fe0a2c1e1862f1cbe1a14101820503ca14cc78e898111ae1c1c73f84e7138e030c094854b1c4638642928445058e243402483a1082d07660718af1016611a42d78330809311144698049061902ce57880e315d212e40ec8ae101c601fc5748ae315e20aec25c84dd066a0f4c05a85f91a760b9c7028d7b07623a547928ee703da107c41c82db0266161c10c8279034e0cc403a86ef19e616842ce809b0a72350c399867f0f6207ac1ba843100fa027c72a821307fe085410d892703b608a447b843b0b8a24c420b8555016507ae0d784b90662168409985870dde01d40d38279043220d4433823304c211740bc826503d61c4c1ad83c10ac60edc4b441d98266161c10c8279034e0844104809f10ce08cc0ec82608453383477e8e6b077a158411483c312ba397c2a58e231c32149422282c705c60d0412c42299c1a3bf473583bd023e158431783c30d0a397c101820503ca14cc78e898111ae1c1c27389c701861dac2a5852504510b6e4cb891705b62a7c33287b5118e2374302893712c90cd62d78af101c62ba425c83318266161c13c81a702860974178c431013e076c10942bb95da2ba421081ad15c2038c5718af109720d8401d86810b0e069c13c85cd046706bc43388350f8d00ee57682b10ad615c41f083dd010a12e40d681af10ce20d40b6803b08ba15e409481210932142428582330b421ab4359822c831714740c542a99a76152c4be801d01b20ed2118c279034e1b4a117c2a9126506b657682b10359) (ReplayFast.packedGroup 6 0x2a6093826a8123024403f8ae300162bcc57085a9034e00c45758039145e02d40738abd100e2374194409195c2002c5718af310d235ec57480a915e20ef477386e51906024472a80211cd63bf463685f907a6340c2ae89c10e8216ac11c867f059a03d45758e19079a28bc1ff8e9519e6172c2428e050572383408f862f0d0a04546a881070c66082c72f81271ce6235c4c080df02b5045657186130e8e0d8c05a8af315121f2c44780bd09aa0e04365884d0bae17844078ab5071e264c1c640f58b522bc408c8ae881bf0b3c45940a995c6002c0188aeb0c262bcc0108a8901222bc457089a910d228bc2d480a910de1c6c50d874701ba02d4000836310a61ea405c87d30faa246c22f881d116a1b3447f85f3022a2ad455c85c681731ea457980dd0e362a2432682d7019622e455a8ab901ea058c1f340a995d62b8c4478af30f9628bc5708a8910de1c6c3a380dd05ae0a2445c80c50ffa12ca048cae90b5226f2023c127028209aa010caf300422af40238ae300422bb40058af115e6023c5708af30042002c571868b1105023e575861311122b843458ae9011e0b84574408f90d21d6c517842100fe01b430886cf02160d8445b406d8072069c06f404795da2464574402195da35ec63685f9008e15743a08c8315c22b8c37289c10b5619fc72b800b1a06075c0478085126a099457884011cd608e416683cd07fe19e403683bd1dce3bf40108ae90b52065a010cf2506f23a54010408f95e601b400685b900162b8c57684011cd6395c63685f9008e15743a08c8315c21b944e085ab047235ec33f82cd079a0ffc33c8af1077a3b9c77e808f15da2ba42d489bc811f3c9474a808f06f21c1c49a89591a06172c67980b8811f2bb4574842115e201b41de8ee71af631b42fc80470aba1d046418ae115c61b944e085ab0cfe08e477e802112b2023c00c89bf06dd023e636804719062b8457186e51a0633cc05c406d81223c9457684011cd6395c6bd8c6d0bf2011c2ae874119062b8457186e5138216ac33f8239059a002c68181d700da021433783ff0cf23bf45788ae908420d8404785af1d2a246470c893504ca03944a88e051c1a388c2a5835d003a25740d384ad056207d4138827d118502465768ae908420bac2d48386810b35446ac839b12b2021400c8737044d023e57989a90016023c0488aed12322ba2048caeb145e0d92047cae915da16a44de408b8b5223aa042cc83028d01b60238aed15e601b40ae891915d101b65748af300da002c57680470b5e23cc210836115d628bc04289a909c62bac5748ae1021623741b6839c810b2ba4175886480db2bcc5768a850f9626a414a86b10016011c574891915d628bc036810b05d6138a036cae9123210845718ae1073a22dc1b6813b0269011e5788ae900762ba45768af3008e16bc03689bd00162bc45768ae911e62bac5178361084209e409985870e8e0ac4272810b073a21fc1d5820880db011c579800b0b5e01b45758a2f15c62bb45748ae10e8e19dc03e84e50216117c15d839c80fb26f4576406d808e16bc57688f315d1011e0238af100762ba2023c04715da002c57989a915d20d94517891915d5018e3d385fd0c69011e5748aed06c2209a010c2cd0aa5002e0238af3157a2b94023800b00fe018c5718ae515e22bcc5748ae1005609e40d3807d15ca2bc40d382791332086c36c809f043204cc574851905d605542c38877102a062c04e806d01c211dc15f808f011600842f380a911ee0c7203ec5870f0216041f6810b0a4e2022015caf30fb60d2c20f802b0d85018e0238af3157a2bcc5728047001601fc4d48ae315e22ba457087510d02286c2c38279034e018c3c085810c52042c404406395ca09e457881330b0e08245768ae902a213e44de40479af631b42fc8ae51a0a11bc3a0807d1a761ccc33f8c8315c22b8c372838b0b2219bc023806f01ae39ac70c82b91aa2018c20489771c1e2ba4035811d0516049c0d3827915e204cc2c3820903be027c0d58219046206cc77e859d0b4212e41a9823319e60abc72a8e95027a0912023caf100fa2b940d78af3036616bc571807f15d22b842d4859d0b4212e44d48a1b010a2a0c20f860103122474334848b021613f43148aeb04ee011c163844502da1ca4244833700ee1dac16e408595d212e45728aed035a0ac42b5842106c208cc042887f0af2024422e86b30242226a0efc2db1e4906ce57281a715e22ba425c8142827b04f410e41438c46161c099827905e2050a070cae5035604cc13c821912a5035e70c84ee80fb35ec63685f908de1d0411c8c8315c22b8c372865d0b5619fc12f81df15e601f45788ab9156a38143d88cf301c2320c6368ae51a0a2b8457186e5151235ec15184851aa2345468b87bd0f961f0c10c80d704a21fac36e865908e1038670681b315c638146bd8c6d0bf22b94237874119062b84372865d0b5619fc0708ae500dd038670c8731034e2bc457480e100fa16bc1e98f2509723a541de8ee71dfa38342618e230a9600744ae84550b0e04cc13c8143013e084a0efcae515e22ba401d80e180fa16bc5728af115d203842c3813304f2069c103809f0972050a0e0c753117903860ef81c100fa2b9457880c595e61f2c570864d17622a142d78ae910de1c6c06e8a1b0512178441088010ff21ff419080c515c2))) (q (ReplayFast.packedGroup 6 0x2a7c3e5823480172ba40058aeb12322bb2023c377104d00865728279045d002e0058af3008e28bc03f89a915d200841b2404795da0d84574842100022bc4572804715c6002c03f80010cca2bcc54f89a915da0d844cb8ae908422b8405a8a1b004213f43a683830616231c3ab896507ca21fa023c1a704f206ac36c83b3013e0a94433826103ba076c1cb40218b5201f2005caf315c600040238ae300162bb40108ae90b5226f2023cae115da2ba424a87470aaa15ac0c9402195e22b9409982790b0e2bcc570800105a22bb457484950972008420c81b50fa614a44cc888b08be027c48788670a4e25c42de860a80432b9413c8aed02b20eb41d981bb00ae0e72005cae1000214b45728af30f962bc457480ad00750006570800b15e60004006802110d22b8a010cd7b0042011c575809115d216bc4798e550686386c63685f900160bcc3a082390b9633cc5788001077a3b9c7928e6b1dfa2b845718c8305321b942758e050b560ec433f86750e620ffc494828b06f209047398e5f08da1214034c06f1a05011e0108e1b15d635ec00585cb18da0bcc6798af100020ef477380911e4a39ac77e85f915c22b8c64182990dca01a427580851c0a11b46a889010bd223ec3378e0d05720474093806f115a0a2c68182b7020e1a1435d836a804335ec63685f900160bcc3a08239012238141d885cb19e62bc400083bd1dce3c9477e8ae115c6320c14c86e50de23a542d5867f0f62011c2d7806d15e602440238bb100162b8457180b50c26008451787470002003454487cb111e107c07f831708be24741e388b91006204c05780ca80db354404285871c1a205c45684c3028a041c681827900de3864711854b034e00744ae80ee808f35ec63685f900160bcc3a0823915e6024470283b119062b8457186e519e60a6437885ab0cfe1ec40108e950b962bc400083bd001a3b9c7928efd008e35440428e0d102e22b40f18145020e340c0378e191c46152c1188219096101a62228ae905c600845708af3083e000400687cb00162a24326874700d211fc4d989b50492134c0c185fb0c1a136437482c313e210d44c38989082e0ddc09785d9091a1ea41c6406995c22bcc20f8a8910f2062418b891d082e05c426984350bf61ba2023ca2f15c62bcc3e5811509aa02d4114402b8f4a1ea4489400791660912000caf3012226a40108f2500163bf45788ae918da17e45708ae319061b941b487410472000455e875b111221a42c385551a76350c3998cf31296172c1f6858110c6211c015829900d207fc2938aeb1c3627540da8d511c0a0fa416681c506860b1c22280f70b661024398884f065a246468184030a1a11b41c28e550d760852000cc6d0bf2320c5708ae30dca0da43a08af3012226a4010800b1cd63bf45788ae91af600042d7859d0b42011c69d85910e6619fc1c5874714360d9411d866f0aaa18a427e8a27145a2bac70d82c7088a0ae419b81e9067e001c33c8af313521d1c50d84fd15d63c947358ae91d2a246472a8e0508da3834165404780022bcc2d780911352002c0238aeb145e0d9202bc2790f0a043c41a404795e600042d7809113520084541800b15e22ba457082e30e8e286c1b280dd10de1c6c11d84fd0c52289c51689830a860c8c45e8853103a1e944dd80a702c20f9c23140019af62b845718c8301223c940058efd15e22bcc5748c6d0bf2015c6a880a91c323a54023809115c62b840108af301522bac74a800b0c2628bc70c80571aa235ec3728c8313522a0c7928e6b1dfa31b42fc8cf305e6172c3a380b500020d94271836301ba21bc38d8299005224042f48e0511f6340c55a8ab911ba275441e80850f623834398810708f6246c07b80d7058a032c45c8679024e058c07289e706f9011e69d806d007210240f6809906d208c43f383bb19e617a4258867f0cde172c14c82b901ae1c04702811f1c1e01ac02340a995e2015c2c38d511af62b8457186e5190602447928021001639ac77e8ae918da17e41a182e3088a02a470d8cf305e6172c14c8029120217a4042867f0cea0ae40f480b31a7610240d387011c1e12ac093811d05163a5407282c90396340c29282790d3102ce70d82b90e8e3c947358ae915c20e4c43785fd1c0a11b44ea80f71c1a047c0938e951232074c07240a9888a2ba41718af1058e015c6a88d7b15c22b8c3728c8301223c94010800b1cd63bf45798c6d0bf228bc74a89191caa33cc17985cb0e8e139414c8029120217a470288dd0812021447d87b11c1a15841ff8817051602a405a87470c2628bc57980010e36246c1b180b910a502a669d8049024e397c0728e73059222cc14b83f507de340c292823105f9015e57180910042002c5798ae1083e031463685f900ae34ec0f680911d2a2b8c5708d7b0dca320c792800b1cd63bf457489191caa03d470d8cf305e60e2c2e582990052164439981ff01660ae449a83ff051601bc68182ab015103160628aea81eb00840488ae315c22bcc20f800b018b28bc06240a99c1e1aec25580a881bf06143ec40c58e8e19dc22f84e480af002c010809115c62b84579841f00ae2bac29b845f135228bc2714057801600845788ae3088a2ba444782e300ae2ba4171891915e61f2c5418ae10e8e0374437871b018a22e4144881f0ffa02e412b861680af2bcc3e58057081d) (q (ReplayFast.packedGroup 6 0xb44003868b10c21f445728abd0f921d8c42c857b016e020c085813e801b2b840038ae315e621a40038ae915e62bc45728abd15c22b8c00082d10fa212d42bd81af001a245c07587c904f6060c0098aea801b2bc45748ae500620002005c2d115d6117c03e400795c600a45798069001a2a24570864d10de00041688917034e002c5758997000e2bc45d880b500c62bc400385af00762ba2031cae50e8e184c03588dd08be194c48d83270e1e1624031406b95d62b8c5728613145e1d1c437899705a601f42f788c50fa60c9c38780ed05fe1cf409b88ee80d300a45798a83034e00040058aeb15c6265c0038ae1176202d42a28069000e16bc578803b15d101a657280390e8e184c168886f0e361934329891b0b121a44031c2ff026e2344477838e8077069c25c81428053395c63685f919062b8457186e506d21d045768af115d2018c67980290b5608e46bd867f059a002c1e683ff05322bcc006886f05620ef47738e1915d6001c2d780011dfa3a54210806915d2018c01d8af080d32b94681852d0b9602146a88935020e01ac72f85651e4a27b40fd850505d6230408d406395da2b840058aeb15e6001c0008ae91762018c574800115e200c2031cae500721d1c517856b072617fc44984e30216064a024c86f00c500c657681af0ad606b441a819280572bb4326827513a20c1a005cd7b005631b42fc8c8315c22b8c3728369120219fc2f48031000e2bc40058d510b5e3bf470287b1009239541ff80991e4a029c2e58cf3053200a40428e0d0ac2205c24e814500d2041a053c06f15c902660038ae915e216bc08c404992322ba2018cae912322bb2005cae9000e16bc57080a71d2a00ac6a883431af6000477e8af118da17e45718c830dca0da448085e90cfe00c42da809919e6172c14c8029010a19bc0058d3b08121c047078817115a012472a89c50cf602a4578800715d216bc08c40a99e4a02a4681828f0a96397c3fb88d705b20f5c3208e05056502a60d3852504f204cc4a386230526052c0b58509098a0cfc0e4404992322ba2005cae115c62bcc018800b0d12001c2d7800101520122053c2e3083a061a04ccaf1000e16bc5748ae504f21e64171825b029e07aa024ca1b122e2a0c47e864d10de1c6c0d381d507261df4074869f08c6227445a891b022100c6574891915d9002e5798e95005635446bd80011dfa31b42fc8ae115c6320c3728369120217a433f80310b6a245c541809919e6172c14c8029010a19bc0548e5511fa0ffc0378d03020e383c4e2867b00162bc400385af02322ba2005cf25015a3c9400085b51af631b42fc8c8315c22b8c3728369120219fc2f480290532021433783ff1aa2172c0838e0f138a19ec5798e951dfa151405a89970c26029c2048e051a760124159800a815b12ac72f87f701ca22cc35d86408017397c32087f70015029e5718ae105a221bc38580a68153246457440a78dbe268a04ccae500dd00c6574891915d900ae0008af3006200ac465800c80572b8c04c8af300622a0c0008a9f122e22e43f087dd000e2b8405380a90d12134c01540a9814e0264000874715e600c45418a9f122e22e43f087dd01522bc2015c8b5111e1d1c55c8ab51506245c570802b12322ba2015c8fd0be625b401580ad02fa181c30f879713ea0f6a056c88f0e8e286c38b88a3103a152408b818c81532b8444787ad15d20b8c48c81b911fa1c3424040a795c200040188af315062a7c48b88b90fba1f8402b8099000e16bc5788ae905c6221406f817f04b50266571803100022bcc5418a9f122e22e4572800715c22bc429287e10fba2ba417185af00ae06bc1ca40578a8a277a018cae912322bb2005c8b301c9001e02b803100723864575800b15e601fc54185f91a760b9c0f68001122e16d46bd8af10c0226a40d38d510d5e16342048279026619fc1cf888b041e33cc16683cd0962286c29c8d431ab2256406b82b9000e069c2d480e6800f3c9427e87471a0a14c474a8e051c1a388c154811d0cf600042da8efd18da2b845718c8304b21b941c8897704a2050473087f70c8e001a018c0570bf234ec0f6800b00fe000457989170c021abc1738d7b0cfe0b342048d51135216d477e8ae919060da46a18d5912b219bc6798a1b04b225dc7078817115a00c479280991caa271433d80a90e8e13f474a86bb0d72398432080a681532b9403740a78fee001a04cc91915d102465798a890f96153203ecaeb05a6231c03e405780160004465805715d62bcc48b832315e22a245748ae115c60b4424a80b508be215c2c68171036a231c1698ae504f204cc1e98207121e149c578813307962424192405795d20d0c6bd800b0002232c63685f919e614e4480867f0bd235445788057077a3b9c2da8efd15c22b8c64186e50cba3a547028d590f622654706881703d2024448c8ae8812339540378ae51a06172c083853b036e3c942d4811880af002c570800100ae2bac57989170d4e02442a2891a80af002c0008af3122e1a9c3ea8ae905c62b84326800115e6245c43781a70e3608ec5448af106461a9c19c8a1b15362a5c048891b103a22d4266842d00ae1d1c28389d50efa0c0c1e289870a21015e5798af100ae26a42c68ae504f204cc292834d111607640ab84bf090e0e4a048c86f038101f616880e280db286c2a3405795e6) (ReplayFast.packedGroup 6 0x3c572874715d628bc5758ae50f46043430c893d15c500de57482e3084e1c540078ae50f46070c3a380d704ea088401b826f11560c62004c0090a5e2ba2003c22701aa001a02ec73b0afe11fc4db402b821600aa004c00915e21372004c00915e22bcc02e8ae909722b8c575800f15ca2ba4213838702160bb408a86a280bb1fa4574402b89060e1a012cefd15e23b9c1de811c801300240898af1001e2b9457581bf0afa0dcc57184df08ce128c08a826715d2038c2af802b07f2111c21d805f0e72180a004cae3001e2b943a38aeb145e044c5798ae9084e002408c888f134a0e1c08583c7022a1db43b78427070e0bb40858aeb001e2b943a3888f0f2a184c57884b915e61f2c517872b01ca1ffc133805d15da2a2445c87f106ee192c4ba855e80132bcc575800f15ca044c57487ef084e3bf45788a2f19e607c441287470aae2b8c0658af1001e2b943a38aeb145e044c5798ae9084e046c1de8ee719e607c44128d030aae35443f78e051dfa38642e5861300120d8c74a838702161e141e382d3022a21ac1338a17143a25844ad8d7b0bca19fc1e68731004a2bb472a8a8911721f4c0058c6f0a620e6c115875906fe18bc3428063051a0794034898111ae1fdc08440cb9cd6046477383bd1d2a0e1c0858785022a099c6bd867f079a01746418e5515d6381470c8cf303e2209468185570cfe1cc46a88939016e08ac065804711ae0adc08ec98109e901760078ae515d628bc3a38427070e042c43580250922180a012c427070e0ac41b0862b00e61d94223843b004a017c02e87390ace126a08dcaf302332454272411182222bca08bcae9006a06f418a41158d5220ba089c66b15d104463e88abd0b1e1a0c3af410999062b8c6a884af021218e2087c3f51292271a083c2730ac203ae317870701d503fe0618759008e037407640fb8196034c06e40f59cd6155c33f87311252011c04780ed8c5e03ae46b80e681d3187409b8076811f39ac383824107ea0fbc739809b011d02661de874b15ca172c54480310cfe1cc449480470c5e022c46b8707048239cc257875907361f2c39a809881cf2bc477e83bd0115015628f8055047e08f417d40e595ca223c4098380813f027c29f40e38872142c2cc847c81c32b943d381c6816f3544051899481332b943a38e7f1d0202dc4c2897f08861fb43c5809881bf066c5728747095203dc43e828481bb39ac72a8aed0e0e090411284e681af1c543bd40cb9caa15843ac80c59caa2bb4383824107fa03da05cc939015102de26685eb0a9d028e46a8d0315ca33cc2e58939014502ce3fb897b056902c60cc8178815f19d43d8801d01b2065436040ad92b2129c05440798242006c00b845d00f102a61848994814f06bc04640a58e0e029203fc62f00fd029631788d70115010e4ae863d096100ee01d80430eb20d641ae822312b102861ac835d003a257410f4099885e2b92049c96b0c71023e0f084ae807300e43c680568117260416a808a81071c14041408b80c601a425b407f8e0e1a1446b8063130201fa041c06903c901fe03483f2809328bc49e40038006271a002ca8511fa2bb40048a1b0e8e21bc38d807f00921df40968083000a1e943d484790cb618841f34085846605e2041c78b137205f203fcab5047501f618481a880f3005c00d82f880ef0b94578406f86ea06c403b406b8a4209f414940699e3a1182031cf250405015e049828a808f0ffc14540438a1a19e201dc0930cf100e6049867a806313ac2d5402b884e1042014c2f515e5008600f80b08013266c004400180022bc426e4013859a0f32006c67f0b220f32003c0a103de117415e84a0800b2bb450d8a93005500065798007157a003403f800700022bcc5788ae915c200145768a83122e23f43d7801315ca04cc57189a90d4e0ce43a88a1b034e16343f187e504f20fc4445839f00ae17ec2ff8aeb02e20b8c16e88b501f610d418c401395c22bcc000800d00fe001457689170672001c35387e30fca2a0c576895f12aa258c2f9848f112d0016006800500fe001c57980130b022baa009c91915d100165798007000a00840148af1011e2b8a002c00d005200e45708001000e01fc571801315e22bac4cb851902aa09e440a832b000a218c571868b0ea2286c01889a30e2e1ee411040318bfa1f02002c1a7000a0382014c08b15d10086006807f000e000457480470bed004e57985f71192248c3c9400d800e00345798ae110d22b8a006cae515e600342d78ae1000e1f440008af10ea2004c576891711961d9c3af858910e204cc13c86b70af60954129859b0b16222c05281d903460a1c5754013801a004c0858ae915ca0ac4003875115e616bc3e8800115e22b8457182d1096a15ec21082e3081a130457582490c8a215c08981f3061d004e003875115ca2bcc00685af15c221843e8800115e22b8c168824d096a0954129857b0266004c23f849504922bac05b85fb0292149433989e50ef2010c0c8877702f2048c03c85ed0041004e57980070fa200342d7800110ae29f45408ae508322bc45708ae3026612d4446887b0af6094c3458ae905621d4443084210026001c00685af15ca2ba4322806f15d5004e08988c102461dfc3bb815f0e061b844c88301053a1624488400d95c2001c5718af310d22b840068aed0c9a0004579891715c6)))) (q (q (ReplayFast.packedGroup 6 0x1ab42b1832f089e0e9c013824f0bce05d40174011882e0d3c03382811caa054c0178c8302ee3414008403b839e01c2016c01f0036067411640118002001469d8cf303e207b40e787331dce162454f805d15e204a448688e9137e007c00b807d00ae00c4735893906120a6c228801101860364273851b020e0a4403b80ac80233b9c5788129121a3864000800511d226fc69d8e6b06120a6c3988009019602b473f8d7b0746094c126835a801f000422b8011005a2bc45748a9f09720004002805d035e01f469d8cf303e207b402b8269006239ac5cf8589106a029c43382331082060c019802f0d02107c6418e951af6073c399800d00de07c40f681cf0e6619fc4e38af1077a00042138efd087e0ab40328b990e9a1d1c426803b08be34144d78ee70fae24e42e485bd1caa05bc0058d15001d01be0bc8218802300b45788ae90972000402e81af084e01f42c48087010201ec72a84b1106a029c0088233030600cc4e38179190610fc15680650e9a213400080051a7633cc0f881ed039e1ccc70c8af1077a2ba403e805700622a7c7358efd0c023b9c70280f9039a191433a8d7b0cfe1cc44948e95001501962768094805b2bc457484b9000201740d7842704d2162423f8a59087e0194016808100f60212016c02d108201bc0bc407f95e206ba03ec00100ba09a42d7883700e62ba203bc5951af5009e0d88af1004e1ca2004cee70e6239ac0044073884e190a033c3610731000e72a8e05000207343d884271cd6041c00182e3021d019605a86aa80c7109c043856b0ada0ac403386a5022e13da02ecae5145e2b8c30980e480af00043358ae880ab0a6c20440439a761d540f688d50e66340c5728cf30b9624e403e40098eb2090c02b862f0012039a01dc84d0d4d00de2b582b10e2613da018caf109b900860d080b0801f02a449a400991ae0994004400b84e60292004c7591cd603ea003c3770e410016571800b15d2035400280070012169457987cb0042203440985af0b52003c572874705ae1e4403f8e551dce2bc416383431cd6340c67981f10b96201454487ef1c0a3bf43ca8e1b0cea3a5436883770312044423f8d7b013214c2010c0090b4a2bcc54487c50e4d002e0028af1000e0b1c574834305c639ac0078d0319e607c457285cb100a1d1c06a80090b4a1fbc2138e051dfa16a42d78ae30aae161c1de879100fe395474a86d106ee04446bd867f0f62320c49c80b70ac2011c0058af315ca28bc0108ae5145e1d1c309836315e2161c1638ae910da12a408784e700ba02ac44c8702804308dc3838ee701d9002e70d80f50eb2023c77384af11ae286c73982d900ba1a144e380631166020c102400795c603545748af10016001c64140039c321cc472a8e6b0eb224d401c862f01ce235c383800301b9002e575800f15ca184c00485af0b5216945798a2f046e1d1c54484270b4216743e5888f017a03941c0861f094a1c9c3ff847f13660ddc48f845f10720f1c3cd876f0eda1fc4044864b04d2033c06386c5020622dc182849e800f003c6818cf303e22b942e588050e9624e40188aeb0c262ba45788005001216bc2d485a515e628bc11b84b91dce38643a380d515121fbc70280af1d2a001c5788e9515d6003c5728ae9001216bc2d485a515e628bc11b84b90e8e01cc0058d7b0d5211d42bb400b800a100400485a515e62ba41588e051c32003c6818cf3127207c457285cb100a1d2c01886c10e62354405187ef015e16bc2d48aeb145e08dc7738e6b084e16842ce80b700761d6431780e711ae099412182690ad6069c0108042800f001c6bd8253049a091c3e8811110d21aa403284e9022a236442f8a0f01e204dc3b6818f013e23d410840079caa35440518d0319e624e40f88ae50b9620143a580310d8239ac70280b701ea12f407f400595c6381400485a515e62ba43f7800f1a0633cc0f88ae50b96201406a85af0122155c48b81111af619fc3d885a90e8e002c578879100fe395425c8587088a0b1c1a182e30b6a109c64180b70ac20dfc74a8417077e0dd4002800b15e2035400485af0b4a0244574879105c611142138417074a001c1df8e950b52003c572874700fe39547028af30fde340c67981f10b9620142ab8917022235ec33f87b10b6a320c05b856106fe161c5178613046e3b9c31780e711ae1fdc0498977034e00dc2268367095a11544a64037801e2b945178af101aa002c00485af0b4a02442c382c715e6245c1918d510e8e172c67985a91a0600dc02e8a0b0176117c2638632800b386c3ac84af0fee235c16c80e71dce26a411b8a1b000a26dc03b805d02621c940b6803300a901fe171842715e220ac03f82dd055d002e57180d51c0a003c6818cf303e22b942e588051c3200242d785a50122155c5798ae90fde245c191800b18de14c405781111af619fc398839b0eb2035c72a893500722bac51785a9046e3b9c2da81090fee0adc0738e9511ad035e00485af0b4a003c5798ae515d216a45758a2f046e2bc406b844d03ce01cc25c84e081af00242d7800f15ca2ba457585a9145e1d1c2138a0b02160d841ce83ad010e236a06acae902c9032e139892901d501fe57882c700e6161c39d805d12f21afa02ccae315ca1d6c5758a2f00fe180c02c81390a2901fe5728ae3111203ca034c27300fd0026574852f0012) (q (ReplayFast.packedGroup 6 0x105a00bcaf109720004032845d08ae08ca005c001006a2bc425c8427001608ca007c0171a7633cc0f881ed15e2019400085250a26148c5998e1915d238140e685390e66007c574834500ce003c02d8af102421c4c2b780031171007e6a884090de60a6c3d88731006e01b4000842715e22ccc291851300ca007c0908713005a085c46682c102d205cc0228457087620a441a83bf082d01b603a8178806f3b9c57886d71d2a39ac033803702421c4c0168e550ac615a40fe83eb0195019e032817900e90196000804e80c7090c01c40619cd60994062405f8b5e0972023c0470f1a0dfa02ece5715da10041bf405b80020594574405999e607c44128ae50b96340c298830905d1015e1ac850280932b943ad80488017002c570402b8056000201bc0370001015600788e280a308dc57940278b3a009a027c0050b75010e0028d3b0df9008e69d8022800b0014000400380062bca018c03115e5003e0078af2807f1604579403d8d022bca010c9b315e500565d88af2801b15ac15885b709ed002e134807b018d002601f804101a1000e1bb800100062bac3688ae88007002448f800304922bc40c1800115d2029c22b400386aa00542d7800900062ea448e80430002060c22b8ae9014e2bc2001c009002a16742d085af007a245c0008355123e24741bb800308ae09240c18af1014e2ba2001cae31906000c3688ae88007000470c8e951cd6000c0028201046212c422b8279034e10246a8826903a228bc30988a50ab613f4085848311be2ba4702844d039a19d40fc8e5519e6008400680051a76073c37982371dce2ba413488890bb60ebc38f8c6f019202ec18d8631006a00cc427845b014e3bec005400d801a0c4a001cd050002001469d8d5108121d540f686af124a1bcc14d8231034e09a40fc800319e624e2001cae900da3b9c2048d510002001469d801907aa213c001400d90ce05ec15383570421002600a859d0b4216bc01e891700023a5473583551752247c48e837715ca07440278ae91c0a1b442138aeb00ae2b9400086d115d628bc2d7818311be184414f86ed15e211342a884b91caa05b40c18af109721ca41de8ee71dfa00043688aeb1c32001469d8d030dfa16742d085af1d2a39ac00c8587008a04c4679824b04aa07c46bd88050e6619fc00680550016002402880a080af213412488a5008622045718c8315d200145728aeb03a209242aa8a2f141e069c2138269046e3b9c0fc805709722bc202bca17143a2ba470281cd0812001469d8d030dfa1abc6a889250de60a6c3d88ae515d6184c0c78a2f02da20ec1a98cf31272015c73f84a910da0eac1d487230419015e72a84090dfa1abc14d8d5100320f54427810680ab340c0f88805015214c2028c86d01bd010e0078042809f000422b40438712177a00ac03d00aa013c77e8af106ee245c0008aeb09be247448f8ae503a228bc1e3844d00a235ec0028d3b0dfa09a474a8e6b06aa13945748e051dce01cc1de8ae3190609740318613124a010c13f8e5519e60404399800d0156005407b856100d10156000852f15d1014600080510a5e2ba2028cabd00022b941bb8aeb09be1af44da8ae90abe0fe402c404f80020ddc574898b00fe20d422b404d84ca037201ec377000216a44858ae880332ba400080190b5e01cc01e802f15e500f600080190b5e2af441885cb15c9006600c85cb15c900ee574842702da20d401980948033000400b8269007600f45758ae905c62bc45b985250b76006201ec03b0002005c1348d171a2a067c0d280110b7613b404d8ae908ae00f441a846b15e100f657482ad084e025c18f838706a20a84356401995d6026c13c81a71a2e34540cf81a5137e006457882bd02660ccc39285e702ce10f42ba86ad04c500ee00b80010b7601d404d40318fb6003c2ec402b945e00ac506402f89ba2bc2013c42b04d9008e1848054804310246a88d3b0eaa07b4357803a80371ccc0064017800a000200ac1cf15ca340c2e580b8801f003c5758b9f002a008400080670da22ba200ac00f002a0004574842715d60b8c2228416802b005c773802119062b8c0078aeb153e005457882c71c3600c47358001153a16241b0818915da39545448a7f00362b944478ae91c0a1e441a181cd0cea1d1c0218731004603f4273860701d20382011ce950195006e5758af104ee215448640178b522a7c2c4800f15d61114578851708ca00f417b82c70a6a013c1b08aed004200540c48a890ade04143ef801b065a22ec0008501092609a400b40218b5e003c57580010a5e2ba200bc02103ed0056578800f15d60b1c23f8589115e00040028017002a05e42dd4021809a016a00ac0150042000400b800f0d6a2baa010c00f15d60b8c574401b80be008c140401795e2003c5758589002e2b9400d8ae90042145c141402188fe2bc44d484c90a82110c22680608037042c00b8ae508fe2bc40078aeb058e1624574833b088a0a0c1a3852700a227ec26487ed0892223c571401788fe162421f400f95d2003c000816480173a5449a800a8023069c2e2400f95c6003c02e8ae900022bc40d7883508ad003e02e8af1001e132c090801f0036005c008802111350046007801f002e11540008ae91c0a073421383871d2a0174007812115e204a4265802d035e01f45cf8589029a004400080050876) (ReplayFast.packedGroup 5 0x4c02a8a2f002a19ac0004015804200542e74013801a002c00c80550022004c33580008027011467981f103da002c4128733004e08e400980071c0a1d6400b80091ca9005e02d80071d2a0004002800d05722bc41de8efd034e09a400f8ee7007a00744ae804b0ade158c0188056802b011402c4011800a011467981f103da20943998d0300460042005c00d0066000431b800a802333cc298400f8cd60002006c045001a00646bd800f0002115c5788587002209e4099831303020dc2008c0451a06003400c8d7b19e607c440280a90a61003e682892d100a33cc0548939190500360078009800a000413481a7010e268422b842315d2003441a80090249003e00780010cd62ba2007c045000200cc74a8007009a2b9472a8aed034e010c1348d7b145e2bc400885af00be00543a3810d1906235400d87330cfe24d402380171dce013c03c862f0962009470288d70eb212bc007401780661d1c50d802a8023013400888d5190500460198045000e00040028e9500a6060c0268ae515d228bc028802715e20ef40278e050eb23b9c134801100423bf472a8aed034e010c6bd801b0e6619fc15c8935002e00f4317801d12ba12c4012804b0242235c2b78563000600bc014805680a7000402280071d2a00cc0268ae515d22bc4517805109720ef40278e050eb23b9c13480110b0e3bf422b8e55034e010c6bd816d0d7e33cc09881f1104a006c399867f057224d400b803d0c5e00744ae84b1004a1154457807911ae043401783cb04250136000845704f20c4c0a98ae9014e2bc2022c0051a75001e0038e1880672bac003c00115e2161c163800504d2069c027806b15d21e4421382e30a5e009c003845d0b5e0134022883b05ba0cfc19e812102561cec2ea840708fe15bc019809c809b014c57840458002115c046403f834e09e407740259dce00942d7803e807b016c1218063095e18bc00788d70079009e00085690a16009a010c0c1017e00842ad404195e20ef477e884301ee24a402285af008100be02680d300c1002e017800a80ab00bc36b4021805e0082028c02f00a1000e0178002806300bc0184045805e032a020c02f00d100fe01780e6804b00bc012403d805e022a014c02f005100e60178054806f00bc01f4035805e1c9a019c02f10f100560178014805b00bc1a2401f805e22fa00bc03900b9003e05980db15d9002e571800108ae007c00b800b0002007c57884b900b622fc3a884270dae019423584ed08521afc41a803b006620ec0668041046205e2005c03f15e204cc1a4800b001d007e00b8af10002109c01e81a70b0e115c13c86d907920efc1e5843705da))) (q (ReplayFast.packedGroup 2 0x5e40908269034e00fc0018279009600e4016856f00690026000800715d22bc425c84570465001e57285cb00222b8c006803315e22b943ad8a2f0092184c44488d901c201e4003800f15d1001e000800700b63a54019800b1cd63b9c5748e050012073439887b11caa0102005cae9001a00cc0058ae50e86) (q (ReplayFast.packedGroup 1 0xdc0194003801e2ba2000c003001a00cc0008ae9000e2bc425c85870ea2015422b843f08d613b401d400380b60004002800d000e2bc403285870012) (ReplayFast.packedGroup 0 0x18001001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840040010000000200000000000000000200880000008a0100044000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840040010000000200000000000000000200880000008a0100044000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840040010000000200000000000000000200880000008a0100044000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 30, 44, 53, 55, 59, 87, 91, 101, 173, 204, 218, 230, 235] 0x840040010000000200000000000000000200880000008a0100044000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

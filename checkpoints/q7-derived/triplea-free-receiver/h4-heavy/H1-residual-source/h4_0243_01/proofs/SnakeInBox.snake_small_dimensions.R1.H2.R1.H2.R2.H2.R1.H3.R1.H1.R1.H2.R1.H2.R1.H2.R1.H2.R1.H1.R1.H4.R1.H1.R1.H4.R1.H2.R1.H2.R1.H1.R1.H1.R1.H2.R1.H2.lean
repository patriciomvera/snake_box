import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc217c2c821) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e23bc58871)) (.fork (leaf 0x19a2744888d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea35469895)) (.fork (leaf 0x106a0b) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x5a09406805)) (.fork (leaf 0x1161a7) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1a232462889)) (.fork (leaf 0xda1ac2682d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023f47a87d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x106605408))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x1622b454891) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x20230458841)) (.fork (leaf 0xde19c31847) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xe210418829) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e27c4b817) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e21c436851) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd20e414825) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x117183) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xba56d2d8)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 52] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(bitC h 0 1 5 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 2 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x1fe3045f89f)) (.fork (leaf 0x1c61ac33863) (leaf 0x121892))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1a62cc4a893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfe1f43d83b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd212423845) (leaf 0xc216410819)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0880f) (leaf 0x1b63346584b)) (.fork (leaf 0xfe1c43782f) (leaf 0x12781e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1822844e821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1021fc30841) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xb4561234)) (.fork (leaf 0x16e2d459833) (leaf 0x18c711620)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1ca33462885)) (.fork (leaf 0x1d21c434849) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x17626c4981b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x130830))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1021fc3886f)) (.fork (leaf 0x1da2b45282d) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1d432855) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x70060)) (.fork (leaf 0x16e2a453887) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1922a444887) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xbed7623a)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 15, 71] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 4 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x380400610bc16028020) (leaf 0x120890))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x19e23c4580f) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf21d434839) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x109145) (leaf 0x15e23c1780f)) (.fork (leaf 0x1d22a453889) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xfa1b43282d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4d88f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1d2394648a9)) (.fork (leaf 0x1021fc3e871) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xb155b2b4)) (.fork (leaf 0x1e230458891) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xf21c434865) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x2023e4748d9)) (.fork (leaf 0x13a26c4988b) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x116a2b)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x1aa34c2a853)) (.fork (leaf 0x15a2ac5282d) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1be33c6588f)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x54028)) (.fork (leaf 0x10f1a5) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x18e23c44887) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xbc571238)) (leaf 0x1ee2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 60 [58, 52, 28] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 88 [96, 72, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 19 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 3 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09404805) (leaf 0x1822fc588a1)) (.fork (leaf 0xea19431845) (leaf 0x122894))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a25449885) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x10317b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xe21a418829)) (.fork (leaf 0x1762b45588b) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da374668cb)) (.fork (leaf 0xe21bc34851) (leaf 0x128820))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1c62cc51883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1d638c658ab)) (.fork (leaf 0x1021e438861) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11b886)) (.fork (leaf 0x16a2cc52895) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae32463847)) (.fork (leaf 0xde1ac3182b) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x2702e03c0400720d81a028) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1d239c718a7)) (.fork (leaf 0xfe1ec3785f) (leaf 0x131832))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1d232454889)) (.fork (leaf 0x17e2bc5388f) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1e43b837) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x18220420839) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x115189) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xc1d7c23c)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 66] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 2 1 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 20, 60, 92] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 5 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xc21742c821) (leaf 0xc758730c))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e23a458871)) (.fork (leaf 0x19a2b446885) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xb20e40c815) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xf21dc34839) (leaf 0xf35df258))) (.fork (.fork (leaf 0xca15422805) (leaf 0x11e22c0780b)) (.fork (leaf 0x15229c52829) (leaf 0x153ea053e))))) (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1b234464849)) (.fork (leaf 0xfa1c43684d) (leaf 0x12689c))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23c4748e5)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x10760740c))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x119802)) (.fork (leaf 0x1822c456831) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x400608be1782c050040)) (.fork (leaf 0xf21c434867) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023e47a8e9)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe37c6b85f)) (.fork (leaf 0xfa1ec2e83d) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xe21a428849)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e220438831) (leaf 0x129822))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023e460881)) (.fork (leaf 0x16a2b452885) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x3105208c11021441004) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0xbb56f238)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 28, 44] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 60 [59, 52, 28] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 100 [104, 108, 36] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 62 [61, 46, 30] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(inc h 3 2 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05402803) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xea1a432863) (leaf 0xce595242))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1a62cc4d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f636c698cb)) (.fork (leaf 0x1f61f43d83b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1422741081d)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1b632c4584b)) (.fork (leaf 0x10716f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1021f438861) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xb5d642c6)) (.fork (leaf 0x1762dc598a3) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1ce33c648c7)) (.fork (leaf 0x107169) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1ea394718a5)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x15229444885)) (.fork (leaf 0x17e2c45788f) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e234464851)) (.fork (leaf 0x10a175) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x2702e03c04005006)) (.fork (leaf 0x15229c43827) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1922a444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xc0d7a2f2)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 34] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 101 [109, 69, 37] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 1 5 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d45a875)) (.fork (leaf 0x1a22c44888f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1f22043c859) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x13a2540e815)) (.fork (leaf 0x1622a452829) (leaf 0x1576a754c))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d633c668cb)) (.fork (leaf 0x1de1c43786b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1be27c4d88f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1021fc3c861) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb355f2bc)) (.fork (leaf 0x1161b1) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x19a32462845)) (.fork (leaf 0xd219424829) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b62744d88b) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d639c71863)) (.fork (leaf 0x1fa1f43685d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1021fc3085f)) (.fork (leaf 0x1622b45282d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x12a824))) (.fork (.fork (leaf 0x10413f) (leaf 0x43)) (.fork (leaf 0x15229c51827) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x14e25c47887) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xbdd742e6)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 7 (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1822fc50841)) (.fork (leaf 0xee1a433863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1aa2d44a885) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba3546689d)) (.fork (leaf 0x10c17b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xfa1b41e82d)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e21c437851) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x16a29451885) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14622c42883) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb85692d0)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1ce35c63847)) (.fork (leaf 0xe21b43584d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10b139) (leaf 0x110a1f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfe1dc3785f) (leaf 0x105603404))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1822c4578ad) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x10a20c02803)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e23bc768b1)) (.fork (leaf 0x19626c4788b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xc3d8023c)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 2 3 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 5 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1021842f821) (leaf 0xc6585308))) (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23b458871)) (.fork (leaf 0x19a27446885) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xb20e40c817) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf21dc3a869) (leaf 0x12c828))) (.fork (.fork (leaf 0xca13422805) (leaf 0x11e21c07807)) (.fork (leaf 0x15229c52889) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1b232462849)) (.fork (leaf 0xe21b43284d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d47687d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023fc788ef)) (.fork (leaf 0x1822c456891) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xee19c31827) (leaf 0x123816))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023e47b879)) (.fork (leaf 0x16e25c43817) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1fa1f43d875) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x19231c24847)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e21c434851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f4788c1)) (.fork (leaf 0x1ca2a452885) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20e418829) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3105209411822042804) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11c888)) (leaf 0x17e2dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 28, 44] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 100 [98, 108, 36] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 52] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03402803) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1c61ac31823) (leaf 0xcd593242))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1a62cc4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1d63346584b)) (.fork (leaf 0x1de1c43784f) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1021f43c861) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xb4d622c2)) (.fork (leaf 0x1762d459893) (leaf 0x158900)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x19a31442845)) (.fork (leaf 0x104169) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1422744d895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1da394718a5)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x1021fc3e87b)) (.fork (leaf 0x1622bc5588f) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1a233464851)) (.fork (leaf 0x103175) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1821041f839) (leaf 0xf3)) (.fork (leaf 0x16e2a453827) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1e23bc7386f)) (.fork (leaf 0x15222442809) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xbfd7823a)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 10] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 1 3 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 4 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1822fc5d83f)) (.fork (leaf 0x380400610bc1702c020) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1a224447889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee35c69897)) (.fork (leaf 0x1f21e43a859) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1a624c29813)) (.fork (leaf 0x1622a452889) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b42682d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023fc6f87f)) (.fork (leaf 0x17e2844f88f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1021fc3e841) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb255d2b8)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21a432829) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x13a26c4981b) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d639471863)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1b634c2d853)) (.fork (leaf 0x1622b45288d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1de33c6388f)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xeadce252))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x5d03a)) (.fork (leaf 0x16e2a4538a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14e23c43883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xbcd722e2)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 127 [128, 111, 63] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x1822fc58841)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x13a25442815) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x10617b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x10614b) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1762b45582b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x1da3446688d)) (.fork (leaf 0x1e21c437869) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1021c430841) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xb7d68236)) (.fork (leaf 0x1ea2d459895) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1ce32463847)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x105139) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1ba2844e895) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1de39c718a7)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x104e02262))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x2023c4608b1)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1b634c49853)) (.fork (leaf 0x1ee1fc3b867) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1201c02803)) (.fork (leaf 0x16e29c43827) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1101ef)) (.fork (leaf 0x13623c45883) (leaf 0x1378be))) (.fork (.fork (leaf 0x10915f) (leaf 0xc2d7e23c)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 64 [56, 48, 32] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc216428821) (leaf 0xc8589310))) (.fork (.fork (leaf 0xda0f416825) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x11e22c4380f) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1f21e43b859) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x12223c0880f)) (.fork (leaf 0x1d22c4548a7) (leaf 0x1546a1540))))) (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x1da1f43886d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023fc7d87f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1f23a4728c9)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x108609264))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb0559232)) (.fork (leaf 0x1e2304588a9) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x400608be1782e058040)) (.fork (leaf 0xe21a433829) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x2023e47a879)) (.fork (leaf 0x17627c4e89b) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1622b4558a5) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de3446788f)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x4c018)) (.fork (leaf 0x1ca2d452885) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1e23b4668ad)) (.fork (leaf 0x12e23c44887) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbbd70238)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 3 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x1171bf)) (.fork (leaf 0xd219431825) (leaf 0xcf597242))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d80a) (leaf 0x1f636c6989b)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x720dc14827)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21bc36851) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1c629c51883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63ac718cb)) (.fork (leaf 0x2022043e871) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb6d662ca)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf61bc35863) (leaf 0x12581a))) (.fork (.fork (leaf 0xf21041c819) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x19a31446885)) (.fork (leaf 0x15e2ac5388f) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1b635469853)) (.fork (leaf 0xfe1e43b867) (leaf 0x12b826))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x16e29c51887) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x3102a04c09011221842008) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x11e80c)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [14, 15, 5, 29, 45, 77] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 1 7 (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [32, 12, 60] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1822fc5b83f)) (.fork (leaf 0x1c61ac32863) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a625c4a893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f236464859)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x16e25c1b817)) (.fork (leaf 0x1d22a452829) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1d636c668cb)) (.fork (leaf 0x1de1c437867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x1822844f89d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1f23a454869)) (.fork (leaf 0x1021fc38861) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc216424819) (leaf 0x11a884)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1ca354668c5)) (.fork (leaf 0xf21c434829) (leaf 0x124818))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1762744d81b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d638c51863)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1ce38c33863)) (.fork (leaf 0x1da2c45682d) (leaf 0x16fed85ae))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1e43a855) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x10ca17) (leaf 0x64048)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1181ed)) (.fork (leaf 0x15222443885) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 35 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x202304588a1)) (.fork (leaf 0xd219c31827) (leaf 0xd259d244))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x16e25c49817) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa3746685d)) (.fork (leaf 0x1fa2043e87b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1762ac5188b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x19a3144684d)) (.fork (leaf 0xe21b434851) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x15a2a452885) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0xd20e414827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3043085109211421841802) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xb956b2d4)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x19231c62889)) (.fork (leaf 0xfa1b43584d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1a2334648c5)) (.fork (leaf 0x1e2304588af) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1b235469895)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x11221404805)) (.fork (leaf 0x1101a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e23bc748b1)) (.fork (leaf 0x13a23445885) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0xc458123c)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 52] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 5 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc217c28821) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e23b4748b1)) (.fork (leaf 0x15a27446885) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x720840c817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x108177) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x9a11406805)) (.fork (leaf 0x1622a4538a5) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b232462889)) (.fork (leaf 0xfa1c436865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2023f47687d)) (.fork (leaf 0x1ba2744681d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023e4788e9)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x20230450841)) (.fork (leaf 0xde19c31827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1ec3a83d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xa213424845)) (.fork (leaf 0x1762ac4582b) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21a428831) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x2023f47c8c1)) (.fork (leaf 0x16a2a452825) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0x1e23b4728cd)) (.fork (leaf 0x18a29442805) (leaf 0x110619268))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x11c808)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 28] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 62 [61, 58, 30] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 66 [82, 98, 2] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1c619c31823) (leaf 0xccd92242))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1a626c4b893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1be36c698cb)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x1921a424845) (leaf 0xf21641c819)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1d63346588b)) (.fork (leaf 0x1de1fc3886f) (leaf 0x12789e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1c629c528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1021f43c871) (leaf 0x133836))) (.fork (.fork (leaf 0xf216424819) (leaf 0xb45612c0)) (.fork (leaf 0x1762d4598a3) (leaf 0x158880)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1ca33462845)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1da394718c5)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe218428811) (leaf 0x1021f43c875)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233464891)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x73)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1922a444885) (leaf 0x115623444))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 100] (by decide)),(cycle h [12, 28, 44, 60] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x380400610bc17028020) (leaf 0xc958b240))) (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x14224447889) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1f21e43a869) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x19e23c2780f)) (.fork (leaf 0x1d22a453829) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x360680c918c31044048)) (.fork (leaf 0xda1942682d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc778bf)) (.fork (leaf 0x14227c4b88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1021fc3e861) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1e230458831) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21a432849) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x103133) (leaf 0x2023e46c879)) (.fork (leaf 0x1762744d893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ce39471863)) (.fork (leaf 0xfa1d42e83d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1da2b45582d) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de33c6588f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x5b036)) (.fork (leaf 0x15e2a4538a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da394668ad)) (.fork (leaf 0x12e23c43883) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 88 [96, 120, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 62 [58, 46, 30] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x2023045f8b1)) (.fork (leaf 0xea19431825) (leaf 0xd0599244))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2744a885) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x104a07) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x10314b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3346588d)) (.fork (leaf 0xe21bc34831) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021e430841) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb7567236)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce32463887)) (.fork (leaf 0xf61ac3182b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x104139) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1422744a88d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee3bc738e3)) (.fork (leaf 0xfe1ec3783f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae34c49853)) (.fork (leaf 0xfe1dc33837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x18210418821) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1ce2dc53887) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x15623c4688b) (leaf 0x13783e))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xc257d23c)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 1 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(inc h 5 2 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xc217428821) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e234458871)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0xb20e410819) (leaf 0x1b235c69897)) (.fork (leaf 0x1f21e43b869) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xda1341680d)) (.fork (leaf 0x1622a453889) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xfa1c43682d) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x132834))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x119882)) (.fork (leaf 0x1822c454891) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x400608be1782e050040)) (.fork (leaf 0xe21a433849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x2023e47a8d9)) (.fork (leaf 0x114197) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fe37c6785f)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x19a32c2684b)) (.fork (leaf 0x10f1ab) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1be3446788f)) (.fork (leaf 0x1e21c428831) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x42004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x1fa3c47686d)) (.fork (leaf 0x3105209411822042882) (leaf 0x13583a))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xbb56f2dc)) (leaf 0x1ee2dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 40, 16] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 28, 44] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 3 2 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xd219431845) (leaf 0xced96242))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1a62cc49883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1c628c31823)) (.fork (leaf 0x1762bc568ab) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1da344668cb)) (.fork (leaf 0x108a0f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c62cc538a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1021f438841) (leaf 0x10c611420))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xb65652c8)) (.fork (leaf 0x1762dc59833) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x19e32463847)) (.fork (leaf 0x10a169) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820e414819) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1422744d81d) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1ca38c628a5)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x19231444885)) (.fork (leaf 0x1de2c45788f) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x1ae35469853)) (.fork (leaf 0x10c175) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1821041e839) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1ce2a453827) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3103204c09011221842008) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xc157b2f4)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 1 6 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 12] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x1c619c32863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x340580a012223044010) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1f21e434839) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0x720dc0c817)) (.fork (leaf 0x15229444829) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1c437867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1f23a464869)) (.fork (leaf 0x1021fc3c841) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x11a804)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x19231442845)) (.fork (leaf 0xf21c434849) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce38c51863)) (.fork (leaf 0x1fa1f42e83d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ca38c32863)) (.fork (leaf 0x1622b44682d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1e43a865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10b13f) (leaf 0xc3)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x10f1ed)) (.fork (leaf 0x18e29c47887) (leaf 0x114621440))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x11d80a)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(cycle h [11, 12, 27, 28] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x2023045f841)) (.fork (leaf 0xd219c31847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x16e25c49887) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021f43d875) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x820fc1c837)) (.fork (leaf 0x1762bc5582b) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1da3346288d)) (.fork (leaf 0x1e21c437831) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14621441803) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb8d6a2d2)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1b2324638c5)) (.fork (leaf 0xe21b43582d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1422744681d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2023fc608bf)) (.fork (leaf 0x1822c4578a9) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0xf15db256))) (.fork (.fork (leaf 0xca15424845) (leaf 0x9211404805)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1e23bc76871)) (.fork (leaf 0x1962ac4788b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xc3d802fe)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 2 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc21742c851) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e23a4688b1)) (.fork (leaf 0x13a2344280d) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x720840c815) (leaf 0x1b235c698c7)) (.fork (leaf 0xf21dc3a839) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x720a40c809)) (.fork (leaf 0x1d22a4538a5) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1b234464889)) (.fork (leaf 0xe21b43282d) (leaf 0x12681c))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1d239c648a9)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x107607262))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1e2304588ad) (leaf 0x181efc5f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x400608be1702c050040)) (.fork (leaf 0xce18c23827) (leaf 0x123896))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23dc6c879)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xc216428849)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e21c434831) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023e4788c1)) (.fork (leaf 0x15229442825) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x3105209411821441004) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xbad6e238)) (leaf 0x1ee2fc5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 28] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [4, 12, 20, 28] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 82 [84, 66, 18] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 3 1 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05402803) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xda1a432863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1a626c49883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1be36c6989b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x19a32c4584b)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1c62cc528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1021f43c841) (leaf 0x10be10266))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb55632c4)) (.fork (leaf 0x1762d459833) (leaf 0x18ff182b0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1ae33c648c7)) (.fork (leaf 0x105169) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x720dc14819) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1422744d88d) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1ea394718c5)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc5388f) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e234466851)) (.fork (leaf 0x108175) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x7f07e)) (.fork (leaf 0x1ce2a453887) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1922a448889) (leaf 0x11662526c))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xc057923a)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 18] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 1 4 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 12] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 4 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622844888f) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1f21e43a839) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x420740c815)) (.fork (leaf 0x1d22c4548a5) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1c43786b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1021fc3c871) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1101b1) (leaf 0x188f0a612)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x19a32462885)) (.fork (leaf 0xf21a432849) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1762744d88b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ca38c51863)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x1021f43085d)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x60040)) (.fork (leaf 0x15229c51887) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3345686d)) (.fork (leaf 0x18e23c43883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xbd5732e4)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 0 6 (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a0940a805) (leaf 0x2023045f8a1)) (.fork (leaf 0xde1a433863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1181f7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x10817b) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe21b41882d)) (.fork (leaf 0x1d62b45582b) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1da374668c5)) (.fork (leaf 0xe21bc28831) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14621c42883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb8569236)) (.fork (leaf 0x1ea2d452895) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x19231c43847)) (.fork (leaf 0xfa1c43686b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x108139) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1422744a81d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1ee39c718c7)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x105603262))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1622bc568a9) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x2a04c02803)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x114a27)) (.fork (leaf 0x15623c45883) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc357f2fc)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 66] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x380400610b816028020) (leaf 0x120810))) (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x15e23c4580f) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1be35c69897)) (.fork (leaf 0x1f21e43b839) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x107145) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1622a453829) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xe21b42682d) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1021fc3e879) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1822c454831) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219c24829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1f23d46c879)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1151df)) (.fork (leaf 0xfa1d43685d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1021c430851)) (.fork (leaf 0x1622b45582d) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x19e32c6388f)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x4e01c)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14e23c44887) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xbbd702de)) (leaf 0x1ee2dc59897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 60 [59, 28, 124] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x118a2f)) (.fork (leaf 0xea1b432863) (leaf 0x122814))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23dc5b877)) (.fork (leaf 0x16a2744a893) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x15229c14827)) (.fork (leaf 0x15a2ac5182b) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1da334658c5)) (.fork (leaf 0xe21bc36831) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1c62ac51883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1021f430841) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11b806)) (.fork (leaf 0x1141b3) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1ae32463887)) (.fork (leaf 0xde1ac3184b) (leaf 0x12589a))) (.fork (.fork (leaf 0xf20e414819) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ba2744d895) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x16a2944a885)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1aa34c49853)) (.fork (leaf 0xfe1e43b857) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x790da1ac35061092)) (.fork (leaf 0x16e29c51827) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x113189) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x11e88c)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 1 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [20, 12, 60] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x1fe3045f8af)) (.fork (leaf 0x1c619431823) (leaf 0x121812))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1a626c4a893) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba36c698cb)) (.fork (leaf 0xfe1f43d85b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x109147) (leaf 0x820e410819)) (.fork (leaf 0x1d22c454829) (leaf 0x15a6ad558))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1c43784f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1822844e891) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1021fc38841) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xb3d60234)) (.fork (leaf 0x16e2d459893) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1aa33462885)) (.fork (leaf 0xe21a424829) (leaf 0x124898))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1b62744d81b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1d2394718a5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xc214424811) (leaf 0x1d638c35863)) (.fork (leaf 0x15a2944682d) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ea1f43c875) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x6604c)) (.fork (leaf 0x15e2a453827) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x19222443885) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xbe57523a)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [12, 16, 28, 32] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(prev h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1822c450841)) (.fork (leaf 0xee1bc33863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x1762ac5182b) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21b428831) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x2023fc788c1)) (.fork (leaf 0x16a2a452885) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x720c414825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x110a1f) (leaf 0x10f617268))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xb9d6c2d6)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43582d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x13a2544681d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x106605262))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1822c4568a9) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea354698c5)) (.fork (leaf 0x105177) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca12422805) (leaf 0x3a05406805)) (.fork (leaf 0x1131a7) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e23bc688b1)) (.fork (leaf 0x19a2744688b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xc4581300)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 28] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x321c0cdcb29191104ce05c813381fe04ce0cf8133834604ce6598133996204ce63f8133990204ce636813398de04ce633813398a604ce09a813397ea04ce6038133982e04ce6138133986e04ce6178133986204ce099819b8cca2b3a09acc6f026b31b409accb3026b32c409acbed026b2fbc09ac1350337199c567401f82e6007e00f8cae82e732840b9c1731945007e00f819b826e066e014819b993a066e64f819b990e066e644819b8336069e61c81a798ae069e0ce81a798fe068663681a1964e31ba0cecc5f18d1066e644819b990e066e617819b963230c2014c137005300a461f4137826e066e0d18c28826f04dc0cdc19f183104de07f81378336302200fc0b9003d03fe05c80ff81fe2fda05cc0b9026f06ac5f140b9817204de0158137833204de5e68137979e04de5e18137978a04de5da8137974204de5cd813795fa2e7200fc01f026f03fc09bc19b026f00a409bc1a3026f067c09bcc85026f317c09bcc69026f320c09bcc6f026f31b409bcbf7026f302409bcc19026f30a409bcc3f026f315c09bcc39026f30ec09bcc2f026f30c409bcc27026f305c09bcc07026f2fd409bcbed026f2fbc09bc137033b19b45674029805206760d18c2a805300a40cec19f183500a60cd80298052302a0cdc0ff0337069c5fd40ff81fe066e0d58be481ff02e407fc1a117a502e601580b9833a2eda015cbaf005705b45d8401f803e00ae62f8c6a803f00ac00fc1a7003f00a400fc1a3003f067c00fc1ab003f067400fcc59003f316c00fcc45003f311c00fc0b9003f2f9400fcbfb003f302c00fcc1b003f30ac00fcc3d003f30fc00fcc2f003f30a400fcc19003f302400fcbf7003f2f8c00fc01f01ff2edc07fcbcd01ff2f0c07fc0ff1599007e5d7801f803e2ec205cc1a10173067405ccbd101732f4c05ccbc501732edc05cc0b9176100ae0cd802b834600ae0cf802b805200ae0d3802b835600ae0d0802b833a00ae0cc802b988200ae621802b985e00ae615802b983600ae605802b97f200ae5fd802b97da00ae5f2802b97a200ae5e9802b978600ae5dc802b805606b65cd8ba0834f06ac0d3c1a717cd06ae5ed81ab82de2f720cdc1a30337066c61641a3983e068e0018c208337067c0cdc19b1839067e607819f82e230420cdc0290337066c6064029835a00a60d3802997fa00a65ff802997da00a65f3802997b600a60148bdc8337066c0cfc1ad1801066e0cf819b83362faa0cfc1a3033f067c5ec41a38356068e0d18bc0835706cc0d5c1ab175906ce7db81b39f6a2e620d6c19b035b069c5f4419b833e066e0cd8bd6833f068c0cfc19f177d068e0d581a383462eaa0d5cfb503573ecc5cb41a78336069e0d08bd48337067c0cdc19b1779067e0d1819f833e2ea20d1cfb303473ec45ca41a1833606860ce8bba8337067c0cdc19b174d067e7d8819f9f5e2e4a0cec19b033b06645d2419b9f5e066e7d68b9083333eb40cccfab171d06560ca8f6e832f3db40cacae31ed5002e0058e288327002c713418d801638920c1c00b1c4505fe710800b95b23872004c00900172d7c005417d801205f65ae800a800f0024003cb5b00150016002800796aa001a0bdc00502f72d4c0034179800a05e65a8800682ef00240bbcb2b0015000e0028003962a001a000c00100072c4c0014175800205d6588800282e700040b9cb0f000505c60008171961a000a0b7c00102df2c24001416d800205b6582800282c32b940b0cadb15e5057e571815f95b22bc20adcadb02b72b94577415995b205665718aec82ab26c40054153935e002a0a8c9ab0015053e4d4800a829b2694005414b9346002a0a4c97b0015051e4bc800a828b25dc005414392ea002a0a0c973001504fe4b8800a827725a40054139801604e64ae80088263002c098c959001104be005812f92ae0022096c00b025b2554004412b801604ae4a980088253244c00341279222001a092c90d000d048e003812391ea0012090c007024323cc002411f800e047e4788004823b001c08ec8ef0009046e003811b91da001208cc8cf0005045e4668002822b232c00141138eda000a088c7650005042e358800a820b1abc00541038d5a002a075c6ab001503a6354800a81bf1a9400540dd8d46002a06dc6950005034e315800681a318a400340cd8c4e001a064c625000d031e3118006818b188400340c38bee000a060c5f5000502fe2ed8002817b175400140bb8b9e000a05cc5cd000502d62398008816711c400440b188de0022057c443001102b621e8008815710ec00440a988720022053c437001102962168008814710ac00440a18852002204fc42700110276004809d884a002a04dc0090137108c00540978012025e20e800a81230024048c41b0015023e1d7800481170eb4002408787520012042c3a70009020e1c4800481030e1c002407f870a001203ec383000901ee1c0800480f3001403cc371000d01de002807786de001a03ac00500eb0db4003406d800a01b61b5800680d70014035c369000d0186002806186ce001a02ac3470001014e0b6800880a30324002404f81820012026c0bb0009012e000804b815a000a024c001009302ac00140478002011e0548002808b0004022c0a3000500ce0008033813e000a016c083000100a603e8000804b0154000401f80a6000200ac0490001) (q (ReplayFast.packedGroup 6 0xdfe071837f82b20dfe15c837f876a0dfe573837f882a0dfe409837f87b62aba14ac3bf052b035c14a437b95be0dee464837b8cf223121b6cad506db20341b6437995be0de6302837990ae23121bbc18506ef063c14f43758d761f021b9c2af06e70d3c1b9c23906e7122c10f43718cce0dc6334834c86df3e6c7cf436d8f360a6a0b5c16b06db1a8456b436b9ef20dae12d8f7a86d33dc450c436784ce2b321adc67d06b719ec1a6430d86b60c32053c4d1014f029c266434399da0d0e3728cee843f0d0c10f436188c20d864cd8adc864f2b7c193c8c3064f2df4460424b864e092e57d824a86bf06ac04c435995662b9a18cce2b0633219471643139c860c4e722831386260c6618c8ae8844308841acc3b506b30efc1acc33b06b3056411fc38f026d08862098221881e08861ca833a84330864110cb37044108ee11d823f846e2b5a10dc23f0437122c10d4355909a0d563f287c0869f1d1456a434d91862b7a1a5caaf15cd0d264cd834993320d261368ad0868f38d4725434595a20d1635e83458bc61c8219fcadf067f0cf419fcb03067d0d0e580821a86770f5c19dc3df02b10ae62c982b8867309945664337902a2b5219ac867066b21bc17143319026212a196c9b902c10cae19d8ade865306ec0af43258d1e2b3a18ec0cf063b035c0ac4317882a2b82188cae70623204c188ca7115650c3e1cf8ae0861b239c56f430b8d762b4217dcadf05f70d4c178c2f706750bbe1928adc85d72b3c175c68b05d72dcc34742e593d20b964f6816085c71934171c65715d50b8656782e185320b860ad82e18ca61a2a138c6d504e10b7e06a87c085bb2b2c16ec60505bb215c2e242db93ca0b6e4f0816085b30ed416cc51f05b3164c16cc2a705af2ce42b142d586aa13320c5c18b05ab1b0c56842cd850a2b82165c63305971afc3e042c9923a0b261d28adc858f2b2c163cb03007b00f456542bd857a3b5215dc2bb1e690b1615e8ed685870af476c42c185763cda15ececf057b05ec76842bb9e5e0aee0be8f3084f31ccc13c42b987ae0ae61da841484fb09f477642b784fa3bba15ac27d1de10ac677f82b187d63c02156cf57055b128c7ac40a1899a028626880a181420a7a155c3bf06f90aa656182a9876a0aa656482a9957a0aa657382a989160aa628f8560854f0ed4153c593054f147c2b342a5959e0a9614c82a582b60a963298686854705ec0ac42a1800e10d20b4c169021d0a7e24d829f892e057a14ec81310990a6e4028ad4853318bc14cc63702b507364cc81cd9336073656881cd846a073214bc93f052f0f4456f429582f20a5626e837c8527197456a429194260a4650c8291891a159a147c17b051f13dc147c3df07190a3626b828d96621342145ca13051728642ae428995c20a261ab82898b3a104a143c80d10990a161cc828587260562141cad705072af4141c81b10990a0648e810e84ff284c13fca190abd09f6773827d800a3ba2128c73f04a109ee499827b9272056a11bc23704f71e3c56842798e5a058213bc605117d09d648d82759232056a139c06904e717945654081826e02062078081810209ce042815884e31b8c0b0426f930a09be4c7816084db122c136c235099909ae1b28ae084b7289c12dc4f915cd05a60b48ae084b30f1c12cc3c304b32b3c12cc60b15bd0956291825594ea2b9a129c58915cd09463a2825183b609460b0825182fa057a127c58715cd09364228ad684970cb456e42499f523ee2123cfa71f7100060008ea8848b0004753424380023a92120c0011d4506760ce8d5e846706746ae422d833a356a115c19d1ab108a60ce8d56844f06746aa401f803e33aa07ec0fd19a9089607e8cd2844703f4668421581fa333a108c0fd199905ce0b98cac83ff05cc65541fd82e632a20fcc173194d07d60b98ca4805300a464d41f380523262099c13318f907c60998c7a81ff03fc62841eb81fe313a06cc0d9186907a606c8c328347068c61241e38346308a0cfc19f182907860cf8c12817302e4602409981322fca0efc09917e106ae0d58be083bb06ac5ef402b80562ed20ebc02b176506660cc8ba283a306645d041c99f562e320e2cadb0b79070656c8330837f2b6418e41bd959606f601c81bd95ea00ea0dbc84d15ad010e0218aca83671b4c0d9c6dd02c106b636c81ad8dd605820d3c499034f12740af40019d3a00060008e9e833b35440cec1751aa504de2088ae0826b358409ac78f1ac500a60998029990200a6014819c826703fc099c135026500a609a80298052315a07fc0d901ff03fc61b413581fe04d609b8c3a81b330bc06ccc3101ab035406ccacf01b318d406ccacd01b3036456540d581aa2b32099cc530267317c63340ff81fe04ce0d18c2681ff03fc099c19f182d03fe05c80ff81fe301a05cc099017302e45fa409997da02665f780958132025656780958c0e025604a8aca803f03f400fc01f19ad03f666480fd82ee332a00fc01f01fb00a407ec13701fb331407eccb101fb317c07ec13301fb31a407ecc5501fb315c07ecc4501fb30e407ecc2f01fb03f4566413382e604ce00f8133817204ce07f8133833e04ce09b8133834604ce662813398be04ce6638133995a04ce0cd8133993204ce63f8133826a04ce5fa8133980e04ce09981a7982e069e6138c3a833732cc0cdccb10337) (ReplayFast.packedGroup 6 0x2b74092c91d024b295c092cacd024b0dc4092c69d024b1a7c092cadf024b0dec092c853024b122c092c21d024b0254092c34d024b24cc092c237024b2b9c092c2d9024b0b34092c003024b09ec092c191024b049c092c125070f0d9c1c3c8d9070f2b441c3c5e115d508de56a8237902608de5118237846e0a6a1c2c999070b0d9c568435b89160d6a1bfcacf06ff122c1b9436b897e0dae1b5837f959e0dce159835a86d708e41b5cad706d708ec1b5c38106d708d41b5cad106d721341b5c33706d7036c1b5c35d06d72b741b5c12d06d724741b5c99906d7295c1b5c25b06d712dc1b5c3ff06d70d5c1b5cb4f06d70d941b5c14d06d705541b5c37106d71a7c1b5cad506d70c441b5c8130b050d6e096835b880e0d6e5a7828a846f2b7c11bc21d046f025411bcad5046f0d3411bc7a504f5039e073823781da2ba210cc6bb0e4104b650c812d9ee204b61c0812d86ba04b656e812d86ae04b656f812d969e04b61b2812d829a04b60a8812d82aa04b60a9812d942604b67c8812d942e04b61c2812d82d604b61b8812d86f204b61bd812d959604b642c812d95aa04b6399812d86e604b6245812d95ae04b634f812d8d3a04b6566812d825a086620a82198ace0866047821986ce08665688219862208664cc821987d6086609a8219855608661bf8219867608660b48219800608662f4821983220866499892e83232b740c8c15b032309d40c8ca570323049c4464135819e04d606b833a825b0554096c14d025b0d94096c357025b0d74096cadd025b0de4096cacb025b2b54096c733025b0dcc096cad7025b317c096cacd025b1a74096c69f025b122c096c745025b0d6c096cc87025b0e0c096c37b025b0dc4096c16b025b0a5c096cef5025b0d34096c095025b04b409ac235026b061c10e412d87f604b6565812d82a604b656a812d8e6604b61b9812d95ae04b6245812d8e8a04b650b812d9d8a04b65a7812d86ba04b61b2812d862204b609681358f6604d60c88135853604d610c8135843a04d64098135866e04d62a48135896e1612096c35d025b2b74096c381025b2b44096c999025b0fec096ceff025b0efc096cacb025b2b54096c733025b0dcc096cad7025b122c096c739025b1d04096c745025b0d5c096cadf025b2164096ce2b025b2d3c096c351025b0d94096c151025b0554096c12d026b178409ac883026b21f409acaeb026b295c09ac8d9026b0d5409ac25b026b2a9c09ac21b026b08dc09ac549026b087409ac3770b1504b60a9812d870204b60a6812d95aa04b6399812d86e604b656b812d95a204b609a812d9a7204b63a2812d9a3e04b6658812d83e604b60b9812d998204b607e812d803e04b6637812d83e204b664a812d83fe04b665e812d844a04b6674812d9a0604b6682812d9a3604b669a812d9a9a04b60ce812d9ade04b666d812d99ca04b6680812d9a2e04b6698812d9a9204b6119812d9ada04b66c4812d86ba04b656e812d933204b679d812d86da04b66d2812d9c0604b6245812d9b9604b66de812d9db604b61b5812d9f0204b672d812d86ae04b6743812d86ca04b6756812d969e04b66f2812d9f4a04b6123812d9e2204b67a7812d82a204b67ac812d82aa04b6739812d9f1604b6004812d9e8604b609683879e4e0e1e39083878e4a0e1e4188387846e0e1e3c6838786fe0e1e6fa838785360e1e10e83879ec60e1e6c58387988a0e1e3d38387830a0e1e0c783879b3e0e1e0f583879ae20e1e0af8387853e0e1e6dc838798ca0e1e6c1838783760e1e26a83879b920e1e63b83879b360e1e676838781560e1e6f0838799220e1e6da838799f60e1e72183879be20e1e0fe83879b8e0e1e68983879c020e1e65d83879bba0e1e69683879c320e1e11183879bde0e1e6a2838780160e1e67183879bfe0e1e11683879c7e0e1e67b83879c2a0e1e6b583879cae0e1e687838783260e1e6bf83879cda0e1e69483879c760e1e6cb83879d060e1e6a083879ca60e1e6d883879d320e1e11583879cd20e1e6e2838780020e1e6b483879cfe0e1e6ec83879d6e0e1e6bd83879d2a0e1e6f683879b260e1e12283879bfa0e1e6d683879d6a0e1e70883879b860e1e7608387831a0e1e6ea83879d9a0e1e71b83879bd60e1e16183879c9e0e1e6fd83879dca0e1e73283879c1a0e1e15a83879cf60e1e0c183879dfa0e1e74883879c6a0e1e785838784860e1e72583879e360e1e75983879cc20e1e75f83879cee0e1e76583879d1a0e1e162838784820e1e77183879d620e1e15b83879d7a0e1e77d83879d920e1e7838387857a0e1e78b83879dc20e1e791838784fa0e1e79683879df20e1e16083879e0a0e1e7a083879e2a0e1e7a583879e420e1e7aa83879e560e1e7af838785760e1e7b383879e7e0e1e0ca83879e920e1e7bb83879ea60e1e7bf83879eb60e1e7c283879eca0e1e7c78387832e0e1e7ca83879eea0e1e7d083879efa0e1e7c983879f063e32188cadd06232b44188c99906232b54188c73906231d04188ca1706230544188c15306232b9c188c311070f204c1c3ca23070f28f41c3c29b070f0d2c1c3c7b3070f1e941c3c15b070f25041c3caeb070f17841c3c88d070f02fc3924385969e0e165678385878e0e16159838589160a2a1c1c673070719d41a642f585ea2b5a1c0cacd04d10dfe56a837f81e6))) (q (q (ReplayFast.packedGroup 6 0x36465c41ff992e07fa162cc9503fd07f664881fc83f30b140fc419f991a07e206cc19f01b10b16647819f833e31c207fc19f18e9026607f809883d707ac04c419f98c2067e0cf8c488587067c626402b80560d7a160c40506bd091e7d18246857b3e9412341c99712072215dcb8b039106560ca838e832f065c1a74195832a0e420cbc19706d10ade15b83a2856b0ad41ad42b7856e0e9215ac2b506d50ade15b82c0856b0ad415d42b79e460e9a15acf2106e509f613e83a8846708cc1d5422d845a0de213ec2bd056908ce11982b6845b08b413e42bd857a3b92119c2331dc508b61168ee0857b0dfc161423384660b12116c22d05790dfe76083ac84673afc1d7422d9d7a0dfa115c3bb073508a61e083b0844f0f141db421187ba0f620fac3e1070107a66d383ee833b06741d041e384660f420f0c22d07a9077e11583f483bb08a420041d78706075e69d8226834732d410840d9991607d205cc0b901b1067e0cf81e8817302e40d1419f83ae078a05cc0b9033d075e0f081d79806075e0ef81d7978e07720e4c1d7039307245cf42499f42092612483979f3a0e5e7cd83979f320e5e12383979f4a0e5e5b38fa2810302045704295872e0a521a4c99306910cc61988ad6855705e4155446386c2118a061c1130185119e4268ad6858f0b1c02142b985722b82065c0030195015e0b6805688c3002423a445d8b062b9a22cc80915a9115e4258ad688ab213c56b445190022b52227c80315a9111e5568ae6888b1a2c567403f807e2b2a01dc03b1595110e4038ad488831a1c567443f918e2b7a21ec005125d10ee0bb86b28873000c316443782fa25f221ac17b122d10ce4478adc88631614573442f8b022b9a216c58b15cd05c644a8adc816f05c405b442b8e4e2b4220cc41915c110a63918ad0884f1ca456844258e422b42211c72515a110863448ace883f1a14567410f821e2b3219ec33d15bd103e2078ae086fb05e41be4417882e2b82020c041159500e601c8aca883b05c430d441b91262b7220ac88d15b9104e4488adc8823222c56e41f382a207ca128c1e704a109562d4825586ae1332038c071159903ce45f8ade81c7095456a408b81c6022e0798158810b0214045c08b067d07ce0a181f2845f2b44117c2710e4d05d60ba822e881b2b84206c3c3081b0d5c20744098e6610264df8762805700ac5e5440580562f221c1c3831ac910061c18d6687eb0e0c6b443f39b7a37021f8cdbd1b850fbe6de8dbe87c337946f443dd9bca37aa1c0c3811bf10f661c08dfa86ff0dfc764437986f23be21b9c3731e550dae1b58f3e86b70d6c7a4436986d23dd21a7c34f1ef90d561aa8f8c87ab0e0c6b543d1870635b21e7cdbd1b890f366de8dc6879736f46e443c59bca37b21e0cde51bdd0eee6f28df0876f0e046fe43b1870237fa1d7c37f1d950eb61bf8ecc87570de477d43a986f23bf21d3c3731e590e961b58f4087470d6c7a543a1870635ba1cdc3811c010e561aa8f8e805300a4673439186d23dda1c7c34f1efd007e00f8d02871b1afc565438b87162b8206ecad101bb1c8c06ec0dd0e410e2e1d08acc87132b441c4c995070f1e343904385932a0e164ce84cc83e703a40b040c98f3a1f02063c0c70193032414d41d18f361f020d5c6530357196c0ad419b812a066e301819b8c16066e17d8aca8333104c57041738a3e161a080cacb020300e4080caf7007d03f657080fd882e03f65a784148133317c632401f803e00a607e8029959a00a60b9802981fe00a606c8029834600a60cf8029817200a604c8029835600a60158029979200a65e18029805204066608101996204060f58101820231120b9c173033304cc0cccc5f18c905ce0148173998605ce0ff8173998205ce0cd8c94805700ac0b9c19902e707240b9cb8b02e72e240b9c1d102e72e6c0b9caf9173900a60b98029805207ce0f881f398de07ce63681f383e60e166438385964e32221c1cd61070708ec6b1438195aa0e061c0838395ce0e0e6fa8383904e37ca1c0cdf507030b4c6f9437f9d860dfe0bc8ec486f32b841bcc37906ff2b3c1bfcef506ff0f2c77943799dea0de614b8ef286e73c941b9c0071e4d0dae79d836b86c23ce21adcf4306b700247a2435595aa0d567c5835584aa3e221a7cf79069f096c7bd434595a20d164cc8344869b0a7c12940c381860d3605e8aea8623178c188c6bf0e41004e0a6801382aa004e1b2801386ae004e1ae801395ba004e009831195960c461bc8311959e0c462458372846f096c11bca25049d04b6715812d90b238b2092ce43024b3914092c877024b21ac57540138702004e1ae801395ba004e0968013923a004e1ab801395be004e5a7801386c6004e1a8801386ca004e0a6801382a2004e0aa801382a6004e0048013869e004e1b5801386fe004e1b8801386f2004e1bd80138706004e245801390b2004e1ad8013855e004e56b801395aa004e1b680138d3e004e34e80138e66004e3a080138e72004e56680139432004e5098013870a004e52b801384b6004e09280138316004e0c38013831e004e1058013830a004e1aa80138f82004e56880138622004e14f801382be004e3c680138f4e004e16c801389aa004e0568013859a004e067801381c6004e1318013821a004e167801385a2004e0208013802608de0068ae8824b) (ReplayFast.packedGroup 6 0x5821c6cad1071b09cc1c6c067071b0e34212410382c2040e0748103820610ea239cd9308e513f60d684fd80121302239c39108e707d41db445f8306117e733845f9d02117e1e5845f8756117e731845f9cfa11ca16ac45f05a903de07b815889f70b2427dc39d09f7295c27cc99915b910ee228843b887613e636b82e289eb28a40b044f39dfe13ce78084f387b613ce1f18158867b02c419e44ef8cbe13be32a815a89cf139c56b44ed95a213b621584ed96d210a2275c3d107290be671582f985f238b2274cb1f05e9139e11c84e78b3e0bd21afc99906bd139636d84e58dc20b8a271c74509c71cfc0b0424b84962b7226fc2d315cd128e55184a389462b9a179c2f30499137656784dd83560baa136c5a904db117c136c35d04d9136e5e184db80e22f12264c48b098f16a4263c35d014d13167ac84c5834e3d5a261ce73098739c4261c4ad0987226c57541a59eb2069616d8f5681f733bc07dc1a519d903e607d80f981f20562260c1b1065112fe0bb82e4870b26641c2c35f07090bc656f82f181260bc225ecad1097b261425eca57097b051c21544ad9ce612b64538e7085e30bc456f434784fa0d1e1b583479e2e0d1e6bd834787b20d1e6c983479d660d1e1c88347878a0d1e0fa83479cfa0d1e1db8347868e3982241c4ab036d110e4db816087eb3bfc1fac2ff1e010fbe7ac83ef85ca3d5a1afc35d15b90bfe4a48442842b3d6410ac9e71ead00ae160802b805608560fe8215844608566718215842a0bfe0fc82ff9a1e0bfe1c182ff86d60bfe1f782ff844a0bfe67282ff99f60bfe68a82ff80520bfe0ff82ff9a020bfe68b82ff86fe0bfe69882ff86f20bfe1fa82ff86be0bfe69682ff86e60bfe6c282ff9b020bfe24182ff9b360bfe6cb82ff9b260bfe1d882ff874a0bfe1d082ff872e0bfe1d482ff875e0bfe1d682ff83ea0bfe23482ff83260bfe0c682ff876e0bfe71d82ff9c6e0bfe71a82ff9ca60bfe72782ff9c960bfe73482ff9cca0bfe73082ff879a0bfe74082ff9cfa12b2150c2ff054112d651084b59306295a259c873096721a457544a595aa129607184a589561292221c94502b50fb656a83ed84a2110a1f3c3e707db0fb457444b19ce612c64508e70895f3954257ce51095f11bc257ce69095f3994257ce7f095f39ec256c3cb08e70f14239ceb508e73acc239c473095b0f64256cf1704f912ae4068ad4839f073c0af44a98a3a129e57384a790262b52252c79b0885052e21f814b829603ca24ec60115d5126672f8e788923397c73a43ab9c62391a0c1ce311c9905fe1d5818281b303640bf4485875605fa1cbcd8f072d07a66c781e883bb07746bb41d783ae35da241c1dd1af90e3e6858d24869f0d3c69543839a1634aa1c0ccdf19e507e666f8cf8834707e40d1419f833e068a06cc0d906d30e3c1b4c38306bf0e040eec1dd06b70da41a7c35f05830d6c160c34f042b08540fcc0ff03f100ae015848281730b0405c41eb858207aa04cc2c1013111e6160848281b30b0406c438f85820e3a1c1c2c107050e06160838083bb0b040ee436985820da21afc2c106bd0d6e160835a869f0b041a74215858208520fcc2c103f10b0e16082c281ff0b0407f43f7858211e2199c82f13b90c7e1fb831e826714cc1994099813204ca241c09918ed11e604c848283d707ac23c42c3858631ca05cc0b918e5120e1618c7888f302e463c40ff817203fa1cac3951f2906567b0819488eb3d7c0ca43d59ec20f521e8cf5f07a90ade15b8f5484fb0f447aa423384fa08ca1e7c3cf046511ce13e8f0a88e30f3c78540019d0a00021e6ce85079911be74183cc88db396473644699cae39b2202ce591cdd002e0058e408777002c71f43a9877638fa115c3a904550e9e1d3822a87630ea41d84401874e0ec21facd891b3d0fce6c38d9e87e3361c6d0419d9a6a06721bfcd3703390b1669b837e803f007c68e41ff803e346a0f8c1f103fd04ce09982c487df07c416242c38586318a05cc0b918c50f867cc8f9e83932e6c0e443dd973a072215dcb9d05750ad615a8f52846708cc78643d984663c1a116c22d1e0902e605c8c4a813302e404c42c381720b0a1cacf8507290d567c18354832b3da40ca43d59ece06520cbcf65032d0ade78e82b687a33c6c15b427d9d7209f21e7ceb704f9000674d8000879b3a6400042459d2e09121e5ce950489090e7498242878b3a4412142419d1e09021e0ce8d0481002e70d800a8777386400541939c2a064a0c6ce110319060e7078182876f38340c1417f9c1205fa115cde304550ec66f0822a8453377c11443af9bba08a2113cddb044d0eb66ec82268423375c10841f59baa084206cc0d903e90eae6e881f481b303646e943a99b760f2a1d3cdb907950e966db83cc874736d41e643a19b660f3a1cdcdb1079d0e5e6d783f0872336b41f8438f871e0fca0f4cda907e5036606c81e8871f36ac06cc0d91b190e0e6c880d981b235d21c0c0d91af106766a6819c86ff353c0ce41e39a96078a1bccd4903c507866a381e086e735140f041df9a86077a1b5cd4103bd07761b581dc83af34f40ee40d981b2075a1b5cd3f01b3036469143699a4e036606c8d0886bf343406cc0d919e10d6e67a80d981b233721a7c0d919c1089665e8224844732ec1114215869e08520d1ccb70429036606c81a2869f)) (q (ReplayFast.packedGroup 6 0x39ec138cda504e3130c138c2710a171784211446183161186159846195aa1186285846195a211860c3846195961186319846195ae1186230859788ae165e5ba84548a172b5c285cac70b1d118617584618fce1f0216ecacb05bb18cc16ec5e305b9112628e846083ff3e440ffc20103ff16740ffc20d03ff2b2c0ffc37703ff13540ffc18503ff063c0ffc24703ff0dbc0ffc39503ff3e040ffc44903ff07fc28545138862144e59e842c805b00b4574450b8402142e2ce850b841a142e565850b86ee142e26a850b830a142e0c7850b8892142e0af850b8a26142e285859788be165e1fd842c88b716c422d458f8b1e2b5a2cace4f0b2b392c2cace650b2b39842cace810b01163e3c6824c8b1b18cc2c6c605083d04b617c812d825a2b7a2c5c1ab0b1713742c5c4210b1724cc14c458995ae1626406845685a72b9c169c2d3049d161e40d84568b0b024c10e442f95ce10be127842f96c210ba269c4cd09a72d8426945839cb6160e29083aa8b0339f42c0c2450b0315ac2b942d195ce0b461f482d185a2093a2bfc3e515d110ce219857f96fa10522b9c54b0ae712fc2b9ceb3046515be122856f846615be759856b878a15ae121856b8a1239da20bca2914ad0f8e57083e3882e0f8e5ac840e87b70f8c1ed456981d605821edc3db0ad30bfc2b4c00302b1052e1e4814b878e052e1e1814b959e052e56f814b8c0a052a13bcadf04ef215c13b456395c2158e1ae8563873a103a2accd0f0ab334442accd050ab303ec1c045579ec6155e1ea8557872a155e124855787c2155e7c98557855a155e1aa85579eb6065a2aac51715a9154e73b8553856a154e1e085539e2a154e758822c8aa33c542a2c2b51eb5006e565801b87ba006e00d82ba81cb3114072c0e5188d146e1118540877b34841dec7351a3d08ce75a823384660ef61ec855080b7146c722403f80b600fe007803e87670ecc1decae1077b0ef42a2c2850a890ece1d98ae08a3721d472145078f461f021d9c3b30a0f0f5c0cc43bd95c20ef60ac83bd850a0ef61de840e810b2b84042cadf010b021428342f98a360be617c8aca8aa33c5c13e454d9d661536758854d87b21536116854d9e2e15322a7cd710a9f35cc2a7c7a715a9153678a82b48a973d8c2a5c2ad07a1151e722854790e2390a260c4c119d915161ef81368a870cec09b453989a214e62b885608a0f0ecc0cc44db9026136e2788ae684ab122412a42ef93320bbe1af82ee895f2b34257c39d095f019c087447d8a3a11f623e856688ff23a420742d785ae159a22fc51d08bf11fc2b34347901a2b52149c5390527141c1a3407380e60a4a1fbc50707ef14e422f43698a0e0da629c84ae8057136c015c539005701cc015c50700550d6e26d835b80e60da2160c0730583136c1ad419d89b6067603982c0803f007c0ce437f803e0dfa162c01f058902e603980b883d701cc0f542c380e60b0a07fc07301fd0d3e03983f6844b01cc112c4db069d07e626d81f8834701cc0d140998132089223cc07308f10f3e29c83ce846714e411942b78a0e0ada1c0c4db070109f6283827c856b141c15a44718a7211c21ecc53907b108b629c822c81b301cc06cc4db01b1077603981dd89b607722a0c4db19c514fe26d8ce4805300a4680453d8f360b2a139c47704e712a42b2407184e601c60388ad08a770b4c29dcae70a77204c56a4529877e0562222cadd088b215c294430d84e60c360328428860f2b3c183c1ab08890bee17d830795ba0c1e56f8307932e0c1e2198307882a0c1e183830d861a0caa248c89f0923225c57540af815e124605684d8889b034c226c189053d085e04a82178c16085a180c49b0603113426a41d38602074e42c8adc839f074c0e742a19ce60a864528e7081532b9c054c45d015310c4054c0a903ff14740af418988a60a820c0c181031306240af41f1878207c612081a18a12124200fc029003f07fc00fcd07003f341400fc01f034333b40d0cb2f19dd026603980998132068664481a1990e06860d081f08a133a1c284c5091d1114e676d853987163b72283cf4f0a0f12347a640298052136e66c84db8316336a039cbc500e701cc26dcadd09b7136c283cad10a0f17a45e14073978a01ce566807380e62f0a00fccff003d07c623c81f085f30be4283c50715b914de511815a8a6b069c1ac450f8a1e2b5207ccc4501f303e4623453381c61592298ce2b0a630c04716452f8162057a1a6c34d15cd0fde62f83f68a5b0bdc01c41ad835a10aa059c0a7016702cc268445b88b614ae1ae84cc81a71344069cb4909a9033606680d381a60a6a1a3cd39068f143c1a3c4c5068f34a41a3c34707a114a62f184108a4f28ac52b42c9859204da23dc47b02bd140656885018a0210aa292cf590a4b069c7ab452381c2056225fcead097f09ac75541a7897e069a290ce450a432d14721451b9c56146e1838e2c8a331ad43e0429388f20a4e63782928a2f31bc28bc65d18d914566bd8d928a2333bc288c4fd19d9143e690850f84a2347a07acc4501eb03d4623450d9b260e42284ce730a132d2c738429388f20a4e63682928a0f38ac283c85b1c5914166778505835a33b2281cad10a0708bc281c2710a032dc421344ff83ea13fe75984ff876e13fe1e284ff9c6a13fe73e84ff9c963982059c0b302bd10ee360843b8d6a) (ReplayFast.packedGroup 6 0xde1b580379af600de6c98037874200de1d68037831a00de71e8037803e00de1f98037876200de00580378b2600de0c58037860200de1b0803788c200de1008037841a00de052803780a600de1bb803781a600de72d803788da00de56e8037825a00de71b80379caa00de7348037879a00de268803786a200de1b28037830a00de2cc8037857200de15880378d3a00de34f80379e2200de2ad8037877e00de7c88037811600de1348037806200de01080378f8200de16f80378cca00de50a8037821e00de14d803788b200de034803782a600de2128037884600de3bd8037907a00de0748037832200de0b0803794e600de02d803784e207fa010cacd0043022c010c26900433e04010ce5b0043362c010c54f0043347c010ccb100430264010c53f004300a4010c479004307f4010c22300431504010ccfd00433464010cd3100430de4010cd830043366c010cd050043344c010cd2d00430dcc010cd7f0043365c010c3a500430ebc010c1930043317c010c0f5004302e4010c19f004307e4010c559004334a4010c36b004335ec010cd9300430e84010c3ad00430634010ce3d00432b74010c12d004338dc010ce55004339a4010c01f00430fcc010c3b10043002c010c46d004312fc010c0a500430d84010c5930043091c010c2b100433a1c010cadf00431e6c010c7a300433694010c391004307d4010c3b7004338d4010ce5100433994010ce8100430f2c010ceb5004300dc010c10f004301a4010c02102671094099c3dd026720f4099c19d02670644099c38f026712c4099c1d702670da4099ce7b026707a4099c55702670f14099c48502673acc099c18302670f64099ce6102673c5c2a94037811600de56e803795be00de067803782b200de50a803782f600de147803782b600de055803788c600de0af803788ca00de2358037801200de2248037826600de18f803782c200de4508037838200de43a8037808a06fa018cacd006300c401bc03702d1014e15c80538b26014e565805385ba014e29e80538596014e56e80538f4e014e069805386ba014e2b18053853e014e09b8053877e014e02985798af615e62bc859b8116098a2ccc5930b332b342ccc16b0b3320c42ccc4250b3301c42ccc5990b372b2c2cdc2dd0b3718cc2cdc6050b370b2c2cdcadd0b371f9c2cdc5630b370a5c220446195ae11862c98461959a11860b58461871211861fd846180e211862cc84619596118616e84618c6611863028461859611862308adc8b3305ac2ccc2b90b33164c2ccc599159913fe0b584ff857213fe15784ff95ae13fe0e184ff860213fe2c984ff959a13fe56a84ff856613fe10084ff841a13fe0c584ff89fe166e2cb859b8712166e1fd859b80d2166658d859982d2166606b8599819e166609a859982b2166618b859989ee16662a4850a8b2f08042cbc20d0b2f0ddc26a450b90260b4a27fcacb09ff0b7427fc63309ff181427fc2cb09ff2b7427fc52b09ff0fec230c7e708c31104230c2970ac50fee56b83fb8f1a0fee56384668387070c180cacd06032b44133411182222b52149c29307a10446157811182220c061e48ae6852712c41b4418188f206060fe8181844606062a081819b4a060607a81818736060605c8181875a06060cf8181831a06060fc81818ab2060671b81819a520606727818186d6060673281819af6060674081819b2606061e581818722060627f823282230abc088ca1302232b84088cadf02231184088c59d0223091c088cf1102232b54088c50b02230604088cad102230f24088c36f02230804088c20d02230e14088cf8102230acc088c1f70223347c088cd8b0223083c088c18b02233e44088c3010223063c088c18502230ddc088c0d302231344088c4d502232b74088ce5b02230e54088ca1502232864088ccb302230acc088cc8702232b54088c517022311e4088c1fd0223088c088c54102231674088c2b102230444149c3fb05271524149c0a9052710b459e41119b9604462a781119a72044665981118132044629f81118052044667e81119a320446698811186f204466c181119b36044668281119a260446696811186e604466bf81119b2e04461d28111875e044600f811187e604461d881119c0604460c981118016044609681119c7604462368111897e0446568811195aa04467b1811195ae0446743811195be04462b3811188be0446071811182be044605681118156044667681119c86044667b81119ca6044668781119cd204466948111879a04461b581119af604466c98111874204461d68111831a044671b81119c9e044673281119d0204461e581119d6a044623881118ae604461498111878a04466d281119cf60446406811186da044625281119ce60446738811188aa044632681118222165e45285978f1609c21e4cad707932af4198430195c20c062ce830195960c0616e83018b1a0c0656e830194320c061e4830186ba0c0606983018ace0c062b88301959a0c061ce841883030acc0c0c59d030308040c0c20d0303061c0c0c301030306042cbcacb0b2f284c2cbca190b2f16342cbc3c908bd142e566826884e32b44138c4bf04e304b4138cf6304e33a1c138cadf04e30eb4138c18d04e338dc138ce4f04e33994138ce8104e30f2c138ceb504e315cc138c47104e30f14138c29304e3)))) (q (q (ReplayFast.packedGroup 6 0xe94018c3af0063064c018c00b006303d4018c0b90063067c018c1f900631564018cd2900630dac018cd7b0063364c018c3a100630eb4018c18d006338f4018c5a900630e14018c4c500632b9c018cdcb00632b54018c16b0063153c018ca190063284c018ca1500633e44018c51100630e04018c38f0063075c018c397006307d4018c3b7006338e4018ce5500631014018c031006f00dc029ca2100a7288c029c1ab00a70a6c029c44f00a71e8c029c16100a70024029c01300a7029c0af40378b5200de123803787c200de7b1803795ce00de1fa8037959a00de788803786b200de0d3803781a600de56e80379cb600de0968037897e00de71a803784d200da020c3b500830efc04540379d0e00de56f80379f0200de52b8037872a00de149827480632b34018c0e3006329cc018c5670063056c018c3b500630efc018c17b0063288c018c08b00630564018c0cf006312bc018cadd006309d4018c26914ad00be010802f855e00be573802f957a2b5a015cad700571e34015cabf08cd008656f802182220086157802195ae00860e18021860200862c98021959a0086106802183160086010802b873a00ae1c5802b95ba00ae16e802b942600ae017802b943200ae153802b80560a12017cadd005f2664017c201005f0834017c18b005f178c017c445005f0e24017c26b005f0ddc268402b855e00ae56b802b959a00ae1ce802b9cb600ae701802b9b9600ae6c5802b8a9e00ae107802b9a7200ae0fb802b9a3e00ae0b5802b996200ae04c802b8a7e00ae014802b856600ae643802b95aa00ae28b802b88f200ae0fe802b844600ae2a0802b99fa00ae68c802b9a6200ae1bc802b9b0600ae6cd802b95be00ae0e1802b9a0a00ae689802b9a5a00ae1b9802b9afe00ae6cb802b874a00ae1d7802b832600ae62f802b81ea00ae05c802b833e00ae0fc802b8ab200ae694802b86d600ae6bd802b9b2600ae1d0802b875a00ae0c6802b9c7a00ae56e802b825a00ae71b802b9caa00ae734802b873e00ae180802b871600ae4cc802b942600ae0c5802b85ba00ae7c0802b8b2600ae788802b9d0e00ae00d802b833a00ae1c7802b83ae00ae1cb802b83ea00ae1db802b9c6a00ae728802b9cca00ae740802b879600ae017802b84b600ae52b802b943200ae563802a805f3a1c017c2af005f2b5c017cacd005f0e74017ce5b005f380c017cdcb005f362c017c54f005f083c017cd39005f07dc017cd1f005f05ac017ccb1005f0264017c53f005f00a4017c2b3005f321c017cad5005f145c017c479005f07f4017c223005f1504017ccfd005f3464017cd31005f0de4017cd83005f366c017cadf005f070c017cd05005f344c017cd2d005f0dcc017cd7f005f365c017c3a5005f0ebc017c193005f317c017c0f5005f02e4017c19f005f07e4017c559005f34a4017c36b005f35ec017cd93005f0e84017c3ad005f0634017ce3d005f2b74017c12d005f38dc017ce55005f39a4017c01b005f0674017c38f005f075c017c397005f07d4017c3b7005f38d4017ce51005f3994017ce81005f0f2c017c10d005f0424017cb1b005f0e7c017c301005f0e2c017c999005f284c017c18b005f0b74017c18f005f0614017cf81005f164c017c69f005f3c44017c20b005f2864017c02b005f1e34017cac7005f0fec017c8e1005f10ac017c4bd005f2854017c813005f2034017c53b005f203c017c4fd005f098c017c7a7005f0144017c7c1005f0104017c675005f19cc017c859005f0d34017c0f3005f10fc017c171005f038c017c9b7005f0464081402b9f2200ae0c2802b831e00ae096802b848e00ae158802b8a9e00ae107802b9a7200ae0fb802b9a3e00ae6c5802b840200ae106802b8b2e00ae1bb802b897e00ae268802b9d6a00ae203802b88be00ae0af802b815a00ae055802b99da00ae721802b86b600ae725802b805600be242802f9cc200be2ab802f875600be73e802f893200be1e2802f87821532010ca1900432b7c010c111004313fc010c0a5004305ac010c2af0043070c010c3010043164c010cacd00432b54010c2b300430804010c20d0043062c010c4610043014c010c03700430c5c010c13500430084017c2ab005f00bc018cb1b02d1008656f802183160086106802184020086088802182d6008656a8021855e008656b8021959a0086180802189fe00860528021856600860e1802186c20086230802180a600862c98021806e008618b8021826a00861bb802189a200861a8802186ca00860698021830a00862cc80218572008628b80219e2200866e58021990e00867018021841e008669c802183ee0086045802180620086087802184d200860348021884a008641e80218322008632d80218266008601081bf9f22284a099c29b0267284c099c0e305ad00de7438037855e00de70180379b9600de6c580378a9e00de10780379a7200de0fb80379a3e00de088803782d600de6588037813200de29f8037805200de1598037990e00de56a80378a2e00de23c803783fa00de11180378a8200de67e80379a3200de698803786f200de6c180379b3600de56f803795ae00de0e180379a0a00de68980379a5a00de1b980379afe00de6cb8037874a00de1d78037832600de62f8037959a00de07a8037817200de0cf803783f200de2ac80379a52) (q (ReplayFast.packedGroup 6 0x8b428acf1508d7040c235c2ad0a8904b60968514801711ac005c54f001714c4005c12d001500c6096803088e314c428d41818a9e06062988181825a0606235818087ef04b41fbc46b07ed0d6e2a7835b8a620d6a160c53105810676298819c844b14c411241a38a62068a0cfc531033d0eee09683ba875704b41d543cf88d60f3a0c1c12d03050fce235847081b3153c06cc53101b10ea609683a883bb14c40eec54f03b9075e2a781d6814b02941f9c54f07e50fc62a783f1814a0fc22c6c54f1af5160e0968e348b0311ac7584029805234c204cc09919f915ee0148d328af3153c6bf45738a9e360a2b7c12d1c6d15660968e3a8aaf11ac759455388d63ad2253c09919f50c667408318890731bc253445f988a02e210cc21915a10da62418ad6846711ac119ce5504673944119ce6b046739fc119c3cb04670004119c23306d30da422fceb308bf070422f4387870e2b422a8cb1b04c50cb64e2832c8a9b03d45664541988a150658e8c4689831304677437f9c960c6673082c588d60b120f8c49903e10b1673e856e847f0f7c11f40a58052029616280a595aa02961bf80a5877a34e2014c099005300a4052ccfb014b029418cc0fb1a090be61a18d06825b04b417ccadd05f30be418cc31915bd0b1669882c481330264298ccb30a6301bc658451588d614562a785159b161456694851583c214566bf85159b2e14561cd8515875a14560c685159c6e14561b485159c6a14561db851583ea14561c78515872214560ef851486330c64298c531159513d625884f5854213d627a815a8a7f2b34132453b9cca14ee725853b9d0214ee730853b80021602299ca190a67284c2b245218a960e5227fca7b0a65032635a80c885bb2b2c16ec6bf05b913e656a84f98f3613e60d5829a803b0f7400ec01d0575137e2a384df824a137e454815a897f11ac25fc49d097f39fc25fc3cb097f0f3425fce51097f0ab425fcf63097f0f4425fc573097f0da425fc3c5097f396c25fce7b097f148425fce4b1ccd129e3318ad4893b395424ece69093b39ac24ece5b093b1484727447f9b2e0e6a23dc3d908f708b423dcf170aa1027604e847b812e11ee1f0847b872a11ee26283d088d73ab4235c26b1d5503ae21580eb81d61f02207cacf081f107c207c40f05d51196470846588fe119656f846387862b82230c0711599117e725845f878a117e7338e7a835b06b4568444981c60a6a221c01902bd0c2e570830b87260c2a21fc51d087f11dc2b0443395ce10ce04e84338a3a0d3220dcad50837203420dc79b08370db40a9c15308b1103e49c81aa87ab010c1eacafb00750f4e2d48384876701bc1d9c16504990e3610b8ade86cb2b841b2c3b50ac50d6624580d285e701bc179c23b05e50c7e1a9840e86172b84185c59306170f7c18b430180ca0c06185815c85cf0b9c180c23b060314ec0db42ef85ce0bbe11d82ef849a0bbe22a82ef96f6137a174c06f05d30ba422a42b595c20ad62ce83b280173694005c099001733ec005c0290017344c005cd3300170de4005cd830017366c005c3a300170ebc005c37f00170fcc005c4010017064c005c00b056b38ec15ac479056b07f415ac51b056b33dc15acd0f056b34bc15ac373056b35fc15acd97056b0e6c15ac3ad056b063415ace37056b395415ac405056b02e415ac19f056b0e0415ac383056b0dac15acd7b056b364c15ac391056b07d415ac3b7056b38d415ace51056b39ac15ac3cd03010aae5168a56852f10cc56e429387320df2138cae104e30664138c40f04e30e6419d42238efe06da106c5ff0939082e14b820b87a62b3a0ffc41b03ff2dc40b8413d812a04f614b813d827a107a0e1c25903870f1c20f41c19cba07062908e5a837f12540cac3c30ab9061e4328aca80df01bc5664155829a05560aa832682d7038c0b5c29b02cf147c253415d80ca0576033815d8266057627c8ad082670194099c071084904665678119852e0c1a088c29f0223133c088c0d30223112c23d4103856a0652079c2b507a900a60148d18814b00a468b4099813214fa037c15d00df2b3c037c6a100df059c56b40698b1a2b3a01fc03f1595014e1b082ee806f01bc1c6402f9386110a00fca17003f062c00fc01f005f18bc017c7c1005f1e9456a401f95c2007e00f802e80633984018ce630063160c72e402f959a00be1338ad080433e04010ca1300433e441ca401f95aa007e157801f95ae007e010801f95ce007e409801f8222007e566801f8566007e0b5801f8402007e106801f8316007e56f801f8056007e2d4801f805e007e00f8031959600c616e80318c6600c63028031859600c656e8031873a00c6295803181a600c61ae80318ac600c60528031826e00c614b8031942a00c617f8031888200c60d380318fee0d2a00fc2af003f2b5c00fcad5003f008400fcae7003f204c00fc02f003f00ac00fcdcb003f153c00fcd8b003f083c00fcd39003f07dc00fcd1f003f007c018c3f300630444018c16b006332c4018c099006314fc018c02900630acc018cc870063145c018c479006307f4018c22300631504018ccfd00633464018cd3100630de4018cd830063366c018c3b10063317c018cacd0063380c018c20100630834018c18f0063061c018c18500633414018cd13006334b4018c373006335fc018cd970063) (ReplayFast.packedGroup 6 0x3ce78a80f381e6040e08182159ec6085610a854489d7182c275c25909d72b7c275c4890ab90bc656f82f187860bc21c0c1eb0703173c1c0c4a7070334b41c0c3730703365c1c0c39b07030eb41c0c18d070333dc1c0cd0f070334a41c0c36b0703364c1c0c391070307d41c0c599070339441c0c0290703366c1c0c3a307030ebc1c0c193070302941c0c3b107030ea41c0ce55070310141c0c521070316ec1c0c555070111f61e1847c867f13ac19f456b82c615ae0ab8ae88a0b14142b5c0fb15a10196565806580ca15ae00c82c6890f2b74243c335090d10763c5841d8bce1076471841d8c0210722afc0290abf366c2afcc870abf2b3c2afc5170abf11e42afc5cf0abf03dc2afcd2d0abf0dcc2afcd970abf0e942afc3af0abf064c2afc0a50abf0ec42afc3a90abf396c2afc46d0abf33dc2afcd0f0abf34a42afc36b0abf364c2afc3a10abf0eb42afc18d0abf14842afc0010abf2b742afc6570abf19342afc1250abf020c2afc1810abf16642afc1f50abf0f342afc541017111ce1b5847388e6020a1a8c3510abf127c268452f87d20c5a290ce550ad51466561859c89d7029c275c52f09a1117e1d4845e88731e9421c447788ee13ae28e8566888f16cc12642ff95ce0bfe17f844689b734a426dc5c31a2102de03180b6899f04a414b43cd87220f361cb83cd9b4a0f360eb83cd86860f321e3c599078f33dc1e344998f4614620c7c77b093106160c2818f831e057a24ec77d0933203c0db40eb8d6a03aa1f3ceff07cf0f9c78044878abe2b721c3cad1070f1afc1c3c5e3070f2b441c3c997070d027604e815e863313ac1f0408395ba020e24e80838002020e72d80839ca2020e11980839cca020e25680839d020dfa03fcf1100ff2b8403fc08300ff01fc18cce43063304dc18cce4b06330d7418cc4cb0633399c18cce5b06333d8c18c445f8326117a235c25b08d7136c52b42478a42091a04ec09d048d0dbe1b7824687c30f841234243899e090e24384cc830712640c1c24303070f640c1cf170307060c235455789ae155e59b84ce890f121c14f42bd8b4e138a123c247057b16b415e452d9a5a078a07bccf70131039662280e5988e039607280f6834305640d0c4f708b9060e78a8183834208b2018c1830061149e3c6824c8a43148457343f39a0a0fce69483f387060fce2cf83f38982170a120c9850a4d06862cd81a1834209021e7c29f079f057c1e7c44b099d0de62968aca856f0f3c15b427d87e609f2120c2410b01078e2bd81e2805300a41bc45538af60de204cc0991a29129e04c8d1283f3129c68941a3834607e20cfc19f03f105fe0bf8582848b09142a942438486155a0f1c1e30ae50de61bc857283c307842bc437386e615e22cec59d15ad08fe11f8ae0887f164421f422384462b5a246c48d13b116de24385d48a27144c57341ff83fe2b722cfcd210b3f079c68f459d901a06da2c6cd930b1b343c2cf43db9dfe0f6e1ed8f008ad739a42b5c49d1cb9077e0ef858c8ab30e6c2accd930ab30eb42acc3910b390f2e1e585528327064c2ac45099c96142672985099cd61426732847b9cc216da0f8c56b03e307c423d43cd8b860e3a161cc5f058500061e68001800214262848e7e8b3f34a41b545078306141e01885079cce141e73e83c19cee0f062b583c1878211ee2ab847b8b0211ea238c6b70a0d117e236854e84bf2b5412fcdcb04bf168c12fc1f50b7d07f623c81fd83fa097e238825f99ee097e0fc825f99da097e0cf825f84be117a1dbc1f5076d0e0605c8380876f0edc2cf45d5831e06222e9c0710ba114b6033852c8ba32b342e8cb1b021d173e0fe84708b9b260c293455f82e2157e5b5841488672d942af43c783ea0f1e68783c787220f1e69483c786d6364a1c0c19f0701025e04b843285672b84159c5a905670f1c159c2b30b9b122c145404f895e013e02783d4870312141c0c3810b9b146c0f445c98a2e02e22e3c28d0b8b15c42b343c5878a155a2e1c19f07010c6618c83d089273484249c1db1a3d0cae56f832b89260cae182832a8b7f0e3c2dfc3b70b7f075c2dfc5830b7f07a42dfce510b7f12142df432789220c9a239c4730b0509267c982488a6f0edc29bc5830a6f39442dd44478696111e223853794e614da2dfce6b0b7516f656585bd857616f61ee85bd802216f600b8ae88b77060c2ddce670b7700c42dbce810b6d007600e8aca8b730b3c57445ab95ba16ae24e85ab9ec616ae15685ab87a216ae72885ab846616ae29d85aa8b6f000416245b396f611522d8c3ef07a116ae258815a8b4f001c0af45a58a8a169672585a59e2a169673085a5845a169673b859b87821602290c52106dd15be1cb859a831b06342b745a39a42168e2718d1e86ff2b741bfce5b06ff04941bf453b95ba14ee72d853b8a8e14ea1bfce6506fd15fe1f4857e8b4307a42d0c48507ef0fdc2d0c1830b4307042d0ce6706310dae1b5858c8b3f160c725459d83ea165e0c68597876e165e2b785968b3707d42ccc3b70b05165e2c182328907120c636454f8706153e1b5854f8b1a153e6c9854f8722153e113854f831a153e2b7854f8466153e2c1854f876e14c60fa8dca8a370e3c0eb43d587aa2b2a28ac1830a2b399c28ac0310a2b39ec28ac56b0a2b39dc28ac5570a2b0f0428ac3d90a2b160428acf170a2b))) (q (q (ReplayFast.packedGroup 6 0x175a2f7c6650bad17b632d85d68903194c2eb432585660c92210c2b30841107e159841e867b2b7c19ec481067917ae1588ae0895b0dac256c1df095b34e4256c3bd071d117e2eb845f8bb2117e6d2845f8a2e117e23c845f8b9e117e62f845f959a117e07a845f8172117e0cf845f8132117e687845f9a5e117e2d9845f9b2e117e1cd845f875a117e0c6845f9cb6117e69c845f8aa6117e1f8845f8802117e1d4845f9b36117e1d1845f875e117e0c9845f88da117e56e845f88be12b615084ad895a17ae28285eb824a17ae2a285eb86a6002a2f4c5e30bd3118401c45e595c217962d48562871b0acc1c6c5d7071b082c1c6c3c3071b0e34220430785660c1e2eb830795aa0c1e18385e5835617963da829a8bbf059456642ab92320aaa2edcae10bb716a420645d98566321a2ebcacf05650c461888ad08bab2b442eac26f0359117e253845f8aa6117e1f8845f9b36117e1d8845f8752117e0cf845f9a1e117e697845f8b66117e6cb845f874a117e1d7845f8326117e236845f8736117e1d6845f88be17560c685d58b86175611985d5825617562cc85d58b46175619381f48b932b5c2e4c583036d171e2c1830082072b7c081c495020516fe67785bf837233b2278c25b09e313c452b45b386e616ce0f085b39a7216ce1de8d28890f194c243c65b090f121c0d545098b3214222d3cad50b4f1e6c2d3c8230535110e68784439a22110e68384438686170a080cacb0203024c080c18502030404221c0430887028c22142118052084623c82118b9e084605c8211833e084604c82119a5a08461b982119b3a08460ce82119a220846694821186d608466cc8211874a08461d78211832608461f88211876208461d48211871e08460eb82119b2a08461d08211875a08460c682119caa084620282118a420846193821184220d6e0ce835b871e0d6e0eb835b83d20d6e1ad85a7868636922cece430b3b0eac0c1cae103070ac40c1cf110305036607f80d98b8603661c780d983ae03660f480d88387082c0e145978f4e2b522b4c4250ad3109c2b4c13f0ad10c7e570831f873a0c7a2c6c48b0ab9068606781a195ce068609a81a181ae0682283c0cf044106c6204822e827333b409cc1b119dd04be097813982721412095c12b0a0f04c428244119ca2141a14ec461053b019c20840c78c5e031a110c22115c107e614e8ad6823b099c566407f8a8a07e203dc07b00fd031e08e80c68b17162c56742218b2608822c3c58715ad13ee1cf84fa82e705cc5734519873e2b3214ec5830539127624e8ad682d305a4566441d8d3e1072174c33705d103460688ae089ff146456b4447888e2b5a26dca1909fd0a1e1438ad685f3129c17cc2f901ed0af60f382bc879f2b7c1e7ce87079f12c40fc432b87360cae1d0832b9b4a0cae6c9832b86860cae26d836a864f067c193c58d0799090e1938ade813f0cac56f408f9b96023e0fa808f8b32023e728808f8a0e023e740808f8002023e56a808f95ce023e158808f86de023e123808f872a023e2dd808f890a023e0f4808f83ae023e1c7808f9a42023e68f808f8b3e023e249808f8e76023e3a1808f86fe023e1ae808f879e023e121808f813e023a15ec1db0579079628381e58b76079623d81e5890a07960f481e583ae07961c781e59a42079668f81e583ca165e0ea831282a7054c14d452f95c214be0ab852e8a37369428dc0f50a3707a428dc19d0a35160e3bf858395a2135a2c0c5710af5036624280d981b2160628b8dcc8af728642bdca130acd0f1e72d83c7814a0f1e20083c787520f1e25383c78a5a0f1e6cd83c787460f1e1d783c783260f1e23683c79a5a0f1e1b983c79b2e0f1e1cd83c7875a0f1e0c683c78a420f1e00083c782c20f1e28283c7878e112a2bccae10af30f5c2bcc3b50331155e51185579232295a18bc0e3062f0db418bcad5062f19940e8408f9b96023e0fa808f8b32023e728808f8b76023e242808f83d2023e0eb808f871e023e68f808f8002023e269808f8166023e003808f88a6155a043c08f010f021c18b4573959a15ce62f857381ea0b02277cc6f09df13bc636448784ea121a2abc44b04bd0cae049832a8a8b07ac2a2c5cf0a8b33dc2a2cd0f0a8b0e0c2a2c5c30a8b172456a4543875a372a23dce5308f7392c23dce6908f507e60fc854383d6150e2e7854399ee150e68785439a5e150e0f185439b36150e1d1854383c2150e6cb85438736150e11485438326150e1b585439b26150e1c88543844e150e29885968a6f035c1be45079cce141e73285078382392a21cc2450a0d103e037831687b70ac41edc3db15cd0b1629082c59ca20b1673282c59d020b1674382c595be0b1600082c5959e0b16162840f8466103e730840f8962103e725840f8a8e103e14c840e819b29cc14d40c795aa031e06680c7818e10e60d5843889af099c566449b95c2126e26b849b8ae203420b9c3d702e50ee61dc856688332b8420cc48908330d5c20cc3c3083111ce037847382ca1152225cadd0897396c225c05b0b2910662e380d1883203465908198818b0314068c0d1088110ce15c815886a734841a9cd1f06a70ef41a9c73b06a734e423942b595c20ad61ab82b484231214108c2110a6d0bc657082f1850a150a116c4330ab9085624d82158896155a081cadf02070d4c17840f3845a) (ReplayFast.packedGroup 6 0x10662f80418882010605c8041833e010604c8041868e010616580418d7e010613580418a7a01063f9804195ba010672e80419b4a010626b80419a4201061ce8041806e0106020804d88020136682804d89da0136212804d8a5a0136696804d826e0136087804d87520136687804d8bba01366cd804d826a013602681c9874607260e483ed875e0fb60ce83ed84220fb60c983ed9a720fb623683ed88120fb609683ed8366130a1a3cacd068f2b44133428d8b5a0a3655e828d95ce0a36563828d89160a362bd828d95aa0a36524828d942a0a36068828d83ee0a3624d828d8aee0a362b6828d851a0d1e268834795a20d1e11d834785960d1e13583478a7a0d1e27683478b2e0d1e56e834788a60d1e27e855084d72b54135c4d704d70b2c135c7a504d72b1c135c48b04d72af4135cae704d72b84135ca4904d716b4135ca1704d717e4135cacd04d70c44135c23b04d71dec135c78b04d720f4135c1fb04d715ec135c13b04d704a4135c1f709a107ee10581fb878607ee0348ade83ef1604068412984d604a61ab8129890e04a656f81298c0a04a62228129888204a63078274822f0e0c256411595ba04562a3811595aa045628b81159b96045662f8115959a045672d81158b06045669c811583020456123811584d23e02039cd8b00e70294039c26100e70974039c34300e716b4039c54100e714fc039ce0300e7045c039c0d500e717e4039c60700e72b34039cc5f00e701cc08ac269022b099c08ac5cf022b3e0408acd05022b0be408accf7022b2b0c08acac7022b2af408acd0f022b151408acf91022b0d1c08ac2d7022b3c4408acae7022b0dbc08ac173022b2b5408acdcb022b34bc08ac5b3022b115408ac0e3022b122c08ac2b1022b08b408ac395022b145c08ac79b022b078c08acd9d022b365c08ac23b022b160c08ac77b022b1e2c08ac29b022b13e408ac3b1022b0e9408ac3d3022b34e408aca2d022b0ea408ac3af022b0dac08ac193022b364c08ac3a1022b0eb408ac18d022b148408ace55022b101408ac7b7022b285408aca4b022b04ec08acadd022b04a408ac335022b1c2c08ac7d7022b139408ac415022b045421a412995ba04a61a181299a0a04a62a2812986d604a66c9812982f604a605c8129959604a63f18129884604a609481f79c8a07de72781f78a7607de2cc81f783ea07de1cb81f7879a07de0eb81f79a3e07de28781f7858207de0fb81fb83f60fb600d83ed8bd20fb6184815882770d6409dc35d027715c4068411789a6045e56a81178916045e6c581178b5a045e2a081178a7e045e70181178a2e045e40681178a7a045e3cd811783a2045e22a81179596045e50981178396045e09d81178316045e38181178e2e045e38c81178d76045e38a81178476045e3bd81178f16045e7c8811785ae045e1b681179a0a045e69c811781c6045e6e58117894a045e2fa81178be6045e55e81179472045e5258117942e045e788811795ce045e12381178fc6045e0d581178562045e32181178252045e62f811795d6045e08b83ed9a3e0fb62c283ed84220fb656f83ed803a0fb62268296822f0fb408bc4e3022f16dc08bc437022f045c20a44d389a6188e563836889a72b34269c26715a10f3e1b583cf9b260f3e1c883cf8a620f3e2cc83cf9d0e0f3e56f83cf89620f3e1e784d38a2a134e2428dca86d314fc1b4c78d06d1105e4bf841686db159c1b6c0e306d905ae1da816b82d6159a244c0e308a10c5e2558317862e115212ccabd03f1072e7c0861e8337182c0cdcadf033709640cdc4890335071e0e381cb8396134a274c4e915ad18861e1831e8773059c1dc461f959a09a230ec2691599186e1348acc864b1f9c192430f80de0c3e18785da8c332b8430cc2f10c3304d430cc57f0c33038430cc059021d185e02c8617863a185e0ac861781c205a22cac5990b29185611d861585da0932309cacd0c270c74309c0590ba1176656e85d98bc217664378296819b2b54066c5ed0199175e56b85d78b0609322b9c7630ae706fc2b9c60b15bd03662ec80d981b2175a243c4870bad08462ec821086b717641ad44438bb2110a193c5d9064d0c5e18b85d68657176419543cf8bb20f3a28dc5d90a350ace2ec8572818b0acc062441d883a175a275c4eb0bad031e06385d680ff175c03fc5d900fd15162eb85458bb215121c0c5d7070317641c0455f8566157a277c4ef0bad0b1615982c4879b17641e643f38bb20fca2e1c5d90b85067e2ec819e8b9f17642e741fd8bb207f216ec2dd0bad13e627c85d680171764005420d841a175a09ec13d0bad007e00f85d6830317640c0427784ee175a08cc2b30231162e159858a80d30acc03445558aaa175a10bc2170bad14f629e85d680e701cc2eb45178a2e175a26ec2b309b9139627285d685831764160419d8bb20672112c5d9044907762ec81dc8337066c2eb41ab8356175a1bdc37b0bad0dc61b885d6866b0cd42eb42cb8596175a175c2b305d50b8615982e085c70b8c2eb42a585660a9214cc2990bad17fe2ff85d68c2324e42eb427b84f6175a220c2b30881183e49985d68c1b2dcc2eb460b8c16175a304c93b0bad181630285d68c0f18dc2eb46038ce6175a300c69f0bad17f634e85d68bf718bc2eb45f98c66175a2fbc65d0bad17d632b85d68be719342eb45f18cde)) (q (ReplayFast.packedGroup 6 0x79656f81e59176079645b844081d3284c074c53f01d33e44074c1cb01d30714074c81301d3091c074cac701d30934074c60101d32b84074c3b301d32b9c074c7e501d3203c074cadd01d32664074c31101d32b2c074c61f01d32854074c38901d31404074c15d01d30b7c074c5e101d303a40f2c1f303cb17440f2c1e5045f0e2c117c4bd02c1079668281e59426079629f81e595c2079615881e595ba07964cc81e5820607960e581e59f22079650a81e58e8207960a681e595d6079608981e5838a079640981e5848e079656381c991be28320e2c3fb038b06dc0e2cabd048d06661418199901a06661fd82468227372c089c10302273c44089cadd0227380c089cd8b02272b44089c50102272664089c0e90227044c0cccc5f033310940ccc5e70333052c0ccc1d103331e6c0ccc80d033308bc0ccc455033317bc0a9414b8a2e052e23c814b8b9e052e253814b9cb6052e56e814b814a052e6d2814b81ea052e200814b8172052e1d4814b833e052e687814b9a5e052e2d9814b83c6052e6ce814b9b2e052e1d1814b8736052e1d7814b875a052e0c9814b831a052e236814b8a42052e000814b8216052e0fa814b8b32052e728814b8822052e740814b88f6052e1bf814b80b604a63a081608217145c085c4790217173c085c19f0217343c085c3910217364c085c1170217170c085c12b0217168c085c279021734e419341038bfa040e4088454818b072c062ca13018b3e44062c53f018b0f24062c36f018b0e54062cae7018b0ac4062cf11018b2b2c062c247018b2854062c517018b11e4062c5cf018b362c062c0a5018b2864062ce03018b0e74062c26d018b040c062c067018b0d74062c5b7018b3414062c215018b143c062c4a7018b14b4062cd2d018b366c062c3b1018b0ea4062c0c502171154085c81102172034085c80f02171fb4085cda502170bac085c0f502171444085c3a302170354085c7b7021733dc085c3af02171744085cc5f02171094085c42b0217343c085c1930217055c085c163021702e4085c0bb021716cc085c5c30217365c085c11702170e6c085cd9302170eb4085c39102170634085c1f502171484085ce5502171664085ce5102171044085c10b02531014094c5bb02533974094c48502531074094c1e90253130c094c1dd025312fc094c01d02533a1c094c47d02bd042e236810b83ca042e23d810b9a72042e722810b829209e2062ca15018b2b2c062ca19018b16dc062c50f018b09b4062cd05018b0d74062ca13018b0b64062c2b1018b3c44062c48b018b362c062c53f018b380c062c23b018b160c062c0d3018b34e4062c1f7018b0a7c062c3bf018b0074062c0e5018b317c10840bd891602f62d4855c813b14fc04ecae1013b0b2c04ec5f9013b010404ec129013b082c04ec3c3013b2b7c04ec605013b110404ec09d017b06dc05ec7e715a90276165809d82520276105809d8bf20276570809d8786027656f809d8c0a0276220809d9b960276062809d876a0276566809d877e0276072809d9d0e02760e4809d8b520276245809d9ec60276509809d9f22027650b809d942a027630f809d9f02027629f809d9c060276300809d8bfa0276037809d847602762c1809d8ef602761c2809d9a72027605e809d95ba02761ce809d84da02761ae809d8a560276263809d86b2027609b809d88a60276085809d848e0276060809d8afa02760bb809c82173974085cd8b02170294085cc5f021707ac085c5cf02173414085c4a70217154c085cd9b02170ec4085c3a90217143c085cd2d02170dcc085cd9702170e94085c3af0217064c085c46d02172b84085c3db02170b2c085cf110217042c0a5c14b03330e04288414b9b4a1f32085cd8b0217317c085cd0502172b84085c3db02171afc085cf1102171804085c5fd021733bc085c42302171774085c4c3021701fc085cda5021714f456a40c19ec6030612380c187de03062be8318817b0f0c05ecadf017b181405ec6bf017b17e405eca15017b178c05ec2dd017b215c05ec5cb017b042c05ecaf9017b030405ec14b017b02f40ccc42304cd052e1e1814b95be052e42b814b8416052e575814b838a052e46d814b8b82052e13b814b82960666199848c82532b84094c1c9025316a4094c48b02530104094c5f90253285c094ca1502530b2c094c53f02531804094cacd025301bc094c5e502532b74094cad502532664094c49902531e94094c18f025304a40ccc199051b0a34172c23b05cb20c4172c4d105cb07dc172cae705cb0b9417f428d84ce0c420e4c1c9051b2b34146c06f051b0a341a3c387068f179456e428d84ce2b320e4c53f03930fec0e4c2cb039317e40e4cae10393082c0e4c3c303932b7c0e4c605039311040e4c7e715a90136224804d85ae0136105804d87860136220804d8c0a2b7a020cae100832b34020c041009b0d74026cadd009b09ac026cad104cd01062d68041958e01065708041959a010650980419432010656a80418a2e010623c80418b9e010655e804195ce0106158804185b201066e580419e2201067c880418396010612380419492010650a80419b16010605280418bf2010629f80419c0601061468041841601061e18041877e01060fd804195be0106743804181ca010603780418bfa01063008041907a0106302804185e2) (ReplayFast.packedGroup 6 0xee008803b9b1600ee0e3803b847600ee56a803b8a2e00ee1ab803b814200ee682803b81a200ee1eb803b9b9600ee29f803b9c0600ee788803b9f2200ee55e803b856200ee072803b845e00ee0e4803b840a00ee69c803b807606f640681bd88aa06f618781bd98be06f67c081bd8422091a01dcac30077010401dcacb00772b1c01dc48b00770f0c01dc357007716b401dc0d100770f9401dc3e90077071c01dc231007708f401dc093007704d401dc22f0077080401dc02d00770c1401dc53f0077380c01dcdcb0077028401dcd0500772b5401dc517007711e401dc5cf0077129c01dc01100770b0c01dc19f0077343c01dcd2f0077078c01dc5b30077367401dcd8b0077365c01dc3a500770ebc01dc1930077072401dc205007734e401dc32b00770c9c01dc2270077063401dc521007707d401dc5990077394401dc0a500770ec401dc3a900770de401dce5b007711b401dcf1100773e4401dcabd00770ac401dcda50077286401dc4770077130401dc2b30077075c01dc1e90077121401dc5bb0077091c01dc2691f0100b61a0802d807600b60de802c845f122c117c3c3045f16b414541e58a7e079670181e5891607961e181e59b96079668281e595aa079628b81e588f207962e781e5894e07962a981e59b1607966cd81e58022079616181e5833e079668781e59a5e07962d981e59b2e07961d281e5875e07960c981e587e207961d881e5875207961ab81e581a2079656581e5826a079611d81e59e2207967c881e58562079603681e58606079615a81e5852a079614981e588e607967c081e589c2079640681e5848e07966d281e587e607961cd81e586d607961d681e59b2607960c681e58722079629081e59caa07960fa81e5880a07962cc81e59ca207962dd81e5890a07960f481e583ae07960f2822f887e08be26082b283cb2b540f2c51703cb07240f2cc5f0a35071e56181c78786071e2d681c7958e071e1ab81c781a2071e24581c789a2071e2b881c785ae2862050cac70143122c0e34011959600461ab801181a2004609a801187ca00461eb801187be004600e80118036004615d801187ba004615a801182b2004600880a1802e028618180a18ad6028614980a1846202820e4c48b0393347c0e4c493039307bc0e4c4d1039302842e2419984ce06661e181999b16066656a81998a2e06661da8199877e0666566819981ca066662f8199817206660988199856206661358199818a0712098cd0502630ac4098c53f02633c44098cad502632b7c098cc5f02632b34098c1030263372c098ce0302633a1c098c6c102631d44098c6bf026334e4098c0c502632b74098ce5b02632664098c41d02630664098c13103931ce40e4c5a30393117c0e4c3430393157c20d41998a2e066623c81998b9e06660cf81998132066668281999a1e0666697819983c606662d981999b3a06666cb8199874a06661d78199832606660528199876206661d4819988da066636081999d0e066656f819988760666282819980b606660cc81c98b86072672981c9822e072673481c99b26072600081c9874207261d681c9831a072672781c99cca072674081c988f607261e581c98b32072613e81c983ea072678b81c9879a07261ec81c99a3e07261e281c98e7607262618e7a838b34140e2c53f038b28540e2c0bf0225031656580c5959a03161ce80c580ce03161ae80c5818a071603781c58442071606785d0818b2b34062cdcb0189066637381998bc210a2062cac7018b16a4062ca490189054669c8210829b14fc23341298e7a04a2074c1b701d3204c074cae701d30934074c60101d30a1c074c18f01d32b84074c2b101d3372c074cf1101d3040c074ce0301d3317c074cacd01d32854074cd8b01d1052605f81498a7e052657081499e22052608181499c06052650a81499b160526563814987f605261268149893a052614381499026052662f81498c02052657381499b96052615880e984ce03a668280e9822603a635a814a817f284c05fcadd017f122c05fc999017f396c05fc53f017f2b8405fc5a9017f040c05fce03017f072c05fcf91017f285405fcd8b017f286405fc517017f11e405fc5cf017f066405fc1c5017f369405fc337017f203c05fc813017f1fb405fc7e5017f03d405fcae7017f0dbc05fc247017f0b2c05fc16b017f372c05fc395017f2b1c05fcacb017f093405fc3b3017f317c05fc601017f099c05fc0b9017f341405fc0e9017f067c05fc10b017f129c05fc7b7017f1ad405fc6bb017f343c05fc1f5017f34e405fcd2f017f16cc05fc599017f154c05fcd9d017f365c05fc3a3017f0e6c05fc0bf02930ebc0a4c3ad029333bc0a4c42902930c340a4c193029306340a4c5e1029314840a4c41102933a040a4c149029b10ec0a6c05b029b392c0a6ce61029b39f40a6c245029b060c0a6c3ab029b12140a6c1e9029b075c0a6c2c1029b006c0a6c285029b17440a6c135029b06840a6c4b9026d05260a881498e8205260a6814983922baa05fcae1017f0ecc05fcadd017f07cc05fc705017f051c05fc161017f1d0405fc14d017f283405fc8e1017f237c05fc465017f2b7c05fcaeb017f0e2c05fc3c3017f024c05fc0bf05f5051e57081478766051e56e8147828e05260a481e589f6079623281e58bb6079620981e5941a))))) (q (q (q (ReplayFast.packedGroup 6 0x2b2c015c39d005716a4015c35d00570efc015c03300570124015c045005704dc015c61900572b9c015c53f00570384015c02b02a3204c56a40e1801e038657080e1959a038603780e18bca03861df80e1813a038656580e180be03861ce80e18b5203861ae80e1810203860b480e1819e038627980e1942a038601980e18092038602280e1876a038609b80e18c3203861f080e195ce038602580e1808e03862de80e18c3e03867c080e198be038678880e18a7e038670180e19b16038607880e19ec6038613680e1899a038668280e188a6038628780e18a4a038607081518ab605467c8815195aa05466e58151872a054628b815183f205460a883d081c3003c070cae101c316a4070c35d01c31334070c45301c32b34070c05f01c30e74070c06f01c31794070c3bf01c30204070c16901c30354070ca1501c3143c070c26d01c33414070c35901c30274070cacb01c3033c070c4f301c300cc070c04901c30114070c3b501c304dc070c61901c32b9c070c20b01c3012c070c04701c316f4070c61f01c33e04070cc5f01c33c44070c60101c314fc070ce0301c3362c070c0f101c300fc070cadf01c305b4070c21701c32b54070cdcb01c3145c070c18f01c307e4070c81301c31264070cd3901c30844135408181c20202135cae704d71104135ca1504d70b8c135c1a704d70304135c94b04d70d2c135ca651f21003e56a800f801e28620d7c1070a0d003e509800f8a7e003e701800f8a2e003e23c800f8b9e003e566800f84ce003e682800f894e003e078800f8096003e023800f8092003e019800f84d6003e2fc800f8b7a003e62f800f8346003e0ce800f9a22003e697800f83c6003e2d9800f9b3a003e08b800f9b32003e1d2800f9b16003e6c9800f8742003e114800f8326003e052800f8456003e1d4800f808a003e189800f9ca6003e202800f95a2003e0de800f9596003e2db800f8bf6003e303800f838e003e06a800f8792003e573800f80be003e01f800f9d0e003e56f800f82da003e7c8800f9b96003e1d6800f831a003e727800f835e003e062800f95c2003e788800f801e09de11d827788aa09de0818277901a09de40782779b4a09de1348277872209de7c0827783ea09de12382778b3209de2088277846609de23d8277898609de20e8e5c801f012c007c047001f0124007c033001f16f4007cacb001f122c007cae7001f1644007c045001f0c4c007c45b001f0d64007c52b001f3e04007c377001f0a7c007c247001f04e4007c00f04ef077413bc03d04ef0e5c13bc32304ef07d413bce5d0a1106be29f81af9c0606be28b81af88f206be2e781af959a06be13381af9a0a06be25381af81e206be02581af808e06be02481af806606be13581af8bf206be2de81af98be06be0d181af833a06be68881af9a5e06be0f181af8b6606be6ce81af822e06be6cc81af874a06be6c581af9b2606be1d081af845206be0c981af814a06be11581af875206be02281af862606be72981af880a06be56881af837a06be56581af8b6e06be2fd81af8c0e06be0e381af81aa06be24581af879206be57381af8b2206be02f81af807e06be74381af95be06be0b681af8c3e06be12681af8bae06be22b81af8c2a06be2c481af831e06be7c081af8f1606be69c81af902206be1ac81af9b4a06be12381af898606be1bb81af853e06be58d81af8a9e06be00781af835e09de7878277807a09de02b8277864214aa135c53f04d72b34135c26704d72b44135c3c904d72b9c135c1bd04d7145c135c03f04d72b7c135c2eb04d709dc135cdcb04d71f9c135c7f304d71154135c45704d73484135cae104d7160c135cac304d70104135c26904d70ac4135cd3904d73e44135cf8104d709ac1234277959a09de133827795a209de6e58277807e09de56f827785d609de50b8277942609de7c88277890209de0e382778f8209de0c58277839609de50a82778a2e09de29f8277837a09de1e48277859609de35d8277848e09de56582779a7209de2458277831209de287827795c209ae29f826b837a09ae701826b959a09ae136826b9a0a09ae025826b808e09ae024826b806609ae2de826b9b1609ae078826b9e2209ae62f8210845f1f9c56a40c595c2031656a80c59a4203120e3c5eb038f0fd457340f1988a03c60788c468163317c058c0f5042100fe29f803f816200fe247803f807e071e56881c7846a071e0e382d4807f2b8401fc3c3007d071e05881c7959a071e0e3822f95a208be5668266838f06f40e3c06f038f188457040b18b522b8201fc5a9007f00fc058c31f159900fe2d4803f80de00fe247803f86ba00fe0e3803f959600fe17b803f812600fe1a0803f845e00fe179803f8bbe00fe2c7803f814e00fe069803f8a5600fe058803f88a600fe01f815e845f2af4117cae7045f00ec56641c78082071a100c44715cd071e03781c7891e071e1ae81c7959a071e17981c78bbe071e2c781c781a6071e0fb81c795ce071e1e48ad4807f061401f41bd958e149a01dcac70077071c01dc23d007708c401dcac300770f0c01dc5ad00770d5c01dc0d100770fa401dc3e50077028401dc48b00772af401dc04100772b2c01dc093007704d401dc03b037b0c0c0dec1e5037b00b40dec2031a7100ee2d6803b958e00ee561803b891600ee1e1803b8082) (q (ReplayFast.packedGroup 6 0x49e1df81278c2e2b2a076c00f01db2b74076c7b501db2864076cacd01db17e4076cacb01db0164076c0d501db122c076c53f01db16a4076c12701db2b9c076c58701db01bc076c5ef01db05ac07641278b52049e007812795ba049e50c8127959a049e2fc81279596049e02c812781aa049e24581278a7e049e16c812795aa049e2c4812780de049e2f780ed86da03b61df80ed81c203b60b480ed850203b620380ec81b32b3406cc04b01b3012406cc03301b317e406ccacb01b3016406cc5fb01b3035406ccadf01b314fc06cc00f01b32b7406cc16d01b3011406cca2501b328b406ccae701b30a6406cc27b01b3164406ccae101b30364093cad1024f1074093c0e7024f1f54093c7d1024f0534093c457024f0974093c77b024f17f4093c603024f17bc093c169024f090c093c449024f08dc093c3f9052103665668266816b284c05ac027016b003c05acadd016b036405acad1016b02d4093cacd024f2864093c109024f2b9c093c5910831042629f81098b0e0426037810995c204262ed810986ae04262d48109871603b61a48a5681b3284c06cc53f01b3003c06ccadd01b3266406cc2ab01b302d406cca5701b3020406cc38b01b32b9c06cc5db01b301bc2c340b5944a02d651680b595ce0202056c591015b122c056ca17015b136c056c4ab09f102062c88081891e020650c8081942e020656a808183560206231836c806b14f456a4027959a009e07680278c3e009e5638027959a009e007802795ba009e4c98027804e00d656880358f1a00d60a68035810200d601a80ad81aa02b605680b594ae02d650980b58f6a02d612d80b58a7e02d60de80b58bde02d60b480b5816a036657380d990262b5205ac78d016b2b8405ac48b016b286405acacd016b164c05acad5016b052405ac451016b038c05ac50b016b0fe42b340ad850202b61d98ae08103009c040cacd0103003c040cadd01030164040c387159500f61228182806b009c01acad1006b2b1c01ac78d006b00d401ec53f049900d6013803595a200d656380358f1a00d60a68035806a00f6573803d90262b5201ac00f006b396c01ac027006b2b4401ac61f006b2b1c01ac78d006b053401ac839006b380c01acd8b006b317c01acacd006b03c401ac1eb006b173c01acd05006b129c01ac04b006b011c01ac049006b00cc01acadd006b0e1c01ac5bd006b03fc01ac19f006b343c01acd2f006b078c01acd9b006b029401ac057006b369401ac3a3006b08ac01ac3a9006b2b8401ac035007b05a401ec399007b155401ec19d007b0e0c01ec1e1007b365c01ec39b007b08a401ec193007b11b401eca17007b0f6c01eca13007b3e4401ec4fb007b286401ec06f007b0a0401ecf11007b2b2c01eca15007b0cdc01ecf81007b0b6401ecaa9007b0a1401ec36f007b000c01ec00d007b0e5401ec05f007b009401ec1b9007b390c01eccef007b140401ece53007b0acc01ec18b007b1ad401ec6bb007b39a401ec2c7007b00f4040cd3901032b7c040ce870103074c040c5430103075c040c8e1010313d4040c1ff01030634040c1e9010339fc040c1270103393c040c3cb01030f3c0ad405f8006017e6c5805f98be017e0f5805f8b9e017e253805f81fe017e0cf805f9a1e017e697805f83c6017e6cd805f9b4a017e1d1805f833a017e1c1805f83c2017e6cb805f8736017e114805f8326017e12d805f942e017e50a805f8f1a017e566805f99da017e131805f8566017e2cb805f83be017e56a805f9b96017e3e0805f86ea017e6c9805f8932017e0a4805f875a017e0c5805f9a72017e1c8805f834a017e690805f831a017e163805f8a62017e108805f81b2017e290805f95be017e743805f8b32017e23a805f8062017e27a805f8822017e728805f9cfa017e73f843880af2b1c1b44035804e00d6007803595ba00d65668035821200d6563803595a200d63c68035829a00d61c38035959600d6566803581ae00d6067803580de00d601a8057807e015e573805790262b5201fc4f7086500d656380358f1a00d60a68035866e00d6570803580de00d65668035806a00fe19d803f857200fe2c9803f85e200fe01f805790262b5201fc4b908b900d6573803590262b52015c24503e1009e5668266801f2b34007c05f001f00fc007c53f001f003c013c06f004f2b84013c39d004f085c013c02b004f062c013c01f004f122c013c5e5004f16a4013c35d004f0d94013c3bf004f0204013c169004f2864013ca13004f1594013ca15004f099c013cad1004f0274013cacb004f2c04013c027006b00d402bc31d00af014c02bc31500af015c056c32f015b02b405ac185016b002405ac273016b02d40d6c1ad0437088c10d4217959a085e007821795c2085e1ce821780de085e02282178066085e02482178b5a085e55e821795ce085e15c82178bca085e1ae8217877e085e09b82178082085e30c8aca80572b34015c02b042f2b44133415181c6054626d815196ae09fa070c0ef0a4500ae245802b809200ae019802b801e00ae04e802b959600ae566802b95c200ae1ce802b80de00ae29f802b808a00ae2f2802b8b5200ae1ae802b877e00ae1da802b826e00ae30c802b95ce00ae01580e18476038623380e190262b52015c00f00572b84015cacd005701bc015c5e500570ed4015c09d0057) (ReplayFast.packedGroup 6 0x966cd8025874600961158025875200962aa8025833a009656a80259b9600961c180258b6600962568025875e00966cb80259b2600960c98025873600961c8802588da00961d6802583ea00960c680258b32009629080258822009672880258b760096000802588f600962428025942a009622580259c8600960f480258b460096012806199da077202ec2b90c250056788801595c20056037801598be0056566801581e200560f580158b9e0056026801584ce00566828015894e00566c58015814a0056568801584ca0056701801584d200567c08015808a0056024801580660056025801581ce00566d28015804e005600780159cb60056030801580ee0056093801587260056279801580ba0056573801586de005619d8015851e005615a801581fa00560128015802a020656f8081841602066768081821e020667b808181aa020668780819a5e02060f180819b3602061d18081845602061d4808188d2020650980819f2202061ca808182d6020669c808184460206305808188820206117837480bb284c02ec07700bb2b8402ec06100bb13cc02ecacd00bb0e4c02ec12700bb05ec02ec06f00bb03c402ec04d00bb099c02ec00f00bb2b4402ec04900bb00cc02ec04b00bb369402ec02700bb396c02ec16d00bb011c02ecf9100bb027402ec5db00bb16f402ecadf00bb3a1c02ec05d0103204c56a407581d62b4202ecacd00bb099402ece0300bb362c02ecc5f00bb099c02ecd0500bb2b4402ec60100bb17f402ec06f00bb09a402ec14d00bb088c02ec77b00bb34e402ec4c300bb07ac02ec5cf00bb129c02ec0ff00bb067c02ecd0f00bb34bc02ec1e300bb366c02ec0a500bb0e8c02ec22b00bb0ea402ec46900bb11bc02ec37300bb365c02ec39b00bb150c02ec18d00bb393c02ece6500bb39ec02ec3c500bb08a402ec19300bb148402ece7f00bb0f2c02ec3d900bb3c4402ecf1700bb0adc02ecf8100bb285c02ec4ef00bb067402ec38300bb0dac02ecd9300bb0e4402ec53100bb166402ece4b00bb398402ece7700bb02d402ec59b00bb03cc010404d98be0136566804d81e201360f5804d8b9e0136013804d9ec60136007804d9cb6013656e804d82da0136025804d808e0136019804d8092013617c804d809a01760bd805d80c2017603b805d824e017630f805d9f0201760d2805d99ee017602e8075903601d65128075829a01d62c180759a7201d62a9807587e201d65098075942e01d650a80759b1601d67c8807589de01d66cd80758a7e01d60848075817201d6701807588ae01d656f80759d0e01d6221807580de01d62fe80758c0201d657080759e2201d6697807589e601d6076807586e601d66cb8075874a01d61158075875201d6234807580ea020604e8081819202063bd80818b7a02061f7808189860206112808188de02061b580819b2602061d08081845202060c980819ca6020673480819cfe02061e58081810202b668280ad858202b60eb80ad872e02b611380ad831a02b672780ad9cca02b673d80ad878a02b61ec80ad9e2e02b615b80ad87a202b61ca80ad816a02b673080ad9b960eda040cacd04cd01d6566807595a2099a02ecae700bb013402ec07700bb018402ec53f00bb164402ec05d00eb0e2c03acae100eb0cec03ac0750103103c040c457095501d6573807580ba01d65708075809a01d6030807580ee01d603a8081881602061c5808182f6020619d80818b22020605680818a92020601f808184ba093a03acae100eb0cec03ac59100eb14fc03acacd00eb0b2403ac06f00eb162456a405d809a01760bd805d80ea017602e80819426020202ec61f00bb003c02ecadd00bb173402ec05d01b3013406cc17b01b3285c06cca1501b32b5406cc80d01b31e6c06cc1ab01b3036406fc0df0f81017630f805d809a01760bd805d959a0176007805d95ba017652b805d815a01764cc805d803e0176568805d80ba073203acacd00eb013403ac0ef00eb01dc03ac075035300940d4cae103530b34147416b83d605ae2e7816b99ee05ae687816b9a5e05ae0f1816b8a8a05ae0f0816b9b3a05ae6cb816b874a05ae1b5816b9b2605ae1d0816b845205ae0c9816b9ca605ae734816b800205ae0b581a9872206a60c681a98a6216520d2ccef034b33b40d2c343034b06a4568416b83d605ae2e7816b99ee05ae2a2816b9a1e05ae697816b8a8605ae0f0847e824f3914093c31b1c85013630f804c816b3c4405acf63016b0f8405ac249016b0ab405ac2b5016b0d5405acadf016b3a1c05ac197016b130c1e0404d816a013602681279456049e516812781b2049e56a8127901a049e0e881278f36049e50b8127942a049e0d580df88b2037e20d80df81be0582026cad5009b284c026c04d024f206c093c00f024f2b74093ca17024f2864093cae1024f16a4093c48b024f2b34093c79b024f049c0b5c2ab02d7295c0b5c1ab02d705ac0d2c36d034b0efc0d2c159034b000c0d2c0cd04e9049e007812795ba049e4cc812795a2099a026c00f009b2b74026ca17009b2864026ca13009b2b84026c0ed009b14fc026cacd009b2b9c026cad5009b1624026c04d024f295c093c999024f2b44133404d95aa01363cd804d901a013616c804d8b520136245804d801e013656e804d8716013648c804d835601361b6804d809a))) (q (q (ReplayFast.packedGroup 6 0x54039c04d00e70204039408f84ce3412039ca1900e502065668081801e020656e8081809a0206030808186ae020656f808185ba020602c8081876a02061df8081880e0206205808181c20206040808781aa043a040c1fb01030efc040c3b501032b34056406186de0186566806181e2018600a8061958601867c880618a7e01860138061809a01867888061801e01860258061808e01860198061809201860308081878602061da8081877e02060fd808195be020674380818b7a020604080879f02021e0508087848e021e1ca80879a0a021e043808f834a023e04780ad827a02b656580ad80b202b650b80ad95aa02b608c80ad83a202b60bd80ad831602b60ac80ad863a02b60068042811f362c047c34f011f173c047cd05011f129c047ccf7011f343c047cd2f011f078c047cd9b011f0ac4047ce03011f0294047ce5b011f181c047c5fb011f317c047c545011f03fc047c1e1011f170c047cd97011f0e94047c22b011f0ea4047cad5011f372c047c517011f045c047c80d011f0ebc047c2c1011f364c047c455011f064c047c3a1011f160c047c46d011f0eb4047cd39011f0634047c1d7011f15bc2d54087878601da040cacd04d1018630d806180c2020601380818916020600a80819586020656a80818a2e02066e580818b5a0206566808181a202061b78081856202067c880818a7e02067018081809a020678880819b1602060258081808e02060198081809202067c08081808202060508081848e02061ca80818b7a0206682808180ee0206406808188aa020611d80818b06020629c80819a7202060e480b080ef003c03bce5b00ef14fc03bce0300ef372c03bc01500ef362c03bc0a500ef2b5403bc51700ef11e403bc5cf00ef129c03bc04b00ef011c03bc04900ef00cc03bc04100ef16f403bc2c300ef067c03bcd0f00ef34bc03bc1e300ef16cc03bcd9d00ef0ec403bc3a900ef365c03bc3a500ef0ebc03bc19300ef11b403bcadf00ef0ac403bcf1100ef009c03bcadd00ef369403bc5bf00ef0e6c03bc5c300ef0eb403bc11700ef063403bcd9300ef148403bce5500ef0e4403bc00100ef07d403bc59900ef0b1403bc44b00ef182c03bcd3900ef285412f4061802a0186566806180760136566804d95a2099a012c185043900567888015809a00566d28015959a00566c5801584ca005600a80258bae009669c802598be009613380259a0a009607880258b7e0096012806195ce0186701806183d601862e78061894e01862a980619b3601860528061874601861158061875201865688061849a01863c5806188ae018630a8061801e018613480619f02018601380619cb6018656a80619b96018628b8061902201861d78061817201860fe806183260186687806188da0186697806186e601866cb8061873601861d68061831a018629080619caa018650980619f2201862c880618b860186570802b95aa00ae08b802b8a1a023a012cacd004b0994012c015004b0f2456a401598be0056566801581e200560f580158b9e0056026801584ce00566828015894e0056007801595ba005656880159332005613280159c06005613480159f0200566c580159b4a005601380159ec6005672d80158096005602380158066005602480158bfa0056300801595c200567888015804a00562ab8015813a00562de801581fe00560cf80159a1e0056697801583c6005600a802b9b3600ae1c5802b873200ae27d802b942600ae1d1802b896a00ae50a802b8aaa00ae50b802b9f2200ae0ce802b87b600ae1c1802b83c200ae6cb802b873600ae114802b832600ae030802b804200ae1f0802b849200ae156802b953600ae554802b86aa00ae0a6802b844600ae56a802b9b9600ae0cb802b8ef600ae69c802b835600ae2d1802b875a00ae28d802b864e00ae298802b889e00ae0c6802b82fe00ae242802b825200ae290802b882200ae018802b824a00ae740802b9cfa00ae1d5802a80c3003c030c04d00c32b34030cc5f00c303c4030c1eb00c3173c030c26700c3012c030c04700c30124030c03300c32b44030c09d00c316f4030c0ff00c32b84030c01500c30e64030c55500c30674030c02700c32b74030c99900c3285c030c3db00c309a4030c38b00c32854030c02500c312d4030c55700c33c44030cf6300c32b54030ce5b00c32b34030c26500c3380c030cd8b00c3099c030cd0500c3129c030c19f00c3343c030cd2f00c3078c030cd9b00c30294030cda500c30e8c030c22b00c30ea4030c38300c30784030cd9700c30e6c030c22900c3064c030c46d00c32b44030c81300c307e4030c5a300c334e4030c32700c3150c030c18d00c33954030c06100ef0a6403bc7b5019901866c58061893201861f7806187a2097a00acacd002b099c00acad1002b027400acacb002b0054030cae100c301bc030c61300c3122c030c5a900c30ed4030c0870af50096509802595c200965738025856200961b780259e22009662f8025959a0096078802583d600962e78025809a009613380259a0a00962538025801e009656880259b160096052802584ca0096701802584d200967c080259b4a009601380259cb600960258025808e00960198025809200967c88025813a00961238025872a00962de802581fe00960cf80259a1e0096697802583c6) (ReplayFast.packedGroup 6 0x145c029c47900a7173c029cd0500a7129c029c48b00a71594029c20500a734e4029c55300a7366c029c3a300a70ebc029c19300a707bc029cd1f00a734b4029c37300a7365c029c39b00a70eb4029c18d00a71484029c0a500a71004029c3a900a73954029c40500a70004029c04b00a70efc029c0f900a708c4029c23d00a70ac4029cf1100a7014c030c2e900c3055c030c3fd00c310c4030c49f00c316f4030cc5f0421017604e81fa80a71594029c20500a734e4029cad500a7145c029cdcb00a7317c02e404f8476013e56b804f809a013e570804f9b16013e052804f9f02013e701804f8506013e02780539a72014e02980619f22018602c8061958e0186123806195aa01866e580618916018611a80618a2e0186406806195a20186682806188f2018622a8061813a01861a180618b9e01860378061959a018607b806199ee018662f806181ea01862a980619a1e018605c80618a8a01866cd80619a5e01862d9806186d601861d880619b2e01866c98061875201861d28061874201861d78061875a01860c98061831a018629080619caa0186202806180020186030806b85ae01ae1df805c80c32b5c030cae100c32b44030c28300c32b9c030cacd00c300ec030cd8b00c30c5c030c1310949017605c805d88f201762e7805d846a0176682805d95a20176573805d855a0176026805d9f0201761b7805d9f2201761ca805d95c20176158805d9e2201766c5805d80960176701805d8aca01760f7805d9a3e0176108805d864e017600d805d83ea01760ac805d86760176178805d8b32017625b805d9ca2017603d842c80b30a1c56a40538476014e27f8ad4809f08ec027c209009f0814027c04f00a713fc56a404f95ae013e2b2804f862e013e3a884a4809b2b34134404b8476012e56b804b80960136026804f836e013e4098ad4809b2b5c026cabd00972b84025c23b00972b5c025c04b009b01e4026c06b009b2b9c026c33b009b0134027c2ef009f10c4027cacd009f2b84027c3b5009f01e4027c06b009f0cec027c4b701a10136570804d80f20136035804d95ce013619d804d84760136025804d80de01362bc804d896e144a025cad70097147c025c16700972b9c025cabd08cd0126677804999da012609c8328808f2b5c023cacd008f175c023cae1008f2664023cadd008f0e74023c35f008f01bc023c583008f0d84023c09d008f1aec023c48b008f2b2c023c15d008f092c023c053008f0bf4023c5e5008f16a4023c3d3008f0ed4023c137008f081c023c203008f01f4023c31d008f013c0ac4033898604b2013c5ef08a900564ca80159332005656e8015931e005638680158e0e005638880158e2600561b0801595c200561ae80159426005624580158b5200561e98015959a005611c8015840a005600a8027804e00ce1e18033876a00ce1df803395be00ce4df80338ad200ce04580338f8200ce1658033949200ce06a8033959600ce1d984ae804f158c013c561004f01bc013c49b040100560cd8015827e00563b1801584f22b52006c00d15c1003e407800f8ef61152006cad5001b0034007c5bf001f0124007c033001f012c007cacd001f3694007c061001f317c007c601001f17f4007c06f001f03c4007c015001f2b0c007cf91001f14fc007ce03001f0134007cf11001f362c007c5ad001f009c007c00f008f2b74023c04700b3017402cc40d00b32b7c02cce8700b30b7402cc05900e709a4039c11d00e71744039cf8100e73414039c0d700e7033c039cabd00e70104039c24700e713cc039c5bd00e701146e5405d801a01762df805d9b4a0176030805d98be0176300805d8bfa0176566805d81e2017600a805d958601767c8805d8a7e0176701805d809a0176788805d9b160176013805d801e0176025805d808e0176019805d809201761cf805d9f02017655e805d80820176123805d95ce01762de805d8562017601d805d84ce017656f805d9d0e0176682805d9b96011672d804583d601162e7804581ee011667b80458a2e011605c80458b86011668880459a5e01160f180458b6601166ce8045814a01161d18045845601161d480459b2e01161cd8045845201160c9804588da011608b80459b2601161c88045844e01160c680458a4201160008045844a01160fa804586a601162cc804583ba011672885a0801b0054006cac3001b2b34006cad5001b0134006c53d001b2b2c006c073001b0174006c393001b01dc006c00f001b009c006c061001b2af4006cf91001b0e7c006cf81001b091c006c5ad001b03c4006c04b001b0124006c033001b00ec006c2b1001b317c006c517001b02e4006c79b001b20dc006c83d001b362c006c045001b039c006c267001b095c006c25d001b0984006c173001b0a14006c00d0103032c040c5f701031164040c131038901de18e807794320b6202ec01500bb013402ecacd00bb018402ecad500bb14f402ec07300bb2af402ecacb00bb016402ec83700bb01bc02ec25d00bb174402ec05d00ef098403bc13500ef05ec03bc42f00ef285c03bc0e309f101ce00a8073957a2b9a030c01500c30184039cabd15cd018600a8061957a01860398061804e0186030807786ae01de1b78077959a01de00a8077958601de7c8807784ce01de13480779a0a01de7c08077848e01de1ca807680e7)) (q (ReplayFast.packedGroup 6 0x2af4029c8130299004656b8011809a004611a801195a20046019801195c200467c880119f020046123801180a6004607180118a3a00460088055877e015605e8055840a01560f780559a72015668f8055959a015670180559b96015602780559b4a015656b80559b16015656a80558a2e015623c80558b9e01566828055894e01562a980559b3601561d18055875e01560c98055814a0156200805587520156696805586e601566cb8055873601561d68055831a015672a8055880a0156290805584760156026805595c201561df805582f201567c080559f2201561b78055872a0156123805595a201560198055959601560818055856201567888055873201560f280558a6e015656f80559d0e015617e80558612015656e80558092015620e805599ee015668780559a5201561b580559b2601561c8805583ea01562cc80559ca2015604180558b56015629d8055901e031a019c09d0067010430a401198be00465658011809a004602780119b4a004656b8011846a004656880119a0a00467c080119f22004612380118096004607c8011959a00461b78011872a004656a80118a2e004623c80118b9e004625380118462004624580119c0600466c58011814a00466e58011880200461d4801195c2004615880119e2200460068011817200460cf80119a1e004669780118b6600460f180119b3a00466cb8011874600461cd8011875e00461d68011832600460c680118a42004672a8011880a004600080118066004669c80118022015656f80559d0e015603980558932015650a805580aa01de69080779a3e01de28780778b4601de085807783da01de0c4807783ea01de2cc844a80ab372c02acad500ab145c02ac47900ab173c02ac4a700ab03e402ac0b900ab067c02acd0f00ab34bc02ac1e300ab16cc02acd9d00ab0e8c02ac3af00ab064c02ac0a500ab100402ac3a900ab365c02ac39b00ab0eb402ac18d00ab395402ac40500ab2b2c02ac08b00ab2b8402ac2b100ab3c4402ac32700ab084402ac1f500ab0f7402ac2bb00ab006c02ac59900ab005c02ac15900ab0a1402ac23300ab0a3c02ace7100ab0a8402ac05500ef0f1c03bc56b00ef0d741104073809a01ce7c080739f2201ce1238073809601ce07c807395aa01ce28b8073817201ce01980739a7201ce008807395be01ce70180739b9601ce56b8073846a01ce68280739b1601ce565807395a201ce5668073811601ce02980738a3a01ce5708073856201ce788807381aa01ce0398077895e01de1ae80778b6e01de1798077842a01de062807782be01de00e80b0802308d4008cad100233414008c04b002303e4008cacd0023122c008cad50023145c008cdcb00232b84008c2b100233c44008cd8b0023380c008c1bf00230f0c008c01100ef07bc03bcd1f042101ce30380738bf601ce0278073809601ce07c807395aa01ce28b8073817201ce01980739a7201ce70180739b9601ce6d2807388f201ce2e78073846a01ce6828073894e01ce0cf80739a1e01ce697807383c601ce2d980739b3a01ce1d18073875e01ce0c980739b1601ce0528073880201ce1d480739b2e01ce1cd8073875a01ce0c680739caa01ce2028073847601ce026807395a201ce7c080739f2201ce1238073959a01ce029807386de01ce1ca8073891601ce5708073856201ce788807380e601de0f780778a9201de68f8077864e01de108807783ea01de00880778b3201de74385aa80e72b74039c60700e717ec039cad500e7145c039c47900e7173c039cdcb00e72b5c039cae100e70ac4039cf1100e7362c039ce0300e706fc039c55d00e73a1c039c5ab00e71664039c1f500e70c9c039cd2100e7066407440339c0600ce6e58033809e00ce6d2803395aa00ce28b803388f200ce2e7803395ae00ce11a80339a0a00ce2538033833e00ce68780339a5e00ce0f180338b6600ce6ce8033874600ce1d78033832600ce6c58033814a00ce2008033875200ce6cb8033873600ce1d68033831a00ce72a8033880a00ce5658033809600ce11d8033809a00ce56880339f0200ce7c88033848e00ce5668033811600ce02980338a3a00ce2458033820600ce5708033856200ce7888033840a00ce1038033840600ce1de803389d600ce35d8033860200ce0df80338aba00ce56f80339d0e00ce204803380c200ce06a80338c0e00ce021803380d600ce56e80339cb600ce2808033942a00ce20e8033933200ce0d980338a0a00ce10c80338b8600ce05d803280d70e74035c35d00d716dc035c16900d70854035c15f00d7162c035c0190545018656880618d7601862048061841601861de80618a2e018623c80618b9e01866828061894e01860cf80619a1e0186697806183c601862d980619b3a01861d18061875e01860c980619b1601860528061880201861d480619b2e01861cd8061875a01860c680619caa01862028061856201862388061942a01861ba806183860186220806184de01860b080618a0a018650b80618f4a018603780618c0201862f680618856018637380618dba01862e1806182b60186261806182f601860968061863a01862578e5a80a7014c566405d8b6e1442029cad700a708ec029cae100a708d4029cad100a70b5c029c05d00a7380c029cdcb00a7013c029cda500a7362c029cad500a7) (ReplayFast.packedGroup 6 0xc605c8031833e00c668780318b6600c66cb8031873600c61d68031831a00c6290803182b200c600d8031833a00c608b80319b2600c61c8803183ea00c62cc8031882200c67408031879600c60528031880200c61d4803180ce00c600080319ca200c67c08031902600c61b78031872a00c65738031863a00c62548031942e00c61ed80319e2200c672d803186ae00c604f803183ee00c6288803189b200c60ee803183d200c60868031890a00c60808031806201961fb80658156019673e859c80c72b2c031cadf00c7024c031c3c300c73c44031c55500c7362c031c00d00c73e04031c25500c70d5c031c4d100c7029c031c08500c7027c031c33d00c70344031c15900c70394031c31d00c7143c031c33f00c70614031c01b00c70404031c17700c70194031c06300db171c036c0c100db3414036cd3900db0874036c1cf00db0764036cdcb00d9002e56b800b959a002e245800b837a002e2d4800b8022002e005807995be01e61ab8079878601e6268807995aa01e61e4807983ee2b9a005cad700170bac005cacd00170e74005cadd00171074005ca17001701dc005c38b00172b54005c4dd00171764005c00f00170b8c005c3350017236c005c297001705c4005c00b00f322f403cc8b9083d003e0078ad680173a1c005cacd00170e64005c555001711e4005c5cf0017317c005c5190017285c005cad700170bac005cad500171534005c0b90017067c005c09900172864005ca1300170e74005cadd0017122c005c3c900172b9c005c2a700170b34005cf8100173e44005c1bd0017091c005c4dd0017151c005cdcb00170f6c005ce5b0017362c005c0a50017380c005c5e30017006c005c19d00173444005cd2f0017078c005c5b30017366c005cd9700170ec4005c3a500170ea4005c3af001711a4005c1930017394c005ce6900170004005c07900171f04005c37500171c6c005c71500171c14005cd3900173414005c24d00171154005ccef001704c4005cf1100172034005cd21001501e65668079873a01e656a8079879201e656b8079837a01e650980799b1601e67c880799c0601e63cd80798fe601e63f380799a4201e622a80799e22045203bc99900ef2b7403bc39d159901ce1d080739b2601ce07a80738a8a0daa036c3e70421019e202806788da019e0e08e5280ab08e4008404f83a6061a026c25b009b2a8c026c4a304a500460088a18809703e4025cda500973e04025cac300973e44025cabd00970dbc025c39500972b9c025c2b100972b1c025c0a5009700ec025c39d00970a14025cadf00973a1c025ce5b00971554025c0030097006c025c47900970b0c025c5cf0097067c025c4a70097343c025cd2f0097078c025cd9b00970e8c025c22b00970ea4025ca1700972b54025cdcb009716cc025c3af0097365c025c19300970e6c025c46d00970eb4025c18d009716ac025c5990097317c01ec19d007b11e401ec5cf007b0b0c01ec19f007b343c01ec117007b364c01ec3910a6100ce566803380ce00ce18e85d08023284c008cad7002308ec008c01100672b9c019c05315a9004602680119f0200467c880118476004656b801195aa0046029801186de00461ca80118a2e004623c80118b9e004670180119b1600460528011809e00466d280119b960046200801187520046081801195c2004615880119e2200460258011846a004656880119a0a00462538011806600465658011802200f6563803d837a00f6265803d897600f6179803d85ce00f60c7803d8c0200f6566803d834200f662f803d81ea00f605c803d833e00f6687803d9a5e00f62d9803d83c600f66ce803d9b2e00f61d1803d873600f61d7803d875a00f60c9803d831a00f6290803d9caa00f6202803d80aa00f6178803d811600f6001803d803600f6257803d833a00f656e803d9cb600f608b803d9b2600f61c8803d83ea00f62cc803d882200f6728803d9d0200f601e806d841601b61e1806d95be01b6743806d810601b61e5806d80da01ce242807383d201ce039807783ba01de28d807799da01de0978077825601de69c8077865a01de102807789d601de35d8077942a01de2b9807782aa1752039cad700e708ec039cd21017d01b6743806d95c201b6158806d9e2201b6018806d8a2a01b673e806d9ce601b6738806d830601b650b806d89be0eaa01ece03007b372c01ec04f007b369401ecad5007b145c01ec479007b173c01ecad7007b08d401ecd05007b129c01ec04d007b08ec01ec053007b004401ecac7007b317c01ecad1007b06f401ecacd007b03d401ec0b9007b067c01ecd0f007b34bc01ec1e3007b16cc01ecd9d007b0e8c01ec3af007b064c01ecd8b007b365c01ec39b007b0eb401ec18d007b148401ec033007b0bcc01ec04b007b132c01ec055007b0bc401ec01b007b067401ec117007b364c01ec391007b07d401ec599007b104401ece81007b2b2c01ecae1007b0b9c01ec4bb007b068401ec08b007b12bc01ece5b007b2b7401ec601007b063c01ec231007b08f401ecf81007b3e4401ec36f007b0e5401ec103007b0ac401ecf11007b003401ec0bd007b034401ec205007b07bc01ec57f007b34e401ecd1f007b05bc01ec211007b146c01ec125007b121401ec031007b0eac01ece7d00790156570805580da01561df827080a7)))) (q (q (ReplayFast.packedGroup 6 0x2864009cad70027160c009c6bb0027002c009cacd00270e74009cadd0027004c013ca15004f140c013c80d004f009c20d401395ae004e2c180138a32004e029801380ee004e1c580138b26004e35d80138016004e2458013802600c62eb8031942a00c60a68031897a00c627880318bde00c63da803184f200c6012803181c61142012c57b004b0fe416940139c06004e56b80138a32004e50980139b16004e0058013959a004e1cc80139a0a004e2458013854e004e2fc80139e22012a005cad700171464005ca130017362c005cf910017380c005cf8100172854005cacd0017317c005c39d00170e64005c48b0017002c009c5fd00271804009c09d00273c44009c0310027285c009c3db002700f4009c3fb0027004c012cabd004b20f4012cae7004b091c012c03b004b3a1c012cad5004b372c012c025008b34e4022c6bb008b2864022c60b008b0744022c2a7008b1024022cda5008b135c022c2cd008b0394022c505008b3414022c01b00890096566802584ce009656b8025942600960098025957a00965738025804a013616c8a18804b3414012cad7004b1464012ca13004b2b34012c39d004b002c012c09d004b00f4012c3fb004b004c012cdcb004b2b54012cabd004b2b9c012c03b004b3e04012cf91004b091c012c83d004b0e64012ca17004b0f6c012cf11004b1554012cc5f004b2854012cd8b004b380c012c2cd004b0394012c01b004b02e4012c211004b3484012c1310225004e28c8013807a004e1fd80138716004e03b801395ae004e01880138b52004e0088013959a004e1ce801395ba004e50b80138016004e04e80139596004e2458013942a004e1118013809a004e25a80138aae002656a8009893200260d5800982c200260a980098012004e53880138f4a004e227801384f6004e2718013802600962208025814e009604a8024809b1464026cad7009b00f4026c223009b34e4026c14d009b1dec026c38b009b2864026c3fb009b284c026cacd009b0e64026c39d009b285c026c3db009b002c026cf11009b0274026c601009b17f4026c48b009b1554026cc5f009b2854026cd8b009b3e44026ce03009b3e04026cae7009b091c026c2a7009b2b54026cdcb009b0b34026c0e5009b1264026c01b009b0134027cd0504cd0136108804d9a4201362d1804d8482052a01ec38b007b146401ec077007b2b5c01eca13007b00c401ec5a9007b2b3401ec399007b0e7401eca17007b0f6c01ec00b007b3c4401ec09d007b155401ecc5f007b285401ecd8b007b3e4401ece03007b3e0401ec837007b0cdc01ec831007b295c01ec25b007b00f4026c04d009f091c027c173009f0b34027c0e5009f2b54027cdcb009f006c027c499009f03a4027c267009f3484027cd05009f0844027cd39009f1aec027c60b009f12f4027c40902c10136005804d95ae0136418804d80a62b5201ec519007b01dc01ec00b007b2b5c01ec837007b0e2c01eca57007b20c401ec031007b2b3401ec39d007b2b7401ec8e1007b00f4026c4b5009b2a8c026ca0d009b00bc026c26700e900f603b803d95ae00f628c803d871600f6018803d959a00f61ce803d95ba00f6470803d801600f641b803d94ae00f612d803d906200f619b803d8b5200f650b803d82e600f6166803d84ce00f656a803d800600f603a803d807a0136506804d805e013620b804d828a01360d5804d84f601360ff804d9176110201ec519007b2b3401ec39d007b2b7401ec38b007b00c401eca17007b2b5c01ec077007b284c01eca15007b002c01ec831007b015c01ec09d007b2b2c01ec5a9007b20dc01eca57007b096c01ec337007b05cc01ec267007b01d401ec2cd007b000c01ec4f5007b380c01ecae7007b372c01ecda5007b0e4c01ec399007b155401ec479007b173c01ecc5f007b03d401ec0b9007b067c01ec099007b2b5401ec149007b348401ec52d007b341401ecd0f007b34bc01ec5b3007b367401ec3a3007b0ebc01ec193007b362c01ecd97007b0e6c01ec3ad007b063401ec521007b39fc01ec01b007b00f4026c599009b1044026ce7b009b0914026ce51009b0294026c401009b0ea4026c067009b203c026c08b009b0c74026cf81009b3e44026c36f009b0e54026c097009b2384026ca19009b0044026c3db009b3c44026c601009b17f4026c48b009b27ec026c04d009f0b6c027c141009f038c027c45d009f0584027c3f9009f0ffc027c3eb009f053c027c58d009f1364027c051009f3a1c027c371009f0dec027c01f009f020c027c451009f013c02fc51500bf1ecc02fc48500bf109402fc51b00bf17a402fc2131a710146001805181ea014656e805191c2014652b805195960146028805f80e2017e14e805f8322017e45c805f8bda10f2028c01b00a3096c028c10100a302bc028c26300a3014402f40318b5200c674480319c0600c628c803195ae00c65098031959a00c61ce8031891600c656f8031878600c67c88031942a00c662f8031872600c61cc8031964200c60058031813a00c6008803180c600c62bd80319b9600c602b80319b4a00c66c580318f1a00c650c803195aa00c60a480319a4200c62aa803188f200c62e7803187f600c61dc8031959600c613380319a0a00c625380318a5a00c66cd8031874600c61d78031832600c6696803181ea) (q (ReplayFast.packedGroup 6 0x1102031c2651599018656880619a0a0c9a02ccd0f00b3344402ccd0500b303ec2e1401595a2005635d80158b060052025c11f0097048c025c27b009734e4025c60b00970164025c58300972b34025c05f00971084025c441009701bc025c0d5009717e4025cae100972b2c025c26700972b44025c6bb009700c4025c5d1009701c4025c04b0265017e2f68ad480b32b5c02cc2651599011e01380479676011e013804795ae011e2c18047866e011e2338046804f009c02cc4e91599009e0138047957a011e573804795c2011e56380479586011e245804786a2011e15480478b06011e00680479432011e50b80479492011e02680478082011e29980478516011e26b804789d6011e0df80478432011e56e80479596011e28e8047877e011e566804795be011e0388047873a011e264804786b2011e1ae80478116011e0c280478942011e0d78047821e011e03580478ad6011e04483d4804f2b34013c583004f099c013cad1004f1aec013c53f004f0934013c1b7004f07e4013c047004f01bc013c09d004f2b9c013cae1004f0864013cacb004f2c6c013c02700b301c402cc2b900b305a402cc08700b30c7402cc1a100b30b7c02cc48b00b30c2c02cc37700b31f9c1c64051864a1f02027c001030101366c5804d839601362c1804d8a7e0136701804d9426013650a804d95c20136788804d9f220136026804f958e013e524804f957a013e123804f95aa013e6e5804f8206013e0278051959a099a027c517009f11e4027c5cf009f0ef4027cabd009f2b9c027c2b1009f160c027c0a5009f2b44027cd05009f0864027c6bb009f129c027cacd009f317c027c5e7009f1784027c501009f14b4027cd2d009f00ec027cd9b009f2b7c027ce87009f0ec4027c60b009f06c4027c409009f0ea4027cda5009f1414027c1b3009f03d4027c3a3009f1514027ccf7009f130c027c0b9009f0ebc027c1e1009f343c027c5c3009f064c027cd97009f045c027c0670ab1013629f804d8b060136788804d95c20136509804d8396013650c804d829a01362eb804d959a013606d804d80de0136026804f809e0146028805995a201661a280598d7601660188059959601660ae80598bb6016656f80599d0e016602b805980a62b5202bc60b00af2b4402bc03100af01bc02bcc5f00af2b3402bcf9100af14fc02bce0300af160c02bcae700af091c02bc05900af0b6402bcda500af2b5402bcdcb00af03d402bc5d100af145c02bc0d500af04d402bcb1b00af02e402bc061081d01465668266809f0134027cacd009f099c027c583009f0534027c993009f14fc027c5d7009f01bc027c337009f2b34027cae1009f2b44027c345009f0864027c031009f2b2c027c461009f1744027c0d7009f033c027c04f00a32b9c028c2b900a30bc4028c4b90341013e2c1804f80a62b52026c5a915c100562138015802a0862025c015084d01166878d2e8063002c29f4027959a009e0058264804b2cec17a40138a7e002e56a800b959a002e133800b95ae002e28c800b80ee002e0058013959a004e1ce801395ba004e3da80138026009655e8025902600962ab8025819a0a62009cd05002700c4009cad700271464009ca130027002c009cacd00270e74009c48b0027009c009ca190027372c009c5f900270e4c009c39900270a9c009c1590027006c009c0e500272854009c59300270044009c013004b34e4012c555004b2c84012c5fb004b181c012c1c7004b317c012cd8b004b3e44012ce03004b3e04012c025008b1e34022c247008b3c44022c063008b0844022c03d008b3a1c022c3c3008b0d5c022c1c90511009656b80258a3200965098025801600965668025873a00962458025804e009650c80259b9600962fc8025872600961cc8025854e00960ac80258036009607280258f6e009650a80259a0a009600980259a7200962aa80258bf600963038025838e009662f80259b1600967c880259c0600967c080259e2200960128045848e0116108804582263482012cad7004b01dc012c38b004b002c012cacd004b0e74012c48b004b009c012c7b5004b164c012c3fb004b2b1c012c1bd004b0524012c46b004b17bc012c489004900c656b80318a3200c65098031801600c65668031873a00c62458031804e00c650c80319b9600c62fc8031872600c61cc8031854e00c60ac8031803600c607280318f6a00c650a80318b2600c60088031802600c669c80318aaa00c662f80318c0e00c62fd80319b1600c67c880319c0600c67c08031845a00c60a88031832a00c62b28031880e00c656f80319d0e00c678880318062011601e8045837a01163c68045829201162f78450807b0dbc01ec395007b11e401ec5cf007b129c01ec1a3007b343c01ecd2f007b16cc01ecd97007b067401ec117007b364c01ec3a1007b0eb401ec18d007b154c01ecd9b007b029401ec3a5007b08ac01ec3a9007b08a401ec193007b019c01ec1c7007b091c01ec5ab007b084401ec599007b168c01ec1f5007b04ac01ec397007b0b040eb40318aea00c602980318f1a1342013cad7004f1464013c077004f002c013cacd004f0e74013cadd004f2b9c013cabd004f1ed4013c557004f0a64013cad5004f204c066401395ae004e2c180138026009e573802780a62b52009cad500272b34009c2670027) (ReplayFast.packedGroup 6 0x2402dc24900b707d402dc09500b70d5402dc59900b7087402dc19700b7104402dc1db00b739ec02dc44d00b70f1402dcadd00b7396c02dc3d900b7016c048cf170b4901ee025807b95ce01ee1b7807b8a96008203cc04b00f30f2403ccae700f30dbc03cc54b004101d6566807584ce2b42039c00b00e70204568402f800a00be245802f8b5200be034802f95ae00be02a802f843e00be56a802f8bda00be30f802f9ec600be025802f805e01ce0be8073812201ce04d8073898a01ce1e8807380e601d6409807594e601d6227807589c62852039c36f004100be002802f891600be2d4802f80d200be56b802f80aa00be10f802f8c3e00be025802f805e01ce573807386de01ce2a58020805f2b54017c5ed005f204c017ca73005f0334017c44f005f0a2c017c7b5005f079c017c18507190016034800595ae0016002802f958e01e2002c069000b2b5c002c081000b2b44002c00b000b0fec002cad5000b0014017c06f005f0194017cacb005f0204017cad1005f1e34017c053005f2b9c017c337005f2654017c5ed005f2b1c017cacd005f16a4017cb1b005f01b4017c5d1005f12bc017c071005f04cc017c30d005f2b74017c0dd005f2384017c073005f2834017c02f00eb051c3db40738d8201ce56a80738bda01ce0a1807383e601ce0b0807394ee01ce22887b280db2b34036c0cf00db035c036c06f00db0bc4036c4b900db0684036c05315a901a61328acc805b16a4016c069005b2b54016c065005b00b4565406984ca2b32025cae1009701d4025cad70097012c034c07300d3047c034c12300d309ec034c02d00d32b2c034c06900db0274036402d95aa00b6566802d95ae00b6042802d878600b624a802d823600b608f802d80ca00b603d802d811e00b626e802d81aa00b2042cabd010b2b9c042c03b010b099c568402d802200b61ab802d89a200b656b802d801a00b6566802d8bae00b6198802d95ce00b61a8802d894200b61bb802d8b0a00b601680858102021604283e2805b0d5c016c093005b055c016c163005b15ac016c02d013f076404fc3050165023e037808f8102023e042840c80f701ec047c06f011f0204047cad1011f00c42ed407b95ae01ee563807880eb099456640738b522b82036c08115a1012e566804b809601b61338ad0809701d4025c06f00972b34025cae100970594025cad7009706f4025c06d00972b9c025c08b0097023c025c48b00970d44025ce030097058c025c1570097362c025c04b00e73a1c039c4b100e72b54039c06500e7120c039c47900e7173c039c0f500e7317c039c0b900e7067c039c09900e7154c039cd9b00e70294039c05900e734bc039c37300e7365c039c3a500e708ac039cdcb00e70ebc039c3bb00e7064c039c06700e72b54039c5ed00e7048c039c11b00e7071c039c26700e73c44039cd0500e701ec039cda500e70d0c039c79b00e72034039c54500e701cc04fc459013f0dac04fc3ad013f364c04fc18d013f08cc04fc599013f07d404fc397013f018404fc1d7013f347c04fc2b3013f07542de408f8b262b82045c011011716b430a408580162b4203acae100eb01d4042c11d15a102061338acc80ff2b9c03fc59100fd01d603a808180da02066c580818096020674380818962020656a808180ca020678880818a7e020670180819b96020605280818906020623c80818b9e020656680819596020613380819a0a020625380818aa602066cd8081876202061d4808195aa020662f808181ea020605c8081833e020602c80819a5e02062d980819b2e02061d28081875e02060c9808180ce02062f680818062020657380818b2202060918081823602060e3808180f602066d28081868602063cd8081901a02062e1808180e602062248081822e02061d680819b2602060c68081846602062cc808183ea02061cb808180c202060eb808189260206159808180360206130808184ba01fe127807f869a01fe19d807d877e01f6184807d89c214da03dc0a500f7120c03dc47900f7173c03dcd0500f7129c03dc55300f7366c03dc3b100f70ea403dc0b900f7067c03dc05900f734bc03dc5b300f7365c03dc3a500f70ebc03dc19300f7019c03dc12300f7046c03dc1c700f70e6c03dc54300f7063403dc07f00f708cc03dccef00f733b403dc12b00f7166403dc1bb00f707d403dc06100f7348403dc2bd1a3d01e656680798b1e01e61338ad080ef004403bc59315c101d6036807595ce01d656b8075855e01d615f84e680cb047c032c12300cb09ec032c5ed00c901b6036807595a201d61338acc80db2b54036c07500db2b34036cc5f00db023c036407595ae01d61328acc80db120c036c1fd00db343c036c5ed00db29cc036c53f00db204c036cabd00db380c036c3c900db2b34036c18f00db17f4036c60100db3c44036c0f500db01b403acda50b4d01b66c5806d809601b6241806d88f201b62e7806d894e01b62a9806d9b3601b6052806d9a5e01b62d9806d9b2e01b61d2806d845601b61d4806d823e01b6091806d84f601b62f6806d80ca01b6539806d9d0e01b6258806d823601b60e3806d873601b6114806d832601b6033806d80fe01b62a7806d99de01b6676806d833a01b6374806d857601b6248806d887a01b64a0806d8186113a035c59f00c1019630280658bf2))) (q (q (ReplayFast.packedGroup 6 0x1361d7804d832601366d2804d894e013656a804d8a2e013605c804d833e013602c804d9a5e01362d9804d9b2e01361cd804d875a01360c6804d8a42013672a804d814a01361d3804d87520136033804d8a7e01360c7804d80220136509804d9f22013650a804d9f020136743804d95be013650c804d829a013622b804d8f160136570804d9e2201362fe804d813a0136158804d95960136025804d848e0136015804d88be013602e85c2809700dc025c039009714fc025c45700970274025cacb00972b84025c00500970044025c48b0097285c025ca1500972b7c025ca2300972884025c299001100d600c8035802a00d650980359f2200d601b8035942e00d650a80359f0200d604080359a0a00d601c80359b1600d662f8035959a00d601a804b944a012e515804b945a012e573804b848e012e277804b95aa012e6e5804b901a012e3cd804b8b46012e0d5804b95c2012e788804b8836012e22c804b8562012e07a804b82c2012e108804b820a0aea01bca13006f2b5401bc53f006f012c01bc06f006f2b8401bca19006f013401bcad1006f1e3401bc031006f0fec01bc5a9006f027401bc053006f0cdc01bcacb006f2b9c01bc2d9006f016c01bc53f006f013401bcad1006f1e3401bc005006f006401bc053006f2b9c01bc04b006f027401bcacb006f2b8401bc5a9006f0fec01bc031006f265401bca17006f01bc01bca19006f2b3401bc071006f00dc028c13300a32b74028c14900a31ecc028c46500a30644028c00300a31204028c45100a3038c028c2d700a30efc028c03f00a30cec285404d84ce2b32025c53f0097163c01c404795c2011e3d28047800a011e13a804795ba011e1ae8047847e00ca022c121018d010e2d48ae080732b3401ccad104cd00b6253802d8aa600b66cd802d874600b61d2802d9b4a00b66cb802d868600b61b9802d99ee0112013c363004f023405b4019959a09a200ace030a7d004617680108017002c00acacd002b2b44133400b8016005656682668017011c005cad700170154005c04100172b2c005c02d0017122c005cae1001716a4005c3850017160c005c21900171184005c6bb0017002c00ac04b002b2b9c00acacd002b005400cc47300330ae400cc019004f0b7c2e84019959a00663d28019800a00662e88019863a00660bd8019942e056a00ac047002b2b5c00ac005002b1aec00ac055002b2b8400ac04b002b2b9c00acacd002b00ec00acadf002b182c00ac837002b014400ac299002b05ec00ac015003316a400cc02d00330cdc00cc0270033083c00cc2130033160c00cc04100332b2c00cc48b00330e1400cc2190033118400ccac30033002c00ccb1b0033015c00cc1070033010c00cc039003316a400cc48b0033286400cc04d00330b6400ccadd0033113400cc2fd003300640ac40578ba2015e0438057864a0b7a02acae100ab011c02acad700ab002c02ac04b00ab160c02ac10300ab005402ac5a900ab3c4402ac24d00ab187c02acacd00ab01bc02ac09d00ab3e0402ac40d00ab2b2c02acadf00ab3a1c02ac26700ab0c0402aca1300ab015c50c404b808e012e12c8ad6808f2b84023c5b5008f00b4023c2af008d005657080158b52005657080158096005602a80158b06005656680158a7e00561268015836e00560fc80158766005619b801595ce0056133801595a2005600a805f813a017e018805f80e2017e565805f8572016e03685d080ab00b402acad700ab0abc023404b805a012e2d6804b958e012e56b804b855e011a016c02d009708d4568402d847200b6008802d8b5a00b656b802d844600b6409802d80ee2b9a002c339000b0014016cadf005b2b84016c02d009716a4047402d867200b656b802d805a012e566804b849a012e002804b809601563c6805584ce2b42025cad70097022c025cadf00972b84025c3c300972b34025c49500970d5c025c5a900972b54025c4d100970cc4025cae703ed00b60168ae0805f124c017c01d042100b6016802f95ae00be1328acc805b0014016cadf005b0214566400595c20016002802d80c62b5a002c11f000b048c002c27b000b0014016c60b005b2b34016c53f005b017c016c421005b1104016c06f005b0354016c081005b01cc016c5d300290016002802d80d200b656b802d809600b6017802d959600b601680559586015655e80559f22015612380558c3a3e02017c06515a900b6034802d95ae00b630f802d800a00b67b1802d809600b656a802d80f600b6409802d819a00b63d1802d805a00be1f08021942a00862d88020805b00b4017ce87005f12c4017c069005f380c017cad7005f362c017cd39005f120c017c479005f173c017cc5f005f2b34017c0f5005f02e4017c19f005f0264017c553005f366c017c059005f34bc017c373005f365c017c3a5005f372c017c3af005f064c017cad5005f17b4017c005005f187c017c02f00ab047c02ac12300ab09ec02ac48b00ab16a402ac01f00ab01d402ac05500b701e402dc07b00b729cc02dc5a700b7369402dc39b00b7150c02dc18d00b7148402dce7f00b70f2c02dc81300b7033402dc11b00b7286402dc44f00b73c4402dc08100b7341402dcf8100b73d8c02dc04b00b7071c02dc54b00b70ab402dca1300b7285402dc7b500b7008402dcf9100b7042c02dc44100b7) (ReplayFast.packedGroup 6 0x1844019c6090067082c019cad50067162c019c48b006716b4019c033006f286401bc5f106d900d60018035907a00d656f80358c1a00d630880358c1200d61058035803200d656a80358b1600d628b80359f0200d67c88035957a00d61b78035872a00d6570803595ce00d615880359b9600d65ba8035848e00d624580358b5a00d62a680359e2200d67438035806e00d656e80359cb600d62a38035806a010e2f8804398be010e021804786da2862021c00300872104021ce030087362c021c0a50087160c021cd390087145c021c4790087173c021c0b90087067c021c0990087154c021cd9b00870ec4021c3a9008711a4021cb7500872b34021cabd00872b9c021cda50087099c021c05900870e8c021cd05008734bc021c5b300870ebc021c16b0087365c021c193008733bc021cced008704ac021ce53008706ec021c2bd008739a4021cd21009d00d65708035800600d655e803595ce00d615880359b9600d656a80359e2200d60198034806f000c01bcb75006f122c01bc5ad006f004401bcae1006f0d4401bc2b1006f00e401bc031006f3c4401bc021006f210401bce03006f160c01bcd39006f362c01bc00d006f0d7401bc0d3006f14ac01bc26d006f002401bc3e3006f128401bcd05006f076401bc56b006f31740174035800600d641e803585d600d62f98035807200d650a80358ef600d63c58035908200d670180358b0600d66c58035959a00d622f803584ce3412019c00300672b54019cabd00672b9c019cb75006700e4019c48b006716b4019c01100672b84019c385006720cc019c79b006728b4019cacd00670744019ca4b006715ec019c70300671c54019c13b0067133c3f140218082000e56a800380060086010803387862b82010c037004314fc010c0030043010c010c01300430cc4010cae700430044010c48f00430084019c4d1006707dc5664021800600861ab8ae0802700e4009c06f00271034009c01315c10026229811080070064001c08100073414001c037000700e4001ca190007284c001ca170007122c001c53f000700d4001c04b00070044001c04d00070534001c45700071724001c77b00072b84001c06f00070274001c03100070e14001cacb0007295c001cad500070024001cae700070b64001c0470007000c010c29b004306ac010c17b00432464010c03315b9000e29f800395c2000e57380038562000e7c080039426000e7c88003848e000e56a80038a2e000e6e580038072000e22b8003813a000e56580038916000e0088003870a000e01880039a72000e2fe80039e22000e0298003802a000e50b8003942a000e743800395be000e6c580039432000e62f8003959a000e071800382a2000e00f800381ea000e0178003889a000e56e800388be000e1558003800a000e0ad80038006008612e802184c201fa004c03700130064004c0350013012c004c04d001314fc004c5c90013372c004cad5001300e4004c45700130274004cacb0013122c004c01100132b84004c385001317f4004c06f00133c44004c14d00131dec004c05300130054004ca170013284c004ca1500130204004cd0500133a1c004cadf00133d8c004cd8b00132864004c0550013007c004c05100130484004c123001317ec004c0c700131e94004c48100130024010c4990043038c010c7c100431164010c2d700431c0c010c20b00430efc010c2a500430f6c010c095004317fc010c21d00430944010c18900432b74010c4b3004310dc010ca9d004327ac010c3e100430834010c02100af117c02bc63b0fc5014656a8051891601465708051870a0146018805180a2015e56e805786b2015e1ae80578b6e015e09b8057834e015e2be82fe80ab00dc02ac53f00ab00e402ac45700ab027402acacb00ab122c02ac01100ab2b8402ac38500ab285402aca1900ab136c02ac53300ab011402ac05100ab2b7402ac35900ab16dc02ac5750a69014652b805184ea0012026c019009b00dc026cadf009b3a1c026c081009b3414026cf81009b012c026cae1009b0134028c81315a90136008804d8072013629f804d80a6013600a804d942601367c8804d8916013650a804d9b160136573804d848e0136158804d95aa01366e5804d80160136406804d831e0136408804d9e220136028804d88be013624b8358809716a45704035806a012e2d48ae0806b00d4025c00b15a900d656a8035806a012e409804a806b006401acd39006b00d4026cad5009b2b84026c53f009b00dc026c039009b063c026c25b009b014c026c015009b122c026ca13009b3e04026c081009b3414026ce87009b2b7c026cae7009b013402ac33700ab204402ac09700ab2b9c02ac01100ab3e4402aca1500ab00e402acd8b00ab0ac402acf1100a1014e30080538f160932028c24700a334e4028cc5f00a32b34028c0f500a307ac028c5cf00a300b4028cdcb00a30ebc028c19300a33694028c4a700a32b54028c51700a302e4028c19f00a30164028cd2f00a316cc028cd9700a30e6c028c3ad00a30634028c52100a33954028c0a500a30e9c028c3a900a3019c028c02b00a3117c028c5c300a314ac028c4530981013600c804d802a01366c5804d81020136682804d9a72013601b804d8072013662f804d959a013601a804d81ea01360f5804d8b9e0136016804d9b96)) (q (ReplayFast.packedGroup 6 0x656180018082000600580019f0200067c88001802a000624580019596000669c8001848e00061a8800180460006003800180de0006566800186ce0006013800198be00066828001805e0006004800195ba0006000800581c6001616b8005877e00160cc80059a42001610880058036001615d800587ba001601f8005802e001616880058b7201fa000c0030003372c000c0150003362c000cad50003145c000c4790003173c000c021000300e4000c00b000334e4000c007000300c4000c04100032b2c000ca1900032b0c000c2d900030d9c000cd05000300b4000c3af0003064c000c0a50003129c000c5530003366c000c22b00030ea4000c067000316b4000c01300032b7c000c48b0003007c000c01900033e04000cabd00033e44000c2470003008c000cf110003317c000c02f00030024000cadd0003285c000c0b90003067c000c059000334bc000c5b30003365c000ce5b00033a1c000c83700031804000cacd000301bc000c01100030e14000c00500030074000c045000309d4000c15b000305ec000c54700030c74000ce5300031744000ce6900031184000c15d00030c34000c001001f0a5c007c131001f219c007cd21001f113c007c4e50301001e62f80078006001e6e58007802a001e6c58007814a001e56a80078a7e001e00e800788aa001e40680079b4a001e20080078752001e28b800788f2001e2e780078042001e01c80078016001e69c800789ae001e6828007805a001e1d780078326001e0338007894e001e00780079586001e01180078b5a001e00880078916001e08180078032001e7c08007957a001e7c88007848e001e02080079e22001e00f80078172001e0178007833e001e02c80079a5e001e2d980079b2e001e1cd8007875a001e0c680079caa001e29080078012001e56e8007959a001e01d800795be001e7438007883a001e04180078056001e22f80078b32001e2e18007800e00a60fa802980d60122004c003001316b4004c01100130d74004c0090a55008e07a8acc80432b1c001401f8006007e570801f8562007e55e8ae6803b2b8400ecacd003b006400ecad5003b000c00ecf11003b2dd400ec023003b00a400ecf91003b3e0400ec247003b2b9c00ec2b1003b007400fc34f003f173c00fc039003f122c00fc021003f210400fce03003f160c00fcd39003f362c00fc0a5003f16b400fc011003f145c00fc2c3003f067c00fc099003f154c00fcd9b003f007c019c0c500670d74019c52b006709b4019cd2d00670024019cd0500670184019c373006704e4019cdcb006700b4019c1f50067365c019c5c300670ec4019c3af00671664019c32b00670e3c019c3a90067064c019c3ad0067075c019c06700670634019c52100673944019c5bb00671214019c1e900673694019c5410067317c1ad401f800a007e001801f8046007e573801f8072007e01d801f95be007e50b801f9d0e007e00e801f803e00ce41e803385c200ce2a6803384ce00ce68280339b9600ce0908033800600ce5ba8033807200ce62f8033942e00ce28b80339e2200ce01480339f2200ce7c0803395ce00ce42080339c0600ce2c180339a7200ce6c58033807a2852011cabd00050076001801d803a008e55e8ae6803b000c00ecb75003b00e400ec48b003b16b400ec011003b2af400ec351003b008400ec2bb003b2b2c00ec3dd003b005c00ec01d0047006c011c0310047007c011c83d00470034011cad5004700d4011c51f0047008c019c005006700dc019c4d500672b34019ca1700670b84019c17b00670564019c03300870c74021c3bf008715ac021c2cf00872864021c0a90087028c1be4037806a00de28f803781c600de0108037803a00de00d8037800600de01c8037806200de00f8037959600de4198037907a00de14f8037942e00de183803782f600de0ac803780fa2b32011c0210047000c011c0350047147c011cb75004700e4011c48b004716b4011c01100470f74011c01b004700c4011cacb004715c4011c3df00470cec011c4d100470efc011c40300472b34011c31d00470084011cacb00472864011c37d0047008c2e84035804200d600d803595aa00d60028035800600d60148035891600d600f8035907a00d62d68035943200d62bd8035942e00d616c8035877e00d615182e080670ae4019c52901f900a65618002803f000c00fc01f005300e4014cabd00532b84014cae7005300ec566401f8416007e010801f9596007e001801f907a007e2c1801f8b5a007e008801f95be007e306801f8c12007e308801f8a9a007e7c8801f8916007e00c801f9f02007e55e801f86de007e56a801f872a007e2c5801f806a007e10f801f803e00a610e8029811200a60468029806600a66d28029800600a642080299c0600a66c58029814a00a66e580298b0600a669c80299a3e00a601480379b3600de1d88037875200de1d18037875e00de0c9803780ce00de56a80378a2e00de23c80378b9e00de5ba8037891600de2d68037802200de5708037957a00de573803786a200de1588037807200de01880379e2200de0068037959a00de62f80378a5e00de133803795d200de6828037894200de1678037894e00de1ac803782ea00de56e80379cb600de0da80378a8e00de677816a8067000c019c83d00672b7c019c60d0067) (ReplayFast.packedGroup 2 0x2000e001800595c200162d78005855e001611c8005804a00160b28acc80072b5c000cae10003000c000c001000b2af457340019432000600180018042000601c80018062000656a80018a2e00067888001803e000600e80019b1600062d680018022000600680019b96000600c8001957a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x220000100000000112000000100000020020000000000000690200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x220000100000000112000000100000020020000000000000690200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x220000100000000112000000100000020020000000000000690200000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 55, 57, 58, 113, 125, 152, 181, 184, 188, 224, 245, 249] 0x220000100000000112000000100000020020000000000000690200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 62 ≠ false
    have hv : Q7.OrbitH7.ext p d 62 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 76 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 122 ≠ false
    have hv : Q7.OrbitH7.ext p d 122 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

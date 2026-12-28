import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ea1d432855) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1bc33863) (leaf 0xf15db256))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x5d03a)) (.fork (leaf 0x1422644b889) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1141bf)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19224444809) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23646b859)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbe16c2b853)) (.fork (leaf 0x1822844e899) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722d44c839)) (.fork (leaf 0xf617c2d81b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x102a03) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba35469855)) (.fork (leaf 0x1d61ec3686b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xee15c1b817)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d633c668cb)) (.fork (leaf 0xda1a432863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x11318f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61cc31833) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1de39c678c7)) (.fork (leaf 0x1622a452889) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1b21642b849) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021e43b869) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c234467851)) (.fork (leaf 0x1d21a433865) (leaf 0x12e82c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1322240c809)) (.fork (leaf 0x13a26c4a81d) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619c32863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021c437869) (leaf 0x110619430))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xba16c2681d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1021fc3783f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be3646b857)) (.fork (leaf 0xfa1b43584d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ca19422825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca12422843) (leaf 0x110a1f)) (.fork (leaf 0x16a2744a893) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1da3a4728c5)) (.fork (leaf 0xf21d439835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb255d2b8)) (leaf 0x2f0580ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722d4598a5)) (.fork (leaf 0xb215c2a849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3a473867)) (.fork (leaf 0xee1cc33857) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd212423809) (leaf 0x640a813024043084)) (.fork (leaf 0x17627c4e89b) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c632c61883)) (.fork (leaf 0x1021842f851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e638c69873)) (.fork (leaf 0x19626c45883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1bc3382f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf61cc35863)) (.fork (leaf 0x14e29451883) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021f43a86d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x7a0d416825)) (.fork (leaf 0x17e2844f81f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba3346588d)) (.fork (leaf 0xca18c22825) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16228448889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1d239c728e3)) (.fork (leaf 0x1da2b45288d) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722dc5a899)) (.fork (leaf 0xf21642a819) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f23a473869)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e635469893)) (.fork (leaf 0x1d21e434865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xda17426845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce33c63847)) (.fork (leaf 0xe619431823) (leaf 0x12789e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19e27c4788b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1da394568a5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc217c2d84f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23bc758e7)) (.fork (leaf 0x12622c41803) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1b43282d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xda19426845)) (.fork (leaf 0x14227c4e891) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1be33c658c7)) (.fork (leaf 0xde1a433863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023c470881)) (.fork (leaf 0x1ae2644b893) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da39462865)) (.fork (leaf 0x1ea1d439835) (leaf 0x139842))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xb6565234)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf21dc39837) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x79072)) (.fork (leaf 0x1b22e44c889) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x11e23445883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23646b859)) (.fork (leaf 0xde1ac3382f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20238440861)) (.fork (leaf 0x1c22844e891) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x121812))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021f43d875) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3646a855)) (.fork (leaf 0x1d61ec3786b) (leaf 0x130830))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227c4d897) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ca1a432863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1a224447889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61ec39833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1622b45288d) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x16e29c4b837)) (.fork (leaf 0xc21642a849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e434859) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a432829) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xba1340e80d)) (.fork (leaf 0x1422744a81d) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe61ac32863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x10e18d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2d45689d)) (.fork (leaf 0xba1542681d) (leaf 0x123896))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da3946686d)) (.fork (leaf 0x2022043e861) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be35c69857)) (.fork (leaf 0xe21b43284d) (leaf 0x106605262))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1722d41c835)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be3446784f)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12a824))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc778bf)) (.fork (leaf 0x1aa2744c895) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d239462865)) (.fork (leaf 0xea1cc32855) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xb4561234)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722dc53897)) (.fork (leaf 0xc21642b849) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1dc2b837) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21a433865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12620c09803)) (.fork (leaf 0x1762744d81b) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021842e821) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2744688b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b23544c859)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x134838))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023f44087d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1822f45d89d)) (.fork (leaf 0xba16c2a84d) (leaf 0x122894))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021fc3d85f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b43582d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da3446684d)) (.fork (leaf 0x1ca1a432845) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1a626c49883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee3cc738e3)) (leaf 0x3b05e0ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1722dc4c839)) (.fork (leaf 0xba16c2981b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x102169) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d234464889)) (.fork (leaf 0xe619c31843) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x10d1a7) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfe17c2d857) (leaf 0x124898))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x18624c41803) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1da1b42682d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc214427849) (leaf 0xee19c2b847)) (.fork (leaf 0x1822844f899) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ce1bc34867) (leaf 0x12b826))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x87)) (.fork (leaf 0x16e27c4b893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1d432855) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xb8569236)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1762dc59893)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21dc39867) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x6a054)) (.fork (leaf 0x1722844c889) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2023045f8b1)) (.fork (leaf 0x1be17c2b84f) (leaf 0x12581a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19226444809) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc35867) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf61cc2d853)) (.fork (leaf 0x1422744c821) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x104a07) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1aa34c62855)) (.fork (leaf 0xf61bc35863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xba16c0e81b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d6334658c3)) (.fork (leaf 0xd219431845) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14224447889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61cc29833) (leaf 0x13683c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1a233c668cb)) (.fork (leaf 0x1d22c454889) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1b21e42c857) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e43a869) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c48851)) (.fork (leaf 0xf21a433829) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x19222424809)) (.fork (leaf 0x1422744a88d) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xce19431843) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19a2744680d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021c437831) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ba3544e895)) (.fork (leaf 0x16a2b4548a5) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfa1742d81d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2022043f879) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c63857)) (.fork (leaf 0xda1ac2682d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xea1cc1a833)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1a233c6588f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1da3a472865)) (.fork (leaf 0xfa1d439855) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xb355f2bc)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xb215c2a819) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee39c53867)) (.fork (leaf 0xee1cc2b837) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1a233c66891)) (.fork (leaf 0x1ce19c23827) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762744d893) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842e859) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e634c59873)) (.fork (leaf 0x13a2444688b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x2023c440871)) (.fork (leaf 0x16629c51883) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc21742d84d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021fc3d877) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x15a29416825)) (.fork (leaf 0x13e26c4b88f) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca1b434865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16625449883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d639c71863)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13783e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3cc728e3)) (leaf 0x1da2b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe1742d81b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21a432829) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x7a0d40e815)) (.fork (leaf 0x17a2744a81d) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b232462889)) (.fork (leaf 0xd619c31843) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19e27c4780f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61d439853) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xc217c2b81f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3ac738cf)) (.fork (leaf 0x18622c41803) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1da1b43284d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbe15c27847)) (.fork (leaf 0x1c22844f89d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x19e32c6384f)) (.fork (leaf 0xee1bc34867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x85)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea39462865)) (.fork (leaf 0xf21d432835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x11b806)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1dc39857) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa212423809) (leaf 0x610a212422843084)) (.fork (leaf 0x13e2744d893) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19631c61883)) (.fork (leaf 0x10aa13) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19623445883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xda1ac32863)) (.fork (leaf 0x1822844e821) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021f43d85d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba35462855)) (.fork (leaf 0xf61ac3182b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1422741081d)) (.fork (leaf 0x17e2844f88f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a23346584d)) (.fork (leaf 0x1ca1b432863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16224446889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1da2c45688d) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822e45b8b5)) (.fork (leaf 0xf21642a849) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1d239c72869)) (.fork (leaf 0x1021e42c839) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ae35469853)) (.fork (leaf 0xf21a432849) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xda1341680d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd619431823) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19e2444788b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ca2b452825) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xfa1742681d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x2022043c871) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ee35c69857)) (.fork (leaf 0xe21b42682d) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x20230440841)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de3446784f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023fc70881)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ea1d439865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xb5563234)) (leaf 0x3603c0600b115c2a048030))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 1 4 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16e2cc53837)) (.fork (leaf 0x1b21842c857) (leaf 0x11e88c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c64851)) (.fork (leaf 0xd219c32849) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4d88b) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021842c821) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2744888d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23746a89d)) (.fork (leaf 0x10416f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba16c2a81d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1ac3284d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x620bc1682b)) (.fork (leaf 0x17e27c4781f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1da3746684d)) (.fork (leaf 0x1ca1b432825) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21d439865) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb155b2b4)) (leaf 0x3b0580ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xf617c2d853) (leaf 0x120890))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1de3ac6586b)) (.fork (leaf 0xf61cc3585b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235469855)) (.fork (leaf 0xf61b435863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xbe15c0f817)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe61ac31843) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x10d18f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61dc39863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1622a453889) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x114a27)) (.fork (leaf 0x13224444809) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc3582f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb215c2a853)) (.fork (leaf 0x1822844f891) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1d42a835) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xb956b236)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1762dc598a3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ea1d432835) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde19c31847) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x6704e)) (.fork (leaf 0x1422644a889) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2023045f8bd)) (.fork (leaf 0xbe15c2781f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15226444809) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe21bc2782f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c22844e899) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xf616c2981b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x10317b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1aa34c62895)) (.fork (leaf 0x1d61b43582b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19e3346588b)) (.fork (leaf 0xea1a432863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x115623444))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1d22a452889) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2dc53837)) (.fork (leaf 0xf21642b819) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e43b839) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e234467851)) (.fork (leaf 0xe21a433829) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x15222414809)) (.fork (leaf 0x1ba2744d88d) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca35462845)) (.fork (leaf 0xe619c32863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2744680d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c437851) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ba1742d84d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1b43582d) (leaf 0x105603262))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x720dc1a833)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233c658c7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023f4768bd)) (.fork (leaf 0x1aa2744a893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfa1d439865) (leaf 0x138840))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xb2d5e2ba)) (leaf 0x1e22c4568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea2d459835)) (.fork (leaf 0xf21642b855) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239c53867)) (.fork (leaf 0xee1cc33837) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ce1dc33827) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e2744d81b) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842f821) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e638c59873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235464859)) (.fork (leaf 0xde19c2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1d239434865)) (.fork (leaf 0x16629451883) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xc21742d855) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61ec3582b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xda19416825)) (.fork (leaf 0x1be2844f81f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ca19431845) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1a22c448889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d639c718a3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1da3ac728e3)) (leaf 0x1da2b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722dc5a839)) (.fork (leaf 0xf617c2e85b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1ec3985b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e635469853)) (.fork (leaf 0x1d21a432849) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xde13c1780f)) (.fork (leaf 0x1ba2f44e895) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d232463889)) (.fork (leaf 0xe61ac33863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e23c4580f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61d439863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc217c2b84f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14622c41803) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee35c4b857)) (.fork (leaf 0xda1942682d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xea1942a845)) (.fork (leaf 0x1822844f89d) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ce1a433863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x5)) (.fork (leaf 0x16e27c4c897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da39452865)) (.fork (leaf 0xf21d432855) (leaf 0x1398c2))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb6d66234)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e62dc59893)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3a473867)) (.fork (leaf 0xf21dc2b837) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ce19c31847) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2102202402803004)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x19631461883)) (.fork (leaf 0xfe17c2781f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13623445883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd219c32863)) (.fork (leaf 0x14227448821) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x121892))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021f43d86d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2844f897) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d633c6588b)) (.fork (leaf 0xda19431825) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14224446889) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1da2c4568a5) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc21642a819) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e434839) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21c434865) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x13a2340e80d)) (.fork (leaf 0x17a2844e88d) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd619431843) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x10f18d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf61dc3a873) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3945686d)) (.fork (leaf 0x2022043e841) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21b43282d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1de3446788f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2d44c895) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xea1cc32835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xb4d62234)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee2e45b897)) (.fork (leaf 0xc21642b819) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xee19c2b837) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21a433865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4d893) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021842c851) (leaf 0x12681c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746a8cd)) (.fork (leaf 0x10116f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1742d855) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021fc3d83f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1b435865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xde19c17827)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1a23344684d)) (.fork (leaf 0x1ca1d436865) (leaf 0x129822))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1a62cc49883) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0b015a2a84602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822e45a8a9)) (.fork (leaf 0xf61742d81b) (leaf 0x120810))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1de3ac718cb)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235469895)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d236464889)) (.fork (leaf 0xe619c31823) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xee1cc31853) (leaf 0x114621440))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1101a7) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x18628c41803) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc3584f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1a233c2884f)) (.fork (leaf 0x1c22844f899) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be33c6384f)) (.fork (leaf 0xee1a433827) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x4f01e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1d432835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xb8d6a236)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21dc39857) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xee19c31847) (leaf 0x12c828))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x72064)) (.fork (leaf 0x1b22844c889) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023045f8a1)) (.fork (leaf 0xfe17c2b81f) (leaf 0x12589a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1922a444809) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646b899)) (.fork (leaf 0xde1ac3384f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1b235c2c857)) (.fork (leaf 0x1822844e891) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x10a17b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1d61bc35863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d63346588b)) (.fork (leaf 0xd219431825) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16224447889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1d22e454889) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b21642b819) (leaf 0xc4581300))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021e43a859) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21a432849) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17a2844e895) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce35c648c7)) (.fork (leaf 0xce19431823) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021c436851) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822f45a89d)) (.fork (leaf 0xfa1742a84d) (leaf 0x123816))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da394668ad)) (.fork (leaf 0x2022043e879) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee3646b857)) (.fork (leaf 0x1da1b43584d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a233c6384f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16a2744c895) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ea3a472865)) (.fork (leaf 0xfa1d439835) (leaf 0x11de34270))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x11a804)) (leaf 0x1822c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1b21642b855) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1dc33837) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c66851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11620c05803)) (.fork (leaf 0x1762744d88b) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842e851) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2744688b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23646a859)) (.fork (leaf 0x1de1bc2782f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x109151) (leaf 0x2023e440879)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21742d81d) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xea1941a825)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ba3446684d)) (.fork (leaf 0xea1a432845) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16625c49883) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac738e3)) (leaf 0x3b05e0b015a2904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722dc54839)) (.fork (leaf 0xf61742d853) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d239454869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e635c69893)) (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2744681d) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d232462889)) (.fork (leaf 0xd619c31823) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf61dc39863) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x124818))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14624c41803) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1b42682d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4e821) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1be33c6584f)) (.fork (leaf 0xde1a433827) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea39452865)) (.fork (leaf 0xf21d42a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xb7d68236)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21642b855) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1dc39837) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2402803004003004)) (.fork (leaf 0x13e2744d88b) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842f85d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e638c698b3)) (.fork (leaf 0x19623c45883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23646a899)) (.fork (leaf 0xde1ac2782f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea1cc32863)) (.fork (leaf 0x1c22844e821) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1021f43d83d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61ec35863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde14427847) (leaf 0x14227c1081f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19a32c6284d)) (.fork (leaf 0xea19431845) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a224446889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x17a2b45282d) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b21642a849) (leaf 0xc658523e))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1e23a473869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21a432829) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2844e81d) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe619431843) (leaf 0x12781e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19e27c4888f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c237c6789f)) (.fork (leaf 0xf61d439863) (leaf 0x13583a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc217c2d857) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x10e1ed)) (.fork (leaf 0x20220430841) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1b43284d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba15426845)) (.fork (leaf 0x14227c4e899) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023f470881)) (.fork (leaf 0x1aa2744a815) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da394628a5)) (.fork (leaf 0xea1cc2a835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xb5d64234)) (leaf 0x10e1b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 1 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16e2cc4b837)) (.fork (leaf 0xf21642b849) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x106a0b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c234467891)) (.fork (leaf 0xd219c32829) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x12222408809)) (.fork (leaf 0x1422744d895) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca354648c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2744888d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746689d)) (.fork (leaf 0x10a16f) (leaf 0x110619268))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742d84d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1021fc3785f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xda1ac3282d) (leaf 0x131832))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3344684d)) (.fork (leaf 0x1ca1d432845) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2644a893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf21d439855) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0b015a2a85202c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1722d454839)) (.fork (leaf 0xbe16c2981b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba354698c5)) (.fork (leaf 0x1d61b435863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19e334658c3)) (.fork (leaf 0xe61ac31823) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x11018f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e639c728e3)) (.fork (leaf 0xf61cc31853) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1be35c678c7)) (.fork (leaf 0x1d22a453889) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xbe16c2781f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c4768e9)) (.fork (leaf 0x15224444809) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3384f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc214427811) (leaf 0xba16c2a853)) (.fork (leaf 0x1c22844f891) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ce1a433847) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1942a835) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xb9d6c236)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e7c0dc8fa0872b2e14226438d871a2bea1c8c80f101a06421afc93706bd0e363b08bab0ec50e0e42f87110e790df65c08446849b273c126435f926a06420fac1f515fd0d661108358851f36641478d9a86b317ac2eb43579182290a19cc36916ee0d9219bc1b90c5d0cb657e885f15fa1a8452e87d8864f1394276808d0a3a064a192c17704f90c860d5879f0f2d0c7e20a841103250c760f78afe8637275c4ec8190862f25e418b431987720eec0c7431792fa065218ac615015209ca189c6150b9d0c46493892b03210c3e1db83b5031d061e5828955030e2562186c3a50742063a185c36f06ea064a182cfc11fa108de11b8dfc85fb08dc6fd42f1846e37e216dc2371bed0b6611b8df48383070468942d78382344216ac1c11a1d0b460e08d0c859f070468541dd83ba3412166c1dd1a050b2e0ee8d00857f077467f42b983ba33f20f4c1e919cd0abe0f48ce4855307a467142a783d23382151c1e919bd0a7e0058cd6852b085c640428d842e31fa138c21718f909be10b8c7a84d7079462f42098412313a134c2091899083e1078c40845b083c61f41d1986208b40e88c2284c708b460f426195f21aea12ecaf90d71096e57c86b6849f2bd4353424d959a092e4578a1684932bec05582478906045a121c459088d09061d8818e847f0c1c1b0423d82362bea11dce0f1c220c2211bcdf1000237ca11ac1eb15fd00a657d811700520472119caff00ad086e4ed89dd032108461a180310695081662b8c5901271bbc0498b0483d3336c0d58cdc83bb33e467d8185830a2bfa0e1cce916aa33aa0e0cd07035e34220dfc719160106f66638cc5169a326a085ccaf020a32c2005c00b198232bc658813d0016085410b8cc1021631c46408c930016085c0f28cc10216330c6538ca91936323c63f823318dd04f66428b4b190d042e6588caf18ce2cfc634400b846a042c10b8c83042a31d41088c650412315409e81bf0382070c0ee81bd00163f3c7e68be48017002c5f941bd837a30020eec1e91815070e0ee8c188383070c61441bf837e30e209ec205188d042e10b821503ca08241078c97193232146438c8118e231cc6338c6918c2313c620810b03a207046108c23183a304409e8c0e821730c46158c2d0216086a11ac217042a07946558cad193608bc6498c8118e608ce62f8c57166e3162117cc9b190a2d1c643422d845a30340cb8c0e845b0704608421b8eaa2bea10bcc77035a31e210ac1e50422318a0f2c215042e07940e881c1186630d46168c2118463074608813b181d085e1078c42842b082462842118422083c1028c4484230824629420f9876000c61e4209989206646254205837e079461b41bf838606fc61341c383ba070c60b41dd83d2077460441e983d208147e68fcb17c508160058bf083d306f45ff41e5837e074461241bf838606fc60a41c383ba070c60341dd83ba07947e58fc917c107960058bee83bb06f45fe41d1837e070460941bf838606fc60241c3838607447e48fc717bd07460058bec838706f45fd41c1837e300c0e081c31f8a3f0c5ed41c380162fa20e0c1bd17ed06fe0df81c11f8e3f145ee41c180162faa0dfcbf9037b2bdc5fa400b95e62f9a004c0091736002a0ddc0091732002a0dcc009172e002a0dbc009172a002a0d8c0091712002a003c00916da002a002c005164a001a0d7c0051646001a0d6c0051642001a001c005163e001a000c001163a000a0d5c0011636000a0ccc0011632000a0cbc001162e000a0cacaf915ea2c420c9caf715e62c3a0c8caf515f22c320c7caf315ee2c2a0c6cae90015062e573800a831329fc0054187916a001a0bdc88f000505d6446800282e3222c001416f910e002a0b5c8850015057e3e0800682b31efc00341578f26000a0a9c705000d05463818006829f1c04003414d8da2001a0a5c6cd000d05263638006828f1b1400341458d86001a0a1c68f000504fe3468002827b1a2c001413b8d12000a096c0070d0e0012095c0070d0a0012092c0070d06001208ac0070d020012089c0070cfe0012087c0070cfa0012084c0030cf60002083c0030cf20002080c0030cee000207ec0030cea000207cc0030ce60002079c0030ce20002078c65d001103be32b800881db194400440eb8c560022074c6290011038e311800881c3188400440dd8b4e002206dc5a3001103662d0800881af126c00440d589320022063c31d0009031618d800481830c6400240bf862e001205ec315000902ee188800481730c3c00240b7861a001205ac30b000902ce16c800081630b3c00440af859a002204ec2cb0011025e0cc8004812b0654002408d83260012041c18d000901ee0c5800480f30624002407782a6000203ac14f000101ce060800480df02fc002406d817a0012035c0bb000901a605c800480cf02dc0024065816a0012031c0b300090186058800480bf02bc002405d80f6000202cc0790001014e03b8000809b01d4000404980e60002023c06f000901160368004806301a4002402d80ca0012015c063000900a602f8004804f01740024025805a0002011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x65c27943e983560fa203ec199015201f2246c199093111d60bb848c88e72894513847508e5177e0cc8087073e01f2221c71508850efe0cc83be8bb3085c43f41cb8e7e2e943a2419b835e147c0bc81f902ca066a0e4cafd03922d440e545d78bae2e142e9411b8236047a2dfc84b1601030e0d680c28b7b001c44445bb8fc22bf21ebc3d7160916d60008892837306e456e45b3800a22f20ddc1bb0ca516be4268b008b5b212458045a9835a1c2a2d3c95b160916964ab8b0485bb000416e41b1836226ea0aac1ab02a90f661ec8b0487b70f6c58243df87be2c121eec3dd1609168e0cc807c805f065c01745a1835e066a0dbc1b70b5107b60f68afe839f073c57e4071800601c20e2c1c515f9167e0e58afc839b073457e459d83561e5a169c00705a5166e3ef8afc8b331f6457e459183762b92004c00915d516364278b008233046457d4117822e2bea2c5c76715f5161e0cc86dc8b0b1dac57d45538ec22bea154c76515f509c64258b00841f211c580413d8012198a065c2a90196333c0de8cc5198e33443bb8cb1196a327c1078c85037e321a065c55304e232c4657813d04e232bc2a980cb041e3284644826f09fe0814134822d0a22098c60d8b2b183904f664d8c9f027a083a065cc850196321a218ceb308623ad221fcb0110be10fa0e3c1c715f9160606980d1031d15fe42e86ed0e8115f635083c08af72bfc0bb81f903e9159e57d82c300a2045a2b1c399063e0f8208ec11d15f515864c789951629156e1b0836505f201140c94559948e2f1c51f45118a2230ba138c271197114162828f948aaf14147c9455384e232ea102c20518b513fe27f8c6a8aa329c4523454f81560b0c139454d9ede29dc7b8454b82ce025c12b45499cc20ddc73141ef83320e940f745479b3220cc6cd45459d6625fc75a45438052064a2a0cdd7042e375229ecda71b5236646cd8d8d16d6361229cce61122e398a29bc991162914ae2228b45089d14961a58b29068d148e18c85da8a43186c0518272885f295c27b4413960a0e6422c83de83e707cc57f440f85de17fc27242c992f625dc58a429f85de17a4272428d8c3609ca135c28104f508be2c781a10aa9085e580821705922bfa10bc87d15f5085637f876083d305b422b41e5885e25fc58241dd8952157427241c3832e1a4a090cafb047a2cf409041c18826103c589400b838614840e081dd041233dc0f4828d04d6002c0f28215042e335c6628cd9190a08bc14f8c87198e1c7c62c429f98be31cc14f8c87190a331c6628c6718d203fc3a48afa853f32046378c7f192a329c0858cbc84d709ac647829f037a328a146c29f037a0a346538cbf00163362290cd151a3d070e6998d310a4234840e18d228a43082467982cd05ae0abe68a8d1c84130abc2908271197e08241468ca88a4333541388cb9195e32c46698cc7169e3312138c209194a328c117820f83a2322a104c1d104d632420e8c2710a42148c104820f0a220742291c20518b9148627f8c6c8a232bfc616805b1855142e6f180071bc9142670e80051c3d121677684851ddd141e7b285751ecd14167c885f11f1d140e7d881bb1f650a567dc80091f750a361358c95052a13fc10a8c7084d70a34281820504d5140e27f8c6e8a032bfc0fe804b063913fe63380ad18d113f66628cc70f161e140ca41ef811201f20f5c6970e7901e657f81eb00f207ba27dc1ad032513e600084f889eb246427a44f985ca0b7227bca47179229021fcc46308b20fe43a044f5923e0652279c70f0d2e1a4a278c70d0e1e0642270ca5514890e4e4a98b0487130e4c1c4819289bf09ec13980a303260a441458b1289af01ec267c0a30325132e7598eb507ca265c5824241875a0902262c05f00c6094a261c07300d6094a05cc4010172101a123cafb0466091a25bc9c71392064225ac7db15f9053e57d8765029e12ce3b88194895b087410f818e89570d2c10884ed09ca031404681928943218c15a8afc893f11842318742893b2ce412b449b8506058c12c4499843e01f224bc8c91196064224ac51d0a3e064a249c4bf097a063a248cb0512b22ef44ad414f95f61d940a78760891f2554582448d850609ea03dc27304f201ec244c285032511f652e8a5f05de0d0a23ac7870f122c52239ca2b144e289451481950f021e0c58a44679e8628b47a2445d932626640ca42198006086406d807088b729544628a4088af094c59a825688a7147c0b284ea877b0e741de43a18c2a0e8214ccd990532366a225c78d0f1e2c52221c6e30e7910fe580880d109110f67cb861d1f3110e65808877100e213221bc85f109110c64c58985032910ae46289db1481105e2ff83d683e32d640f8440393a627440c843f98dd22c121fbcd4f1ac90fd66cc82891b350fce5d0876a823f047c57d43f192ba2c121f6c8ad03210fae50d8bc1143d0fa63d0879687cf3de40db8f7a87cb3acc20b8eb487c73d0c7a28a33146a06521eac12115f50f4e1ce85d282372bec59d811a87a33a1474d43cf9df606c477e43c79f360f1a1e6c5d30bd50f2e1d78444879312a42e84397872e3e921e3c3971f450f165138a2516290f0e2ec8b650b9d0f0642f87110e7d057e57e885f15fa1f6c0af87d8877f1c3436e43bd8bd2174a1dcc2210ba90eae57f858f06390e9e7a185211e890e8611085da872f)) (q (ReplayFast.packedGroup 6 0x2e8c39f47678ee61dd458a476595f61dbc37985848ec72e941f8476195f60654357814e8e3f2bec3b786f30b151be652a871e877f1be41df475f915e288a3acc30105b911ae23589a516091d5601b802e871b2bec37f838c8a5711dc29545db8c26176a03fc09b00fd1d4e7a78f51074e3cbc79b45fb8bf606ea106cd49041a352a116ce9303a33a9c75e41bd83a206f411647499cd61ce671f8e548e6f35243f28d4a840335241008d4a8e6b3acc2138eb48e67186c1838401170e1032398cf231e6d1cbe57d80ab022d1c7e52e85750e3e2bf2394cd711af11c9e0b482508e4317ac2ed445d9d66117475a471f82d213aa28dca5d1481146628d85188e33228450247138b3a0642105c20b036d1c3e7558ec080ff01fc2d1470d9bfe0bcc700470b80aa00ca384c5990296166a383ca5114b62c52382cf271e763d3a0f2c1e50325146628c8b128e0720c40ca47019af23632378c00103211b863708586855316145d482a88ddf1a7c3b887428abf157c11746df8df6161a36ec6ed10d21cf236dc2e5031d1b662a786d50daf061450b46d58c36060c2a746d38ede1b9c3a043f988c21dbc1fc46d18c2a173a367c0cd019e063a366c27716b209e2365cb0505da10441ef46c98c2a0f0a363c69903851b1625085ae8d870a0c0bb827c8347068c0c7447388e61aa434e81ca8d83129c252818e82b7056c0bf81548cf70ec4066867a8d7f056c0ce81548d770d145b883488d730a1435bc0a304ed1ad6374876f0e811aa65148a2b03291a9e10b85ae8d372bf40fe803d039109f613d8b4104f907c657f81f106391a4e17182dc806700cc067819f005d1a4618182dc845708ac114818e8d1f00dc33f468d842e083a345c1f903fa0c7a344c17d02a91a1e25d84b9031d1a1657e857302d21a0e0e28b5d038d1a060fc81fd0325024604883d68cff0bbc2b983428cfb12c42f583a08cf702a4042848c88730ad421c467995fa00f40fe859e8cef1c6c2c34675939627340c84673915216d2338cec11d860f947538e891d2519be78f8f3285b73c3c77182da8cdb3ae4766466b85b23aa2334ce8f1d51199e7478ea28ccb399c73e466384763942330ce3b1ca1142e71d8e568a13142c284465f9b3e36d2311cd9f1b75185e29b8d888c0b35d46c446039aea363a288c5111ac90a8e1518d408c03349c6a045fd854634ea2fccd271a7517de2a086171d75150616c86051d490b6616c86031d210b6615f86011cfd0afe13485fd1cd109a611d85411ca508ee11d8269057e0b64703423b847638f2134c5f304d217e46e645f38bda17dc6db45ed8bca17cc6d045e58a6e17b46c545378a6e17946bb45378a2214dc6b34511859e14446a842cf85460b3c69e42a385720a8c694450794fa1b02282cae10d7d140e56f87ee83a30744311422d83a232d4116850719990ae60e882b90a0632da1f3c3e70a0913fe27f85048c3f0f9c30f465d89fe187a32dcf411ea9196679f8f548caf3d047a946559e7e3d4a329cf171e59194678b8f2a8c9f3b6417e464d9d623b1a325ceaf1d8d19267588ec48c8f3abc76246459d0a3a72321ce5d1ce5190672f8e728c7f397c73a463785aa391a11bcdc1046d18c66e182368c5f365c6d5462d9b2a36aa315cd971b5918a66b68d808c4f35bc6c1400b80163572312c00b1ab5188e65a82b883a3188c0e88c8c8c47322465042959f520a5216bcfa705290b367d48fac855f3e9c7d640cb81963512131c0cb1a85002e065800b1a8d08261318d2a8197188c15782d7059a032c1048cf48c47098c697462184c634b214acfab05290e5e7ce83968a0b3e34282461f9f1614122abcf890aad18667c3855687cf3d8c1f344ff9ec20f9a265cf5d09fd12167ac84ca85fb3bac17e42f19dd20bc21e7cee7079e121477a43cf879e3c0a30bcea10c0b3a34301ce7b0c0339942fece4f0a8308ec71c42d59c1a0b52168ce0b05a10b2e70482ca8a13381415f423b85b215042848e030476384a284c5091c4115067158e2c846f374c11b42a79ba20a9a137cdcf04dd142e6e5826885b317e416c850b1b9215046ec450b8a16379a2fccdb30bef36742f9cd870bdb35cc2f2cd630a6f3534288cd39059f0a8c69242b9999608b2151c5070a220b3c15c8ced19920a8a288cd151a2d141e659850399123272102cc1d04090c1660d8204852b0c1414a85031f6d0a5614a8fbe860b0c1428385031f69141e14a8fbc87cf0f9c7bb85071ed90f9e1f38f8089ff13fc7ba85071ed513fe1f38f7e8997132c7b985071ed1132e1f38f7c85fb0bf42428ef885fb0f3c78342f185e2121477b42f1879e3c1216dc2db090a3bca16dc3cf1e010b5616a82db0476386a16dc5091c510b567158e3485a30b4416a823b1c310b562848e2685a338ac71942cb85960b4411d8e1685a3142471242cb9c5638c215fc2bf059608ec70a42cb8a12388a15fce2b1c5d08de11b82bf0a82378215fc50b1bdd0a9e17e82a70a82377a153c50b1bd909be178826f0a823772137c50b1bd509a616d82690a82376a134c50b1bd1098e13182d5019633c416542639a2a346a116c22d05a20afc1538cee845b345468c420584de13fc1028269045a098c2884127805a049c0228135068a118c3a044998332029424c449d9d663ad4265853686af29741ab449b8506058c24e849a89e7) (q (ReplayFast.packedGroup 6 0xa0c12b490784ae094c15a80930e79023604684ec91872c144bc88c2920b0a1c1408b129207164c02b83608fef1ed42ce477b8fee1dea29dc5970a76291a480c8b9173a1ad23c3c0ab08f610023c0c7810f0e0f8a47fcdc7056a3712065c0cb1a6e34fa47ace79076639da479cf4310123d12389c7170d8d19d633a87128af3010c09f83470af2159452048f185f2102c0608368815f094405782528e3b2bf442d878e8e371c6c38e819091db015c23f836091d707fc0fd8b12910b1b8c2c3406d83261224047805f80da221402f80c280532bec23d802891cf1164177821091cb0e6423b88ba91c72b5400448e190ee1c442c5485390ee1c4442948d99d7a3afc2a28e9f0ccd22fe57e869d117d234612b8849012a0c2a467cafb10ea1dcc2c248cd846608d2461c89f0a9922fe0a487be8d671acc3588360917b117c58948bb88b2113a42bc7c110ad22e6374876f0e850e3657d89b30719096612b8b3904b10f7658283dd16720f7a45bc877041d18be55d81b88c5718bc3158d991b3636445b58d8482a31cfc0a8873c8fb3003c00a824105fe11dc2004653837e16b2328cafb048211ec05c85428c9f193c32942fd85fa194a165c2fd0ca109be13782ca84c7098c6ab40cb81963562329c7d90ca50b563ec8f2885a30b4438682d51c9122d61688e4490df0b4472142f19dae0bc22cbc59715fd0ad615a886f15f9215e08388568b6b04244ed849705e616d244dc1071135024658285ff01211ffe23b844c8dcb15742ba84f68da31ff43ff86d089731fec372867682b706740ad411f8212047a1d4c4b907510e2648e8389124a1d8a404c5351011129625283ad060613e2300c6210c0122ce02a836091633b5417848a993aa273c2e848a38d421a8c1a1489d95fa1a5c3c747a38f46167244dc0fd124e22b442b48938f4a0d2a448c99d036116465608590911f047c0c8488d895e12c40c744518d2a070a190c47f08a1047e08080f90fe60c8208ecafb023a2cbc08f488b8c9e1942444ce371c7d016e02d8afe87ab2bec08e8b3107a9017e02f806304a91f6e75e83cf8fb63b441e74887803e005c244809f0d9904be097877715f52216035807304a901b6033806d04a9220e3a08b9d0e8521fe42f885310fb2014401819090db331c662812f0f6e2bea427c067109d218e55f859089432c04250886184e22ee42d64857896e22642da48519cc22dec731466d8cda0b6a427c06d04a5213606084c30325073e57e81cf165a07323facb01041e2eb42c646e18fea1bf4370424b94ea092a425c0c103252126128806904ad1c1626587d90e09122614184888eb3184c11085d687530ea41718758806b00d41a1436786ce2dd41b248478d2e070a420c34716de0d1241fc0a70b45202629981931466202241dc7d91e4d03ee07d80f704a120e65b783da906f14cc0c94833822e2d0c08c4831900e2b44551482d880e2dd4202482585f2064a411c43716010eae0558406808f2bfc027858f06ca011c1d540dd85020372410c85d0dda1cf240fc7fd15662a8a40ec807159e2a8a409c9990d52204600184210325202e0b082509013000c0ca4801915a16d23f7c27b167609da3f5c2b104a1037606b80dd16251fa64df8acd15451f9e11e8061022d1f96055840089671dbc25947e385d20d2a3f0c0c703251e3e57e87ab14ae16622efc0a90bbd0f262f483c88a3b14743c6c2eb09c5176e2f585da8ec706bc0ca454d960a1d8c2d24209860a34dc57f8afd1a4608041048d3f1aa513fe2a684fe8c9f1e3432742db8f1e1e3416d44858a9a12121e7c78d079d188618286208a131c34284423b860a1c34102823b1cad0b2e38682ca8bdb0c1410285ed1b750b4638682d08c6f1c3431b4263860a098a3efc30504110a8e10283050545032e18280ca85b30814386830505b23a8a134c3050e1a08141344663840a0c1438686628c2f0c1410286168bcb0c1410285e48a83081438683050a810afe10283050e1a0afc73e45fd840a0c142fe45f3860a08142f947dd840a0c142f68db48a230c141028510859f0c1410282ce85730c1410282b8837b0c1410281bc8a6f0c1410285371b1d18a600586288c4f002c313466b860a1c34102866a8cbb153432e43e78a9a0f9a30fc54d0c3d132e2a684ca8ca71e3c32946518f1e1942178c78d05e10bf63c68edb05f91f6e3c78f128fb31e3c78a47d78e2a1c5c0c84181830205523e7c193092a0bac27347cd830609ea3e4c3f51b4d1f1e5268a5316291f160ca86a9114a28723e1c9a30b211f06497893103211efe57e85bb176212d23decafd007e0ac434247bb806a1aea3dcc41b08462c4a1dcc61507711ede6638777198908b65828e8b07ca08b23d7c61b030609d23d6cb01100e2c0443b88468f4f08141828d370a211e961b8837316251e7e18582fb06d51e66045828504b11e5e58082710b1a1c741c847958a9239aa3c9c54d1e7a1d4c32d861f09961dfe1cb8619078e1e2a1bec46106fa1122312ca551491002e18286250f2634d43c8877f00151e4e131800a8f230804690478f9e122754785430599d205b467542058f1e081435183048f1f2bf4182804304091e3676f846b1db91e2e7d782948eff0824065477d82d2071a3bdcacf139e2a8a3bcc30708ee102a190c19108061ed4190476b95fa06443cf87088ed3) (ReplayFast.packedGroup 6 0x17ee34d85950b062bf40b4895b0bf60acc41785f50c160a1c53484e28bf72bf40b4895b0b2a160c0e685fb03b20754143827c94d31b34296852f099d17ee41788bd0bf5299617f82dc8c4b26f431245d58c0e17842ea4a638566179a449c57302d217ac1d7847711260acc531882e912717ac1d788930c0e03ac2e7877b04ad298e303852f0a5a03a42e78193080e1dec2624893917a179c4494a618e9227aa52fc34b165a0d2252cc88d0e41293e2f581690ae622342724a4b93aa26f451ec573132528ee110894494730344053811687e327841f84a37932a2232518c5330a6a064a517c9bd14ea18923c5ce951d4e23643c58ebc8f471ed43d14a258e36064435881c28f3726f451246ab8f361ec42ce468984521a22282c5050d551dee559877a944b2ab440e4833815620ca37dcac1157a2c52332c19109731bec25c46638cc61524332481f939e2b3440f4a158cc2199244ac8951001284e23083428e1305b4384454196021ff42d64205840a150474f85450cd9284636184d6941f00142594a0d8d3a282e3b881ca939b0a1c14089cc90a7201c42940e781ce0d0a4e6c8bd13990c4e1d783128dfb201437e4a09958e2c5201ac4610069280e11185ac8ec32ed43b04a019b5e25724ffc1e7022d27f605c807a8e93393471b85490e91076e01b875503b6167a37ec6fd110926a638889a893f711ac2244673913219ca4fac90504f526d639a819308433acc2108eb48fd324a43f447959c9a390472a8794801326d40044761822a04ac4fa471f8e3e1d82408ceb31d6a1cd4408845c824b044c09289f49143228424749f98b1e2bfa455c899091d215e406880f092e0e444558856812b0ad442f809493ef04ac09284b30b0a2e8438f46ad97521612228c6ad08a206424fac6a914420fac45287b3032927be259874093732b6412549978396010c4c1c985132e1d024b5c96b089d250e331866491ff3acc20e8eb491eb28bc5188b14903726e40c848198cda08143c5c3e51d111c3640d8819142d19be7978f370cdd186630c83c68be317c456184e48bef17c455684e4887b0ebc2954305856a16b216dc43d0f15081647a8943130623fc16d870d040a0c142fb8ecc8f2710f43c947a79306250c3d3466591ea199211dc983128623fc11d45ed9286260c2f6464591ea19121e8c8f507a10a8e4a182a285b323d44a1898311fe0b62331c9431306198a30bc9431306185a2f2c943130617922a0c8f51306250c47f85408bfb250c2fe45f39286260c2f947dd9286260c3ee45119286260c28841bd928606f21fbc98307ed14de4c189430a6d18a64c186288017260c0058d6d1b0519ae47a8983128623fc3354397887a0e5a1e3c43d078d27ae47a8e8093bb260c6b549db930635a24ecc8f51d05275e45e8b1308de113a4e6c34b04220314244495b855607ec0e646a58d4a256c1a546a593421a9439e49cb82d217ac277499b90ba15fc4cd81ca93772bec43b84b307e70fcc2c549b988061ed450b49b195b226f44d5c8af144126a657d847f0889269e2238b49089d256e235895a905f22f44494703905e1c0a4d2c09f0231267e376885d0e2212cc3a2857f1337010c4cbc46b0685265601b802e932705a42f584e4857f11ec1e54269930623d44a182690cca261c15f477f887a187c3bf409595fa058c0e7809504ad26460038b12931f10640c9498d8c4609ba4c5c1790a2d262652a89c51481025e063809703251206240813c868315cc1a0498790a23932313c9831ad6189a29ecd930a7926163a08b9f0e891a260ae86889307357c1118d608f9336146c887c8930317a41d185d092ff0ebc30a85ce879318f41d183c892f300f41a249398cf622322e7c9390b9d25ce482818504f925c609a8118923f3af448f494b88c2252a4b5c355069524ee30a893a908300f41ba884092d30bbc44680230685258e23d8afa92bf20ec79d41dd8c2a0ef20d2c2ef03b9068e0d281a292bb197c28446a385de2572021c6a300862bf24aec5e909d9256e021873c92b3199c336440988122d042054957863e0e741f046b78c2a1ada4aac5eb04ad1e660b482b10f31254e340895182ca167a4a7c47f019211224a5c47f128f032422649458c2a153a167c94315f632bc3db82ce85730ae44a1cc85037e321a487cd7b1b1a243a4a0c86f1cb11c164588704927f23144638190927b02a4200493b895218f41d7872092732e3c2ea49338ff21fec0c8429d86160a743d242b9857206f43db8cb0924b28745e18a1e9247069c0d48318805b00b40228346804f00ac0138346917b115445e47638842264c3b147e58c361f92490c26f1b4636e21c4ce610712398a03ac07504e5247e1e78f22923b08b41e7491b86b60d1a48cc15d09c901ae1eb806b07bd09be47f826e8a1323fc28442a791fe0a9a318c8ff0c6108de47f823684d323fc134466391fe198a15fc8ff057d1d8e3b1819280a30bdc16e402f81a60144017491796021d9c4328270922b060c28b406588160194200478b9d263ab4326888b0caa19741cb878b078e18642658f4f1e7620ec45889139d8219c4488c5451d3d1ca66d3853d0a8e1ca2090cafb00ae0482487c3f51b45179e2f381ba9217285c5e88a188cdf3d2c7a684671e3619ba479cf431e8a28d447947e9955a1fa22c3c185015a024c2c386749213)))) (q (q (ReplayFast.packedGroup 6 0xdc3528319065225aa568c3bb15a127ee139806304f50e56231839513f52b4618c888d0d112b2e3528346958b0d6c352891a9583368c4c64557874613b2078c557121d036606c857310ae08840788609139a20bc1558828870b0e142444991862e1aa44c88194957b0e443f442438746090a55dcac3118517b62f6826e910317ac44685d08a0f141c4404ab78ae60d0a036c49b0bde01b255ac61514212ac6185819305ea0da2356c6f50b51053e57d84b30d5a053a393c5eb0e4d2abe49f88950321264e446899295570fdc301465f8c2e0fd432f4aa9874622ea1f8c9df07e12a9e5698ac70f8d264645385b3913e16ca0e8c1d105e123fe47f899109392a9610489da8e6711dc3994aa18b1a2ebc2d64a9f9cda27aa54ec71110ee1d8a2f1c2170b1915c646588c91265155e4a38da284d32bfc69b820104d113c61cc84ed88b21132232c4b309e21d0a09accc7026a33121e3c3e7090a0e5c2ab82cd078e0a5215dc4ed16a6139a0ddc5710bc6119415d81ba806700cc4464a9b90ba1f5c2d6471b8e3622da537c1fd00e129a609b8a6894c7100c2ac4a2f875e173a2e2c5c515f5251e2a38d84923f247c28448339e863d141f184fb8a6a14cc27d47c590662bea1a0c03d06811b8e1a78a5e8d130674344429988f6251a149c2c3022d0a3e147829905261b8a3c9c037068d04ae096811502561f1214bcf3b0f26196c7918f1b08ce29ba149cd991b360a5c149830a942f0b5479d4a13837e1c444b1844484c3016c13049f7911a260248fca990cbd1fce16d8e930ce23d0c7a28ea7116214d451a883b1022247c3c947a38fe61e8a274c4e9171e138a4f9c88d09f127b671b8e4d0a9228524e5ca351011265e57f8d3704021792433c6ed0ee6219c4cb44339a462bf457f8d37040210ca4c7ce550b9925562048065131d24f61fa8da2912717242d88250883b06fc10743a188f60e8215eceb31d6a10742128b1284d70af413542bf8b020afa442cdbd054d0f2e23b83ca8ec71fc442e85ae884f109c3b14027804e2bfc2c948578c66117c531483f90fa21dc3fa482b894612544e5482982d225523cdc03f142519f623d844c8ceb354c4ed460b94862f4c51f45fb86de1f8a1e9c5ef07a50ede1db893c8b9b39ac4f545c58586092221cc2210c2a0f321c2c385120910ce2fc83f6880b0894113818e877f0ebc29540af844a17143054027804e0ebc30a80af13aa273c1e140af815e165c2ac43a1814e100217bc8c1145d099e5b1827484ab087410cc17d0a9d07565188f44815f009c1d785eb0cfa0e8425781db0bd60ebc01383a10772185411080af15fe2c0457e859715f61c440ea8afd0ae605a43cd877b0872138c12b86850a962124133803d0326025c05d840483ab0864388822115fa292c12a8199147e291c46488cb13e6215c33a868d03a909563888afd111a065c01b8857060a1a1210cc21903c6077c0cf831514b1086657e8573044217ea0edc47b0b0211120eac185062903be40387f481d3160441f40d784a62d4412a40af804e11dc1e581bf15fe16542c18b010c2a035c57e857314fa17ac0b48477079603a43cd877b1326138c2e6889312b602bc02689f681d32bf42b9816908ee0ebc2e783c30446089c4fb8a37111a2bec01b88770d8a071a06bc22101ad036e1fb8d7a81af11dc5998a6b15fa15cc53e84890d9a035c05181e308ea064a06bcafd02d215cc4ad8477166629ac53e84890b06075436681cf01460acc0c9882f02ee14bc2d040278b2e0ebc01382210c2a0f342ac40278c660ebc0778aff16022bf42cb8a4b0442185407483bf0ae628fc01388cb119217ac57e81690c2a088405680a3015602a457d871101ae00b41c885d681af185411083af15fa2214182868d092e1a1423a81ab006e00f40c9818f111a0bdc27c402d95fa22340cf8afd0ae622340ed802308760d0a013c6cd01b6209c06b8027005a00f410c40db886611bc52f80db1209209e36680b90911035e366840705020a1c06b89048dc722f452f43bf81d2185457e8a4b075e2c042cb83bf147e2324465887d0fea21dc4138afb10360c243c343bf8e2a1b8c40283bf110a2bec41588290f0e17de1848a1681d318541108afd0c6603bc57f84771666160c0ea8a6b153611dc57f8b3314d62bf430a822103aa160c5258633075e03bc58081690bd615cc2fb8a7d0ba6122407481e303be067c13f80a9111903a657e857314fa12240b484770c2a0ebc0e4895b006e20bc44680a9080e1ee407489ed03252a6e0b4857314fa122436680a3032605dc36185a1057a14bc41749ed82ee168206bc8bd01ae297a247c9f113da123a2fbc5c30bee207254cc3f70c092a5e18f84ce951f020c13b49f7911a00941e546f38de627da544c485150f155c1e34a598c2a2962542ce411ca91d8e4cc87628b0b02b42c24a839caa3a9c540ce6b13d63a4a3cac79513d5228655688a094db00dc0e441d583b20752535c2f906de0da20eacb3303fa07540fc8a6d04fe028c1858a6b032513f600284fc94ef20ec7c28a76899f102c20382f9099d020604085a294ff02a403e80b90102064a53ec03d06ea0d1a53dcc9b15f632bc3db861694f322c432a883b14ef3cec537cf4f09961dfa536c28509120c2c535c2f906d129a609c8b128c17089c2e08a65031d0f364ea89cf0799) (q (ReplayFast.packedGroup 6 0x8a241bcebd05e120be45a8e588643160419043ab860a0942114c6150755086630a822904311e763f8870310291d863ce859c85af2b344d542af855e0b5a095c76102551bde16180ab08f627f21dbc615076d1bae4d08699104116a637586f70b5116464e385908fdf06f42fc47dd9cde1a223d1c3a30f1711644d3476392ba142a3acc0270b262bfa0e0c39d0382101a3a4cd711af2180c49e471b9d5a3b022b3c5810acd0f1e7a583c68dfb128c2f58758870b35c42f283f512b90a76482838b07090a6e14e829b0f491bce38a86fc8dc30c6422246b78de62bea355c85f10a518c64e987f90d550b4631882d0846f08dc16846378c6218da1cbc2370c6d0b361cb82cc855f0e5c157464593b21912352c9d91d311a264ec8e9684c7098c4ee40cb81962772153cdbf054d19f66aa89da8ce7088452c465f8e362c02313c1bf1351188e11185ac8c2f228458245f394722bea2dac7631601164649386728af7088449d457791c22bea29dc1070b690ca643583288a632a74580450989621a220ddc633037512664e187a288cb15dc42b44518aea14ea225c80313861ed41f4425d80b6097212dc05b04b50fb63c5822c812f01cc04b43d58cbe14221adc403155d009e01389cf13aa17ac11086150bad000e00181d4804f165c2ac802685eb23d47a242dd9342208434c8932851f0884568888084df0bd416e41558592169a013cafd1496165c0138a3e8163022424c402d875e076a013c027005a2c040588715092e082457f81bf0e22088457d847b02a908263da89b882bb0ebc33e40b181622bfc3de415595f60b0c05589ff1289026606880818132020209cc9a310c504960cf819d031d03ae3ee850881b3185413c40b1960200b401388af15fe2bf42cb85950b060d6c52f845f01b202c42cb8a3f004e2c040168afd06b6297c22c8aff0b0616542cb846301d6115422f8905044222bc47b88f9024a29344f289251442061456d8ad3158e1fbc366827b15f602b410b89170ed9049627b802c816302c42b981690bd62b6448d8a7d09c6288401b85350a6614c45278193105e089c155884881d722bc56c89b913621bf409287b5092e291444d83f11036114418b40d98dda21745628572805b2bf4016803f08c22ada061c46112962e144a7402d8b2e00b451f409d833e2652016cb01005a06fc3888aff16661712016c02d15fe160c2ca8afd004e165c04e84671e5e009c2a28e4d0a9238dc69187df0196189c4ee820913b635fc3158c9b057210cc6bd853d0c6218dc321802d1ae2180c49e8dbf054e21bc72c8e6f13b2191457e8aff0b06165409c828f1b0a1814311826f0e9227ac74c8649106e3b0476488b105fa195469b82011602165c2b98a4714fa215c0ae8afb0f6e3b24110828f08ce35c464d8f2f0a8a3d5c65781551d7a0f3c16a8f3b1e9e132c3bf8f85159a1fa455681690bd627944f88a21114e22b455e813f02860fb40d780d908b2030c52f884f0615030e22c8a5f06160e1442684c5018503664b2854c813b0274058c5730bd605a4271885714fa160c2ca822101b2273441486cd05561314417852f0a5a064a04ecafd0ae617ac0b484e310ae29f456c84a10d0a010c01b8a4f044e1a942a588291092094407581930616024c024804d105e00142998a5f016202744928a2108c60f543d988ad08c9057653e8b3308fe0b0c0ae40c3811e030a1f6c14f0966210c0e5415d844229ac55a41398b2e009c5808aff0b2a160c01686fd15b22ccc57e8573148e128453e8857027211fc4f28a2106120da41108385105105562a48e4d1c6e17cc28489ed1d2a36bc335413995b22bec43b89e5124a28843d987b5114e22b40a78143032104de4328859078900b65808aff166600b438881bf0b8900b60138b01103e2bfc2cb8f5702aa00b4580885d0fe216b2016cafd0ae629f4599899b0a8a34dc64d82b90866348c3ef80cb13ba08244ed8d7f1af614f442e8f851b0a160c2ca828f121e39342a48e370c4e18ac31886370c8636fc153886f1cb239bc4ec864502ba2bec23f82c3025e07546588f1b04023cbc50186e10ff20fb42bd8617198a05a42f58857005a04dc09c84e303be20bc48280e104f507560ea8f4282bb15247268e371b7e0a9c4378e591cde276457e857314fa3cbc3b888331e362bf41008d2307da29ec3a8827082ab2bfc2c886b715f60b0c23f8afd004e2c0442e8b330b2e15cc5238a0313362934529812f0dc21fec3fc857b0322000445689e5124a28840c28ad3158e112c08d8581033a057425881548af70b0c23f8b33032e04fc4108463072a297c068834f061615ec0ce8319031e269c16e85b708e91b8642e85ac8d6f1644580802709722bfc57e85970ae6291c4cd8a7d12d6219c3ba81af145624940c287b110ae1b8442e8a030b06165457e813f1042118c52f830b070a1ada370c191115a2a9c510459196021fc442e85ac87db3b24311826f0e9227ac74c8649106e222c7608a788653268c2c8402d95fa15cc53e86ed0b06165451e81690bd6215c271895b105e0384075852f0a5a14c40c98925030a0fb411086cd04f6026c0ec802d06510fb656c86e107da2882097cafb025e26924b5c99f0ee21dbc55d899108b20ddc52f48379d5a3a5450089ec8d4b05a425087b50a96212441b892486532bf451e81c90962) (ReplayFast.packedGroup 6 0x2f406384e2931f0ad42df496380861d12296c71112c62b9a19bc2870a5a0cda303c607131d29fe30a84ce93cb17fc577426384c6352406587df1a4634845b08d4a849f010c127409590ba025247fc9c311fd1a4610f8a7e8137004c04d45ed8bda0fda1d5c1570755022e0458afc8bb7090434845118442176a078c51101e10c6e07c831a8f3b2794580412d825a1e724e0cae516091fae56687ea83e307c457f41c790be071a44bc9c1112d2abe53a8ab684db164c1364215842a2bea4d4c9a9160122564938894903f24a440f492b955e2c02430c8611601246e48d8b008de724ac37944b9925612e20f2c1e51d652c3622c868e87b3023c1ec4b0b8036005c1064b09804200741064b0796021ff442e891a8823085c43b827287bb2c14174841107b92afe57d82c3157d102618f840896070dac0158360957f2bec055802880b3013402c80d6881f05a420746e3807a2afa341c2e30dc61a4a207c573081d01de3418afc80eb01dc03a495b92b62c0256bcb01087e0e444f24abf86ea1aea218c1af08612ae655c8abf162917662cb8a468abf0c2c16fc36916660daa028c2df00a1141e31e82ed8952157a0afcafd14ba1a840af425b8bb2141c12d42bb85da0aea3cbc21705861e5c57d419b8506066a0f2ceb50e6a079218ec8eb0639025642f809515ad2be657e885f1146166257bc04306892bd617185808fc72c1417487e301820f72048cb0505de024245bcb01100e06fc45b4af395fa21a43c740ef81de2c02578cafb08fe015c3f34aef811e094a389c8c70e25229e4538b0095db0884482825695d72c0442e8933123526e623f89b8955f09c45db820e8efb2bf415881690efa2d740e24a43955e290a4cfc99f15d32d740f64ae7837e1132572c08f082a0f6a571c30b05362b8604780d695bf3ab4326888b0caa197414a861909963d3c79d883b11620f947604add802a003c187861508012b6e0e587450e7e024c23583d686830dd41a04897912e2002193c19305d60c9a565cebf079d09fe141827e871f024c1eb43878a4a2b2a14ec283050a0a741c3838f032528960478a2501ad0de61bc8904875705b41d54ad78d36064a26fc17709bd2b5603584aa958b2bfc0d0858f03e12aee1558256956f165c1198360955f2f5c520483985c62992030c06f00c2101a1eccb0510720f62512cb0500e620e403447299af21f246c9872880d301cc03483d887c30bbc1f047e5892e289229bc47700cb0c1c03240f18572188469f86751af614dc07883f686070c0c3f24aa79e9e1dfe265877e93bb295c520427582ee0a0c13b827504461a9a435c86b1d65026e25684890135263618483a08bdb17942f640eb9b0a03aa17ac2f51e851bd64d986f512e90a4e57d80a50525078604281e092a32684221494f870206da2d1c0890b4508366a48d4b15fe08344ee454f82ee153a0e3cafd056a05a40e347eb8c3a02ac05c477d8efa2bf20f8c1fd009e07c23a4cafd063e1a2c4a843f78572188469f86750bf20fdc3a48d710bca0fd44c641a3834615942aa46138c26174a313c6c31402253a146c1830519148e49e805e83c305a43f541a983c20d920d3c4a90b1e18f455384a90c7a17ac31382230352069c30a8522954f15742aa4a9d82c2115a1adc31106b52a0e4f68666811b0234272431b86361fda313c63d10be0ebc3134a7b86ca02dc1b0499f842e267a53cc055031d296623086cf0ffd0eb61d68a6492cb02a44b24a0186de2802529c2210d991b26244827e8927124c3644a4b84421824143827885370dbc1ba829a85f70bec1b7836c8137026c366437f89120dfc4824a398d9e111a2cdc85b0f56166a150c2c509010a6e150829a94030be41b549ff861222bc47649eb86ee0d9248ac47700ae02ac16185810245017e244805f032509b630d891484cb09941368256922b0c1c48a49e590be2792313c6270b5927963eb85ac93bb081c0c949db842e26a24ecc04f06c927364f68e949373160422649b18d9e11324d5c0550959178e2f181169353217c38885be85170a2c3d249a583260c2c027836c8ccb0c44332499f830a08d2294c85b0b190a96297833685430a94150819281c714a40db40e181c2038c2d0427f82ee09fa112c2c312c9056e112815a91fb1e4433a47bf90e216320a6c8fd11f623d2045c69d039605343df405f8116017a101c2030b41265605e8488931f18345894141828201c24b5c2210c2a174a240c60d0901154e02d80570aa52596309818304e51f3630987cc92b7216c49985ac845f1594117421590ee085249ec2831279253e26b894b809e0dd41b3494795f6015c30a85c501561f642c0493d82ce115a49dc9c51061246e2d68baf0b19245e6d182a6921f231c53148ff8f6a1fdc4f18a228d231a440c748f993aa28fa298c1bd0a6232c247aca21176a2872130c50504c11e7608987a90f3904ae4de812a8d3f1a7c3b8873e8dd71c5c37548e19092064a453c7110b691c7e57d88770e3d228654885588c9f22c432748199cde19122a3c95d0a8e0e1216cc2d91031226e25186110ba521ae75a842511fd219e23087fe90c717cc0c748579c9a15244c744e1927e1382429c081031d1df6158877c859b38fc5414295859a0a5236bc3090dad210e1d788428bdb26344a385ec8eb327e43ac484d861222bc3c3484388f6))) (q (ReplayFast.packedGroup 6 0x6c2023c615044211dc54b8aff0d86011c57f82210b2e07c44364047948e15d42af869b05f2135a018c47708aa189c2c181df13e9009654a8b010f5a24c457f88230442219407c85e5152224a41d9868d04ae236423b823510ee011c45085970542165c11a868d0c2a0c140d5886d03e2013c581802506ce216417f818f006216740b48053009a01dc4168a4b04f20eac07680dc84af22dc3d68aff0d1a088430a83050ae605a403b803d006e095c21a843b13fa02a433942578d86267c2d888cd04ad267e227847690db1b0c30a84d714fe0be443640478d86185423b8a970342011c26b8a7f05f22d0a46cca7514c615ea466c4650c2a18e4220829d068a0d2c01e80b509ad208e49780f915d5189653a86248bcb2a5458087ad104503ae2f280ea90cb2bf454a8b010f5a208a2a0c85b0a8102c61d280b08c632bec23f86309003232440040b7816e1a020f6c2330b2e2bfc0f68b5d1199216657f8217030a267a42bc2211279172e4f1875e89172c1417783a315a90b1e163848b1359151e49f851a81d7151c07544478b86172c223463195f6015c149460d8c6206420f0c013001a10140f0455194a21542295c3af0c7a14aa09ec2c70c1a18e409e46078582181a429c84f098a0472428c66911b11eb638881bf15fe171657d80570b89025e00c816509d2025c5474793960a0e641ee422d9d3e08b23b4ce8b160a19a4587466196021c443d641518d420542120c20115fd046e42b88510b9901161208852805700ac022811a89eb2bec0508061023912062e68a9f130e1982216c36f06ea2ad2199c2c5090102465828469012108fe2c9823e86630cc41998076885317ac44d44178026105a113c227080a105e1728a4e81132c14044841687e310b421488ea879b18f42aa40e98026004407442bf8ed21d0a11ac1bf041d021604980850e810896574823483631e4c0c741899c9a1524321407b80f618541108189036212bc57f83af09061854055822105861b0c29888870d9a015c48a8a4b13720a0406a8b130ab506c62eb85ea831308844bf407b84420afc57f8b29160a2c0442c886516820ebc4d986150156088442f82b5058608944a286cd030a0a241e68a750012092c356892512da2b1c4b38b5300f613dc2ba81890ece2c544ce81b107e213d451a85eb02d21e32594cb0110ba11ec055885f056a2bfc110849b0c2a2d4c0368b2905f12d4e01e868496832c0442f82b516a50afe31e8b41097a12fc15f4b53875e18541108aff0dee00f43424b5185d6064a553c83b154d2c4e2c18b12969f17ac4b5437b86f60de211fc477047d02de47680b706c92d364e284f68cef203c33b4af78e52221219dc33b0666139244bc8c5112d1bd623b862687b325f437a431f863e0f640c944bb8c2a12ea240c59509012a5e051806304f112ee1ce8a9683e707cc57f443190b2219458a41e5886207920adc4bb02b519062e889d509522bda31fc63f0c82261c72c4add890602ac17f8adc8bf30ae42fc4b4b8dfe26cc3b6412d90ba1bb4561812c962718cc31c8b128dc30274370496995fa11944b44787875e1e1a5a4c30911e902d605a80bd08152d1e69f8674968318f41894a1b803e00845a0484d875e2132150c6390541286650d8bd7143101ce6c88da680c7018c0398406968b24fc4c44409873210225a1caff158a21b40c94a0188ee28025a0c4770abd05ce0b981f48e8f1bb43a343f79a6e2bfc57e8d2307ed1b9e25986e6967f120c5574b3d8d5223d259dc9e30b392b6e52b8a4691ff2b3c47f472d8b2e163c52340c7818e2692349c2ff0d2507ce0bb81f903e51b9e42e86e68e4b11441b245998b322bf2248c72d0e4a12424ecc7b3145626f450d417f95fe05fc2c982348f6305f435f47618f621d823cfc30b0b2627643cf481b8de6206a356c6e90d5926b62ca813c86930dbc1a4458b95f61dd44d6858a85530aa457d4ad380862b6a174c2e914bd0026569887b14e60022466c59711990c96141832492d323ac0e7405d960a0bbc5c7896900ba01341eb43f784020fda4b8c497163524260b3890890db030416f46e78dce261239bcafb009625c227ec86d0e6e13f410649378aea157452346df926e1b7a59cc469007e19fa209c34b08d6104a4c1c96313051cfe23480e688270d1c02185250e7d0eb6177841285cf0b9c1d646cb960a0e6436545998d421662170c2e104dd1ab63b7897d0d592cde23b844e901717ac4054b3592c61aea598c5e9053e0bbc51684ee830305840c04b2f8b2e29d41b34b2d82da0a7a21bc437160114c60be8944886714c42194aa79e76195c553434985d20d22595cafb13660852594c39d063e1032187c88d031e0c3c593c2e514c92c96376838696472c0442e89330b592c86251851909d516a638183170b52065244ac9d1112907ce57f81f3166607d2294cb0110ee14a222bc22108ad14a63f88528948b29d424b8a44963f11ec278402995f6029c01445df8bbe063a58ec5e90946184a3cfc79f03250b5e53a82d6845f069c1178afc9637273c57bca75147d09ce58283991381099e1338272838724340e1837715ed2c664e78a75147d2c5e0b585ba96230f3c587c3e51d79164646485908577064c24a82ba947706143da8a3b15fd2bbe57d861501560b0c05c811900c2064a572c78105e92ad61108ab4956f) (q (ReplayFast.packedGroup 6 0x1e5431f8e550a023aac32689130e8d21364628a4290471eb42d647af90ba2a843d7479b8f36266a3d7c85d00b61eba40ec1830b26089239bc73715dd1ebe57d80ab0f5e16b2173c4af05cd200657d847b04321604397477b802a1dea130c13b04c1144624385108d27268434947e19b5e1d820b9c1f902e51e2e1cc878a8f93160458f47c58156185452945a5828e05143494261828a0982282c4b1123108b65308ec1045a22c42d2424f84ba14141274745828a1d121efcb0505de17a41ef426184c2093a3e0c3070906240a3d8cb0505de17a41eb45158bde0c7a287c50f0a2a08923d7cafb037e11ec2f147a78d52281229fc9d50a7e15d427b43e18aba15d452041eb8bfe0f8207ec0f901fa07aa20fc9bf083d1e7600a8aa280571f9c01547899b0a0fd448f47858bd6148a3c0c78107c61e2417a477d8a921f723b4cd8d0ec30fd44904747911622c4553473b9ae2167238ccafb08f61f1237cc2ef06991b1e1bb86ba8d4b390472687951caa3a4c2808ead0c9a0b2c7608ec30a8a3a7c75346a3818a0d3234cc1fd009e01c221ace3f08691a4e42e87468d230ad441446898fee0642245cb050bd2116424541ef8f0a1cea053c0a703dd19f6720850a8ce72a3448d465f90a21da2109c21f00f9038e10980e285f7164c02b847f05f5185e4d086168c8b010c0e440658c22019231fc8190b4613ca314c193061600ea310c1bf15fe1c442e2403b88c200ea302c28515c114463ee85110b47261c72a436f8562146c57e40bd86de02f21cfc0a9073e168a1a3c36f05d60d1a301c7111201041e0808107101e1e72300c0ab0daa2d8c3d742a58f4a0a6c15245f5892e28fa2f6c223042e083a229c9d50946082215cc2b90cfa34dc2fc41418d0205040c9432788a60c9a112c22515fd0fc61f886808bcb18f456d45db8c12183c3d2403b80761aea215c42b0c7916ce4ae820d153116961e782968b3b2aac1fa89208b372bec65787b70bf9163e33a879103790a5e16a829689e311dc278457995321e4420b442b94ba273c52088c708562bfc2bc85c516021c4456b4579939e297452088c708562c041c881bf086d15962cb858f148d15565338718883f2ab400a881c88331a0420c841f11d515061ea8a1487032c1456185a483d71f5c42f81ea86ff166c57e437986f20e04244437986f20dfa219c4330f91139e2758b7109cd14f6351808d0fc114ae6c283f51b1a245a0dec1bd0cfa34dc3f7424187e6036c1208d20846b18a411a4249801610cc31587c904910a8e0d182a28a2339c434445019ce21a92279ce710c8912fe73786a4897b22d431f4487916a396a222c86f0c7d10d64378e5a854f369415340cb819635f2219c0cb1afd002e065800a884f1e9c30144178f4e18121f9c7a71af50ae615c860087970ae431041bd837a1802029c05315fd01162c080448767045421385b2863f0c7c58243b18c2a213204dc017013503c607885ec87572744400413d890e04f2150c5950541060610e81808737273c40e43378bea0cda19dc4a30a210cc62a08b0081630344058431b87e62bea074c3b101d10c0e007841684f3270c3b04263843a1ec212bc1bf131d06c6462889481db1fec3fc893e816b34dc1318aa5016a36bc11b8885036210cc07642358c5608d2124c885046d08d657b8236836335fc3e440bf919602fa0d1c1bd0c4103b66bf8d7b0a7903764e2842e817f1ac427940739b0a0fd403940bd85d6149205ac00b1afe18aa050c39b0d2501de580806190ee229a023cb0507460242012c60f1209005657f804710ca0054023863d004a2bec43281a1076615940ed84bd0aaa27e200ac4bf002a004431e81a313f1011e5808aff0c2a2a44023893109ee009457d85e510ca2a2c54a892907661eb453a8971035602742d680a10f5a16b415a809d035615d423d807708f60c0c0304077888a11342e485c30b621b5418d816d00ee0cc419d85db131a23fa050c0a10b0228ec20b8b3b143d028615a857508f6111422685c30b6228ec0b48a1f0b3a01dc4f1833a80c3056c2c0405395f611ec280804b033a067c4314051856a01da023c2211252009457d804708f60ecc57f805714d6018406980d10c2a02ac13f805300a101860128afb008e092402b8afe80a72bec05080610231011e54a821716021eb4107402b8056064a012cb010bca21945488a95125224c449783b3004a1f04583804680a32bfc43286810326013c02982ff00a2063a029c4770abd01460ce817d03e9011e02981970f5a24fc028893f0f5a0c142958b45148215d457f85eb0efa078401c888d13261be405f804680a31b1c4d0869900a1014e02989710fca197c110861508ee1fd410b8aff158a1b0c21684cf142202f42bc405388ca11dc3fa821710ee2bfc30a82210d8610b43138a970abe11442ca82f909ae1a6c01e8031068901461828221041e1d343a180930e4d011e1108522804b24a401285e5152a2c04498886515220ecc0238221125218540128a95160221943d685e515220ecc1e585c30c7a18e4319820f042e21dc57f8477089a00c423b844d15fe067c11086c30c2a1eb418281ab09ee15d40b48077066200f45328691031d011e1e587ad0b8616c431e8aa1041e085c43b8aff04421b0c30a81ab01f211dc54b804711b213dc2ba830b0d3602543488051016a) (ReplayFast.packedGroup 6 0x206474f8eab0c9a19c41658f571f0a211442e82e710021edc3a680870ffa1fc411181dd096227541778e371b5e068c69f858f0866221472689410a9234843f78d8501b636343b08a61097e092422288191f0a296464d899b07aa2734190408787ca0ebc76485491e5e3a7c74580910fba363475587610459001e3d787fd0dfa1ebc42287fb0ff21ff4111821700b6001c24b8a75147e100c4e886b1010e03d438c82dc81eb27540ee8b04810f001c02d82170f5e088c3f887f90ff6125c53a860b148615d451f89d508061ac4422848b15f604ec42e847f018620840e5846b025e021c185834b05ca2002064cb0511ba1164177838f0e79021e0bb8944800f1ebc42287fb0ff2085c02d80f5000e0d6c0d882dd02761a4c3a68afb08fe032404340078f5e03d43fe8223160a04a43d780f50ff21fec49f8a43000e2954422821700b6051c3a68032828f2bec23f85970a1223b401582ff0b0104a62ac89d503b9021e094823c80672c141d188dd11be0f7c15f8087006503d600387af0ffa1fc442287fb0446085c42e805b01ea26f42018097032e04ec2b9850902de1bb4568874d007e072c24f879b068e1aec172818f13621b3c1aa807f044a05dc31440f58a921ebc6d78865034634dc69f858f0fe210cc44282490312393471b89411032001c1008f2f1eae1ff47c28d85108a088c42e80f51a461fbc06d8d8d0fc2298425f81750a8a19240a387b70e9a3b242348e891d263ab44bf8ec1170a22c417e8297079e197c4f683d508ee326c431870b0a1206d20a3c00701ea1ebc3f88175108a085c02d8261028e063451f81431266000440041b5819a0c3a0bac7af108a217458281750e9a11a20bac50915f611fc04e80e7000224cc0a18a3f05fe2aba07ac0070f5e21143fc821710ba016c2a8820702ea2b6c4ee8a570f562b0c0c6814312660c444568899140a05bc50388730eb61d5c07a897482eb1bb43d788450ff2088c10b885d00b615cc28481750ae61ebc422821710ba016c22c84690cfe0bbc2f4874d036a22dc255875d15f505d60b7887b10e61d343cd803f05e60b9407a816b125a0c440cb81430276063c51f81cb093e03342cb86bb00fe05d411242078fe21ff44228223042e016c58283a308b2025c56d89dd0b2e050c112893302fa00044dc8afb0e9a11a20bac177061503d64bb897b01e905be284857310ba2bec04e8ad101ce12bc17284f904de22dc53e8b25069e064c0bb822481cf2bec2c08631031d025e58284590746025c1ef857308d21a3c4fb805d0a79001e00383af0871001e57e87af0ff61fe42a387af0fe2085c02d8007028628fc2168b2e800f1ebc3f88007160a2bf42a887fd108a1fe4111821700b624cc18888ad02de21ec439874d0eb61d5c194897f075e185423b88630876052452d82c902d60bcc073899a82df1ebc49980010fe2085c02d8800828f217457d847f028e096c0b780c30395051e376885d0b4a051c064839482d72c1437685a70a9a267437d41498aca1bd207ac2c90df61c1c3e1400795fa1ebc2a887f110ba016c1d18459000e22fc44e878f15b6277452b825d1266010c0c6817b02ea0dfc35e816b0a06096c3a6875b0eae081c17780f50652228a07ac6bb00d60c2a003cafd0f5e154442287f110ba0bbc07a8007032e050c09d8a3f07c206340a4874d03961cfc278414995f6052425784b110da2232003c2ef0f5e21143fc805b12660c44456800710f621cc3a6875b0eae0ca44cd873f09e1001e00087af0ffa17a4177845907461fc44228223042e217402d8afb08fe0a7c319834315f6000402d8575126e114425a818d06ca096c4dc8007096222d21a1c8b7095612c44dc40f585de11643d783a315fa211442e87b101261fb474587af1b5e2bf469b88651a421fbc3f88d85034634fc2c787fd074602446c6876114c23a4c22c87b1012615247268433110a38dc4a087dd05de09240c488191f0a211442e88910e9a0c841a180f513052246000821700b620023f6c933032e050c52183e108fa122c02e80f5111a14f44c14207835e081c3f643298aea114419482c912ea2b1c1b38b1506ee224245bcafb08fe2bc409780c9133522d62ed85d28a7b1d3431843219e363cbc7ab857508a212d47648adf129620ca14fc3a3130212c4190414982920a7c12d816d162d0fc61f88b048a271c5c38a84b687e311641f843df960a17a42b982ef08b20f7c035808d061614f401e834c8a1b144c2868224914f237c41048a194ea298a44ac8c11311212e2e685008b83143c4814557837e16b227eca55096e2902015cafb0b2e07b453d836502ee00aa1d4c47f0aad08461d489b881831164177806b07be239c4258a5e812f11645c283df0f6201ac177857309162c3452f82110b8216dc44680c10092025c0c9409189fa024464d44698746116417785e916722b4c33f43c595b20f144568a21143206140f6406b85de17a40354087960a11a404387b08b7720bc3be41498292051425a85bb0aea2cb2437ce3f0a211d7625785090eba28dc436c5810c6117d653a85f489fb036c27e83f28ccb1ac433244b58292051425a43ab924e0eaa1f8cb0505de17a41ef806b07e11da606d87688e8b036c5554147828e1d12432ccb10eba32ba431c44d072a2166230857e807f00fc4b1485194ea182a3a3ce4d1c82))))) (q (q (q (ReplayFast.packedGroup 6 0xc1c3ee8f2f059629840a285f90bfa3484657854f079905d657d8219128d041652e8a43118a231c575895b037e1712030c00310b61fc403086530b8902d632984f0812f2b243e34003800602d4582818d15f9000e13080b5160a185457e8097016a2c141f28e9f1d1636bc69187df19360ae41148061086622141248afd040234dc2fc8145097a0f443238d8504c202d4582839d0c2a0afc3db871110ba326c57e8d231f0a17a41738003020a04940cc8aa10ff224fc0648a42820b2c1417385091d9234dc1f28e8b04023d5c74f817505ee3934417877d1d563b0445882fd020a128c136851f02f5041679786550efe3d3c79d81a305ee1e541ea8caf09e2041448a41a3923a0b520bacec91a6e0e7430a82bf07ca080474f8f1b111607c44588ec11d56144472082f90345025e27884590ae6025c02e8b0d04560ef2001c711000605d20f8cf1b04b6164c0f882ba845302d45828afd073a2bec24182290d160b0c02b894702fa06740fa40b588ee0ebc05a8615069e01841108062825311dc14982df0abe0dd409440b595fa02d40dac70b0a1206d205ac0b504b90ca674f832884eb117c319844e84bb0d3c030871110ba2bf41e6817715fa14241a7861504ba2bf40b281f90ae6142430a859f006e0c3c054827484bb067c4958a0304ba0c3a1e6c5730dda1c4442e830b070e0bac0c9803d0dc61a6423187770afd07560ea88f307f21b8a05acafd016a1c2c13083b684df136c26685d6836b0ebc0da8866816b0f346c28daf1d920d3c69187df15fa08041308f851eae326c375885d0e221edc37689a105721ad44c286ef1a6e02d421983e30bf222142848145097a24ac48d8aeb0ea21fec00088c5195e228427e83d51c9a3c6c41784771d3e1d1c1378f2e879b01841a743b7875e24e45a7435583fa0d521c7c49504d9018e05180630d990dfe3d286ba86ab1064267434f95fa251c2844343938e116a194c67105fe3aaa190ce9f0c96191c75583e51d1221ba17fc4bf0b46140215dc5e90b260c1c30884a3057612544c54173833a05ca17cc57308b217a417382ef0a0a26e2178c9bd085d0bb642d82710b5a001c3fc87fb092e17d4423840285330ebc14c42dd95f602ac23d8566814f034405342db946a14d4408429988c20a62165ce9f1d56192c4458e890fe62c12164c4050bad0afe0518415105905ee23b8593060e05ea0c6c70b05ce1424115818c853f0c2c34c819285270be450d426f860e164c1b083b714f109863fe885d123616b457d81bf157e2c7c5828afb08f602ac16186150ef60ebc05c8ab484bb02a420841238eee048a12dcf2f154d093e42a87be849729fc3dc8418847b366c1448d98845b23f415c4207960a3a2c1f28958834732bc1ea418d8d9e177a0c5c4a3124616242ae83cc82f707c420441759e863d140ba83e282b32bec23d815882eb28cc51a86e68293052457d416f95f611fc161802a82d7120474940c991be03220accafb05861cba0a4c2c31001051e04e8142828b36143b4413b915e29d451081590495036e1f9879101b500ee1ba803a81eb04ec07a41438a120a4c0c740f7843226e207ac145049d03060608b04812f0e742578838800f001c3d787fd044618f44bf40878c7a0bb203ec975007f062c50440339b1a1d82003c7af0ffa088c00383af0851001e3d787f1007e1fe43fd893f1486297457e8509108a001c1d7822300b611dc048874d00662684349857f02761c2c49980010d9e063c03e80f7089900ce3fc87fb127e290c52e8afd14aa00ca01fc7af0ff61fe404381470f5e021c00387fd075e1fc430a88450446085c42e805b08ee024454b88f10e9a03d43768097007e218c15083af0c2a173c319843b0285025e3f887fd054226f41d7861504462bf452b8adb0aca2cbc4a580970b9d03d63d787f1000e085c11183af0c2a11dc54b8087137a016c4788b0501ea2bf40ba4147892e214207ac2a1137a185452b8adb0aca2cbc4a588e5012f0dc41b9830b0c66137a043c7af0fe21ff40038615108a1fec3fc8223042e217402d8087075e025c24b8a7501ea28fa04bc7af0ffa088c3f88615145e18e431983af108a085c42e805b012e11dc04886ed14d62a5c3a6803f028611ac42c41438ae61b8c1a2819302530dc41b984de810f1ebc3f887fd000e185442287fb0ff2088c10b885d00b60ebc04380f50be9021e00387af0ffa0ebc69b88651a421fbc57e8f1b0fe2068c69f858f1b5e092421988851c6e111479786151d3e3d5c7c28d850446085c02d8e4d0a9211dc4a08a6b152e206410680db1b1a1d8453084bf1d56193433882cb010e2c147448e931d4e04a40438e89160a38dc3d78daf10ca068c69b8d3f0b1e1fc421988851c9a25042a48d210fde2bf46c28007042e088c3fe83af0c2a11dc54b805b14d6083406d8d8d0ec2298425f8249088a206478d8f2f1eae3e143fd81431266100c764800102f605c42a882db029220044798a5b10f621cc2b0816a8253290c5288a5b012221ec439849d1d7a0bc414b8ec9079d03d64ea840303ba04ec3588b0515f61c64055854f08f61cdc0e5409195f614c44a340879e3638dc3d78daf10ca068c69b8d3f0b1e1fc421988851c9a25042a48d210fde2bf46c28007042e088c3fe83af0c2a11dc54b805b14d6083406d8d8d0ec2298425f8249088a) (q (ReplayFast.packedGroup 6 0x1bc42c0407980922bfc57d805708fe2b344e7807900320dd42af83650b2e027a03cc04915fe2bec02b847f058601e204ac57302d211fc1618057012a07e4141817708ea24242d080e1157607b41598a3114420c244ff83690b2a1e9204ac193012a1e3204fc30907f61b62037cafb0162101c22c8afb08fe2bf4037811707462b9a037c45915f611fc57f82c300ae07343f3809f076e023c069811902c201bc0e241cd95fe2bec02b89cf08fe02c40b98049058601e20e2c30d03d505ce1ba872511cd045e111843681632bec058847f15fe045c207809d1119045e57e842b11760e8a04ac30b032602ec16f407994d61b0c0c9404996021eb457f8409160205a457d80570bd60c0c2418079033e049411382c30942012412840798bd615cc403816915f6015c03c82170b5e1b140e681c703b200dc113884911a202541b182eb017613a203cc807086e05cc28389cf159e045c00a81690ae619e42f58afb00ae02741138078822f2c1420785c315510126024804d022d01e620a83ef01da01e401382eb06461a041b486d703e905ce2838afb139e15cc403816900ae120c0b98b5d086e1564250832f038905ce57d82c315f6120c18185eb0ae6201c0b48057013a0a4c2f98437044e063c33c841502e6064a197c597065e0d9220cc47f09d91056262884f02310ffe0b38b50854b0ffc15243ef8b2e01e2152c3fd07de0b7c152830a82cf059c2a584e688232cbc2fb82de80f301e4185836488132bf458088070f5a10da203c57305de02c45868992879b14d41e6429781960a5a1f9c455117a241455d43ed91e60f8c42482b50d3d073615a885f039906361ba818c87cf116404443e1826624121e7c47108910ef61c289ec868f2c8427581330929063601e818c857f326c2cd423d9ae21cd4210823d0b6506d62b981690dfa3cbc11085eb1e360d1c38788b1057e257c79186590fb60a2c75382951d26097474484cb081e0bbc7a783bd09c63d1447384fa80b311942f5845905de2c3452f8a4f053a01640da40f787c603dc17a86e9133a1d021e6c2830b410f1e4f4854c878b0a7452f43bd9e8623cc26383b7850a27921d2c805092d0b2e79282ca8487090c5824089960a0e9404443ad88ee1132101c7a50122080a125c59311661b020ffc47d09ed07ee0fe81f903fe07ec125417982f2147c28b439f8cd620dc4af8f4f099619243ed888b1e460b5479b83c6871722643d3438990ea16f2176c2ed05710dee7ab84ca85230a440484379871601c21a7c5e912ad0d1e25f82ff0a722222174c38911e60ba215fcf1b057d0b9e334871b05cd0c9e2b9832685f3085c2c642e78caa20dc53b42bf857e1d4c265825d05ce0a52176c791168d075612e8294837b06f43c881d485d319543ee828b0e1e0a54382825c85cf0f9c16ec659058e0e9c79742db9e460afa16ac2d50cad0b2e16a8f3c858f20ec32b42bf90763cf215dcead1d850a8e755864a85333aac761400b801618b214bc00b0c550a2e7c2865c84c33e1430f425d9f0a1862018c45f0061096e4e383c482df29d40b7424f88061a22118c7f1049d08b600782dc84570eb4582406b80d62c12114c87911c5086e40e8afe839f185c582410786f60de204dc10716010036006809a81c715ac07141b5843e0e7a0c0c047084d01862538180808f0ae41f940418006011c10d881f045618f43198b850c72185423b8041008e086c115863d0006207c0308afd0e160eda020c461036a1ffc57e80cd019e06fc294822100820c3c446892b02fa174c10b89fb0822177413d83fd01220b7a020c1cf0ff212e453a88af04522744020422b808e000c40f8615044228ba020c4b9092e26cc3f2866500821b1c486406194ba0182114c1cf0ff217d20a2c8770e22051210dc29915f507c631c844e83ab0a8c33a41cf90b6246a030c85b00c1068e04882d2805729d457d82c308fe015c01541a187a219220c6c5730df105ee000893281db2bf42b9834701d905163578771169504a622c82e8820b18e430782c681ef2b943c1878081db254c0c940db9e5e3a7c1f68667079e3c8c79b875309960f9c1578a87090a3d2c3378f431e8a0b6c33640b585861802001c0ed0ffa21740018b050732116429685ac800703b43fe885d1236000c05a87ac8007000c2ae8afb08f60ebc0768ab30ffa2bf40d081690cf202ac06d80f7037e1c5c38a8a13043618ec31a879d0c2a1fac20384f50832064c0e782310a9d03de076885d0ffa16b205ac3af0169036e3bd80ec80670f2c69f822d0bfa036c01940ed80060ebc2548b4e816b000c254863d0da210da001c26100060ebc43380cf076d0246145830a80c3246c0768a42800734dc03081750e2211dc30a8003044224ac10b809114ae26f417885650c4d0246001826100c205d4388892b042e18541d784770442018c6d78c9b079634fc1168249086622140828e37088a09d42a487b705423b247c28f571e3604a478d8daf19360f2c69f822d00c2092421988850006041471b84450a92361413083af1d92185442d8f851eae3a7c1f282bf016a13c422c82e70bd2088c0df82ed01ee226c0488e4d052632bc79787b7128208342fe8819028a191c71f8a6111160ca4458883b052e3cec1e7865b07da1dfc4f68f4f07aa07546904129960a3a2417683d11c9a0a4c0948941041a) (ReplayFast.packedGroup 6 0x2c843e7829d08aa00f435d409b95fa066c2528573024a1a6c0c982eb1055021657f81eb0062014458087110136062a037cc9b195e0afc2bc406187ea36146b88c9b195e105c3b1822880bb0fd46c28d71082e1d8c08d405195fe07d41258b0103d61c44018805d03b20c0c1d7857b0136018402885c3147a0bac30a8509044217ac58087110ae605a423b81c100de006434d803d0dc60494342829f08d610ec05482b50eee021206dc615044225141d88887030a272c50e4085810a1232028c03103d62bfc0fa824b16021c442bd8f1b00ba3b2464d83cb1ae2032c0398daf110a076471b82970c6e11141fa8d8500a235e46c689211c7e121c31f809b00c20c844458d231eae142418182011e5e1edc0168caf059e1e24285811b065222c44af865904d2036c74488e480c3185411080150e2215cc0b48a75139e22bc566824d02760b5c1ec818500c21ae440484e905d614ec0c9803d16361a1446583910609026e4e7843f013617d2125c1eb00622bf405f8a75139e15ec51f88c916021c4442f83910b5908ae388885f141908a62e68548843714cc27441f58cc207aa02ec1d9006207d410d8b0508b20174223421b960a0e644e786e503d907d64e786e483db2c1422c82ef0bfe2b520f5c1eb15f607b41d783030b8612c40ed41ed83d62bfc57d8303013a098c073418b8c7a062c19d41eb95fa2c04018857b139e026c2fa843f0f59078e57d847b05ca0bac2c080450a85076601888c1163215ea0e2cb0505de0f9a0d3c1b71179069638888770d6d05ce40685ac822f29d44db822881df2bec16180ab045a09fc3284089845a2232030c16903f20f32018c0310dfa11dc57f803101de2c0408b80610e2215cc0b48173043e069c0448351034a17aa0d3c59306d60ce418089aa82e72bfc01880ef022e05cc0cd879f030606720d2c59306c2092c02a86db09c9067630d86b882e7021c58041178f822bea077caff0062164c57e8b010f8211dc57d86610e2226a408b82170c36189a058c01700321e7a044c5ed043501860ce8060810f21dc077405199360f2c69b82ec809335c46908181038900c60248aff0bd602c40b48573060602240b98b010e22021c23281a5044214240188173034a02c411081690bd6058457f8051034d00c623b8293075e1854150843903f600c44d081d9009e0dd4597855883b3209c24480a9120e04943224031806201be031882701520494037818e834f0884232857302d211dc1498615054200c430a82210bd62ad42448b590d9a1ae415240318dc619e44a581e3006101460448aff0162012458087111d9206c42a285491c9a326c1e58d71019605cc69182b91b5e08d43218729110a06941fa8d791b0a3634490882f1032142411080871eae0c0c10081690bd61edc7978f1b075e10e469b85f90f121e5425f8649111601441498221010e15642cb81cd12961e5c244869080a325ac028865505160a5412e84cb1e9e257c458871b1d263a5474489430f9232ba0d2c17315fe012405881a516021c4407082930912128441441a5960221dc3888223041d046634f86ef056a04620b9caff016201240b98b010e22217c0768271042e1c4442f862305260ebc21681cd156a10e459981fd007a1b8c2b2807108d61f543bb83c082e7022457f80490d4229745808711034e217c07689510c4609c4521893f042e274c2b281cc81132bfc02480b1160a0e740448b05073a2c0438885eb02d2069442f80ed0c4609c410b817281132c142b985eb08b20224115818d033e00dc3a440b183da15247268c9b079635c40658d2105721ca46d7888503d60124580871115fa2bfc0d380b11c6e250407683f51af236146c6892114c212fc11a86431032076469b85f910be09c4439887b042e188c7ab8a0d1e5e3c6c361861503ea0e740b941f59d123a4c3198639170a0a4c0e6843909ae160c2b285511616296c3c4886b01ee1a944f682e683db2bfc0248afd03d62c0442f8711034e09c410b81d90c7218cc4e7855101da188c2dc84750ce6171c2a48e4d19360f2c6b880cb1a420ae43948daf110a02c471b894107ea35e46c28d8d1242298425f82350c862064439887b1a6e3d5c50687b71e5e3c6c23b8293039a10b40b982df09ae165c2c1872d1d120c245858a5b1d261b6443580f70e3632bc764839e83d7076457e804915fe2c1431e8b8516021c4442f862310c209c410b817388ee0a4c0e686c30c2a10e426b8597166615640b941d995fa01240ec8b010e22217c311897e83b32bfc57e804916021c44355885f0c46276c4e783af08ee073421683330ce609d42278b330b0611544b98410839b185437a41c587ea24820e0c221002e00742618a7e81632c0457e80b1086d05d62c181c082c30a0455d4157960a0e642ff89c10d96064a08cc0930e4d01464d08aff1e860fb426088b90d6a010c028404995fe171402485eb15f60ebc06880d3111a25aa076c85f10c1038601e84a10d0902c657e885f065a26843508a5d02ae110c04a4089960a0f7c17784590112223204ac93f148501e6518892480df00dc076404995fe01240ba8afb08fe273c57f80490586015c56685eb044201bc0b48415012a00641ba855f06ca165c04f406f96022bf442f806f160a17ac57d847f15fe0b0c02b80790fce04bc20a81bf0396058404d843f0d2e))) (q (ReplayFast.packedGroup 6 0x26f43af40d59d3e0f9438740c599362bec65787b7082d01be69b8aff15f61edc03740498e76080402440bb9d3e081a054cafd0f420cb2023c0471b19026e051838e8113348c1344085926a225a040c85d0e2e1c4c003827080f7272452040799d3e0f940e8406391821892030cafb14c62bfc119816e80bb155c0bd858080b311dc30a806315ba015c2a782550f8a24544dc80d50ab6160c4824051907e2c02022c8c7148100de3348b1080630f9438d402d81ae0f6c4ca83d680532c1400a81ce802f005c044402384422bfc0288023006200a403c8b850c7218f47ab804514ea2bf46d784650f6e0c0c2b98d230bd6326c30a896b08723b2401b803100522bfc02880231602011437e8a7500f218f45c28639005a17ac4b58ec9087218547ab8d711936348c15c8d790796032c394852b052e0b4457e8daf07ea36146c68921097a3cbc28487110f6e0c0c2b981691e36151404081250ab202a471b80590d9a38fc74482850512121c31f85110d5a1924479888b0caa0a2c14a825d09963d3c4af88b10e363a4c02e8caf00f603a403089150126049a030c2c3128a2ad40c280611249020630a8639170a2bf4232857302d217ac34d808116b21ae404280a90d9a12241758ab709d2149c05d890508de1032040c61508ca15cc0b485eb156a0bac55b833700c213a44928527018a06141f983150102223201bc037024a156405486cd05060a7404d803d0d0a0d1411c843b0425026e78d8d71057235e41e580cb0e5214ac1fa8d851b1a248471b829705a212f471f84870c7e0c844458e9f0c2a1bdc4da8caf00ba06d201bc6150c722e1457e857302d21a6c01b80a90d9a209c143844108de084c11c8968806f185457e85730d36022431c8b8508ca05a42f5888d010a00dc3618ab50b3e0bac55b833709d223ac05d846f12a9022600f86b916b22842042cafd0ae6223401b859f03ae1a043aa82eb08761a8c2744081806e0d3203cc05112fd0186175821a808b2bfc018802300522c043888afd10ee29d4070804500c218f410788f910060e92030c711094201e2022c05112fd00b657e8465060615cc0e2808907e20494536402980462bf457f8afb00c22bec0118afd06062bfc014809d005a020425885b70b020114077408180a217ac30a85d6805b014457d83af005901e60b485eb10920ffc51e402995fe008c57d8afd060615cc0b485eb08ca02740428b850c7200a4251815b0a3a139c0c7858101020c9c340803d00961a141558519068e0de2014caff00462bec0188afd02d20274042863d170a0c0c2b98a7501361424161818f0b0202040528325062a10e40f18029030a01e4274409b94ea2bf4580809d01121bcc04d89d508a6125c51f409b95b229d44578afd02d217ac51e82f305d60eac40d871701c212840b388e0811315cc58281c505de264a042c05115f60ebc01640238442008a030c09d044d00be580871101d9008e02885eb0046128c30885d68047026c5c2843919360f2c6b8829700a2026c31e803115fe29d458083571c6e36bc1cb80cb010a01cc442844507ea361408d8d3705da35e46c689211c7e121c31f885f0e2209c443d8873004608ac3db8f570c722e1479785eb1e3615440448ec901ee018408d803100461514580885f00a2026c57f871104e221cc43d822b0c7a022407b8a751d921b9464d83cb1ae20a5c1ab8e371b5e0e5c065808500e6221422283f51b0a34dc1768d791b1a248471f84870c7e085c3db8f570c6618e45c28f2f0bd63c6c4b58121095e12c410b8a750ea225143e2847b0b02072c140828705120a741ca815d00861ab42098883117a036c1758093156a03a4105888d03be00ba090c06f12ba142c11482ff0c92222c32a828b052a09742658f4f12be22c438d8e931d120bbc22c834b0859018674f832112d6127444584b1095e1954145829504ba132c7a7895f11621c3c194886f1d1201643e48d2100c1046e028809b15fe02145c28121087200c4028809b0c7a2bfc53a86e506ae02143198639170a046a090cafb0bd618544b586f7095e012c0a4411b95f60b0c2f586c3128a1f1410c80ab12d606141428281050e0a7411684af124a22340f181490b0200a41a581d303ce28c40d3409b80a225fa044ca5b09ed0216011805115fe2c0442f803114ea3cbc2f58f1b19360f2c6b882970196021431e8b851eae0d5c6d780ed1c6e0e5c7648711037e1c5c38a8afb080634dc2a884f70bea0bb452d820910061fdc6bc87291d3e1fd417c816d0fa61f2c3e888850a5a11ec58f887110f234846a5844508d6214c744849d0bf216741e88e3f0c8e121c44582e90dd207bc090408580a22c042f58031010a1c4443b80bf10fe0ebc4648640810b2bec1d7802d8bd6174425884af0059008e0288aff1602217c0188a75160a0e8c1e4808506ae008c044871104e2085c21c809a8113014457f8b01010a2c140e2808881372c141d1845900d61b9447381ed0fc6064c2db847481132bec0ee82190111008e58283c9074611640e285eb048627dc454802303fd021658280ed0e2206fc58f8afa80a307ac57f8051010a2bf40ec857316021c4425281830c36026c0438b008137046c11184ad043e067c01b809b038e028c35382668237186c0c1819d04d6026c054828d04ee0b1457e819b0ae605a42f584a308ca) (q (ReplayFast.packedGroup 6 0x1fc442e80010356047c3fb831905f21f9c013805708fe0824229859305f6143c28681791349009e0138bcb0055009e57d80570b821f9c0b68b05004e0b940a140278ae613a40138365044a020c1854001960201840df8b05000e01dc57d847f00062bfc02b809d0de60644000814280c32c0442e8861000d00ce03b8afb160a1bcc3768499025a0c440c880f1000226744d1847f00ae0e540df80d10b0216d4092821710e221e40bf825a800f2c0458280610e2e001c57f81e301cd002e02b847f042e18cc31c86ed10ba15cc05282e5070e260c3a8812f014616ac046400796022174030871704e2085c5018c9b0796002c6d78b050dd638dc1cb85490006207c2a28e891d922bec65787b7001221cc0748aff1a6e10cc4428033088a21bc0d0809b1e36222c0778e8900062c142a28c9b0796002c6d78b0100c21bac71b8397195e2bec3db80e9086622142228717021234dc57f803310de0684764809b1e36222c5c2885d04e2001c4398009042e280c2a4881f0ae603e4231899d134603cc05840f99d12000c582854519362c043758e370f6e217438b810f1406065c2a4881f0dda03f436983e3024503be57e80ef017e26744d180b185ea393439c8a810e3622c416381ed052a09740fc847712be02c4797409b80c22c0442e871704e22bec57f8003160a1bac0038217140603dc04d857308c61b8c07986150526284204dcb050006026c5e5810081e703cc07c8a75115e125c4d981c282470f2c005839701d210cc442844510de06844458d3715fe076c33e8a810e3622c416381ed052a09740fc895f1e5e1f344b28687048a184a087c695141504265808b050006207c110897e82032c145618b010e2e1bb44108393027e27c4521409b96021c5c58286ed1042123c09f8a4280c32c0404d81090e2206fc57f805702b100ae318805708fe2c141ca89d302021bb42b9809d0056051c030888d148e0b841728a7d032605942f8839313e20c0a084c10f02122c8a087c09b1602043c38881bf15fe015c0ac410f960a2c0404d810f00022bfc073c05708fe086448a81490b021ddc1ca857e814b015c161847f0a1202742c0818f01ce0e5405281230afd043e4998a9a81672bf44e88ac30116295c3d5838a801736141fa800a813715240018b01160a207c2a286ed1d1236bc764885d19360f2c57d8caf0f6e1c4425c80e9080610cc124888515fe34dc01984bd04520d6c71b886f034208b4726873915021c6c45882fd02a636bc64d83cb195e2bec3db80e9086622147448b010e22043c57f8d370066000c58284b910ba08a41ad8e3710de15142a48403062206441168e4d0e722a0438d8249097a068476488b105fa2e140048d85103e1bb456180b31132118c4d1838112fa062c7648afd1a46080437183d513da19a43ed81ff1e5e128c04d873282a73c6c10387db0cd227b423b81db044208ac138821701623cbc4af82dd03da0a5412e81f910660f8c1ba83f90d5a054c59a40b18306128c0588521071d076e6c281da845b000c58084b914ea125c51f42298ff2246a0edcafd1a4608041ea40339b0a00ca0c5ca570f5611cc5024187875e2cda087cb01160a000c40f822112fd03c624c818b032102ce3888b050dda2174561818b0c1a061a001cb0100062bfa03ac0ab016601d40ed408d8616028c2db808c81470c2c0bb829104f501a664d83cb01d210cc44284350492111474582ef1b0a1ce4540820f00d203c4018888b021e22c441982071616150401b40699d1617a407888f301460e7430a80690d99089e30a896d0db1086e22c88a283ff07fc10d416b8cfa05aa10dcf1b040d078e25783b5164d074e0e9891103c5081e16d82dd03da081c14a42139e5e084a0c3c18713dd081e12e81f9040e0e9c797873081e3212c540820f006203c2094c29d08b22d3444a85750252086a10fc9d5044209c427b853f056a29542fd884100d9086e244829d12f1084e0fa820703d60abc0f784671e95083e1f281a084172bec58088770b220e34359805081e3222c45880f083ab2bfc69b81d483ff285c32c81ed052a097423381f883ab08041c240f192be0b1c0ff81f903a9031e2c987790a6e031a075c0f101d6390411d4203803a05dc101400f801e004c4f942079ea20dea0ffcf4f04c107e67a7837a83eb3c9479b41ef9eae2a220f6cf57051507ae7ab84fe83cf206415141e389e60a8a0efc3d10545076640c864683af206432441d389e619220e8c4810a01073e2408e94838f173474a41c5856a16b20e0c45f07e506f60fc835481c3038457e41a788c228e2024c1a7009102060408b00836b21f412740ed81da2c02043c087160106960d28afa82e705cc580401f84622c02006c01f0019069e074824082cf2c043798166833f11fc55440a7813a029c0c7419d91b6235c39e417b960203b4289842e82cf2c044d988770dfe1c4441f827101f21ac43f2872b0ed904b657e8b05025a2bcc0bd869d124e059a0c5cb05158622aa0bdc7f1160a1bb442f8ac30f5620540968a570de61c7444e876b096e0644381831707d2227c1c988170e4616d20b7c015138a2ab44184167960a0c5c56188c3092216a20aeca7d032504ee4d088a6824f0b0c4ed8afa82431e4c18f411b88aa0f3a07bcafd10d22272077c6970db903a60de8afe81b71ecc56c8a2b14ea) (ReplayFast.packedGroup 6 0x2bfc01189bd0442000c02182c3002e18cc31c802b00022bfc01189bd115e29d411086150daa251411386d9030a259c49289e7078d00ae30a86f5008e165c026401795fe010c00b802a809b179457e404780ae0b0c11086150f8a0a4c36186f509ae160c1f080828057041423f80570586088430a83af0f8a175401582750502275c3d2858306d9010e00b8b05000615147648c9b079600046b880cb00e60a5c71b86371d120fd46c28afb195e1edc0748701122e11142a4803f10de06846d780431b5e3a2464d83cb000235c40658073052e18dc1fa8d8515f61edc65780e90e02245c2228b050a8a00fc43781a11d92008c4de842f15fa348c062895d02d61c6c45882fd003a1f6c13486688087393439c8a810e3622c417e801d0fb619a44f6806f12b900fe6b88c9b15f61edc65780e90e020fd46d78920807b3a9c17e80338fb6007200bcb05000600040118b01007a38dc4de8aff159a00cc23f82c30442185436186f5002e165c04f855e807b1fa4407880d12e100ce5828afb001639342a48c9b079600046b880cb00e60a5c31b83f51b0a1edc65780e90e02245c222854504423b247448aff0046119c30a8477002e36bc490886f03420a4c39c820d15021c6c45882fd00662bf469180c512ba285433487db05aa34dc10282cb03f207ac14a81ef1e9607d4797819b0f3d00ce57f8001004626f452b81270e5a1bd2005c00100461fa4407880d12e1000e000822115fe008c4de8615075e005c00182c30dee210c05a87c5128a153c3c3804b030a0c2400f8a75001600040118b05155a00544de8a75143a204c2a689e11699002e50e8a2d005618cc31c85e5053a2bf401e81fd00e204cc48285830ada253a001ce9f1d92326c1e580011ae2032c03982971c6e18dc74483f51b0a008c4de8afb195e1edc0748701122e11140058d3700de0afc560886f03be15246d7895d02d63a9c14c88b105fa00740018acb085e199c0448afc805701d4189401f88f60ebc11082a104ea016200ec1ff1e5e1bf2005c00115fe088430a83af16023a2401189bd001616c42e186330c7236bc23b802b003d002e30a8b01000208847448aff004626f423b801f1d3e38dc00083f519360f2c6b880cb00e636146578afb0f6e03a4380891700de2b044378daf12ba05ac7538299052e18dc22281df1d9222c417e83af08ee09d40c38aff0542088430a8017004606f400786671596002c3368eb31d6a10942b981690bd61c840b081c109921e9400e402b88ee3a7c71b800107ea326c1e58d71019601cc6c28caf15f61edc0748701122e01bc560886f12ba05ac7538299052e18dc22281df1d9222c417e8aff002e008c00781bd0cce2b2c013866d1d663ad4212857302d2058415e87a50b06038c0db89b509b229f2013c0010046119c16a847715fe0b2c0fc81eb052a07bc7a581f51e5e066c18380c704d9007e57e8a57024e03743968626803b160c0db400f9c6e09a44f680dd1a45002e23382d505960cec10940039c9a3a7c71b83f51b0a24841668e9f0fb62b2c11e8a8280030004001807715f6002c0df83a88017000c580885d10c1000e580800100061c4457d81bf163d000e00083a315fe17a4580800b15fa003c00183a901a60344446885d14060cc40ee400f9602020400f809a80072bec3db8c9b001634846c28caf008e2bf46d7876107960ae42198885004e000c05f8032800739344178b010a9234dc0008331074621745018b1d1e5e18cc31c8aff1d9238dc007803f1602000457f800b15fa2bec42e8a030662000c05f81dd003a275401588e680072bec0058afd00062c040008aff086e1fec3fc892b05de256c0198403062222b42a8804308a2252c00e40438dda21cc10d899b07061dd43a7874b1292268c03e403f8e723c6c4258068805711444a5401d95fe24ac10b82931569003e42e8afd14060cc417783a308b203dc3d58a570e3a256c57c804309ba135413783490d7618241ba8203032606b4059806a80172c040138aff00020e8c22c800310ba142400e83a91372002c040805c801712bc1d1885d1256280c005885d00560e8c00782ef08b215cc1a5835306e612bc341867f08d2015c23f82c3031a17a43198639140600fc2e9812f0c12176c55880b7012229a41698177036607da005c00b07bd00760008aff0bd22c041d1801d0102007c04d401d96020004013809515fe11640c685090ae60bbc586834b0bd20bbc319863908b221744958a03042e023400e84f1061e01342b1409b909a2c8a04acaff012a02041a18b22812b2c04001802715f62bfc00086330c7200fe22c867f00860bbc2b9834b06ee217423487710eee1dcc3ba876f0bf600241d1892b1406085c04d86a9137a2b0c4108991129a25244d187a9140a29343e3803f0129026e03580c101461a040f986090bb606cc0d14095907a18ba019cb0110ba00cc4e88b2281070dd401e8a6e80c3295404a403394ea16b42b88a3e80571ff43d685ac804f2394000401f90ba04ec06440078022034437040019602001c000871710ba2182000cb010006001c57f807715f62c1437987f10dda21742018061037e000457e811f111e0c4423f8057072a163400f85e30aa221e41fe8b3f148e28fc52d817102a900065808061037e2c14003807715f611fc0018aff00ae027401986f30806)))) (q (q (ReplayFast.packedGroup 6 0x2bf457182df06120c1c01485971296064c047895705dd00de090818c80530004011800315b2276457d88770dfe1c442c58009137a005c47a8a29026e12cc01440338016007c22c818680631e7c5a4855e805b002c00f800115fa008c01882f7005900c60018afb0002008c2c88166803f00cc726803115fa2c142a48afb0a8a3a2464d87b7195e00046b88d230302000c1e580cb01d21ca401189bd052e3b241fb8997054e0b4425e882f0b76075c6d781d5003e2a0438d88b105fa07fc3ed866913da295402281b100a100ce57d80010006008c582859102cd00c6000802300062c140b78b00805b11642b988e702ad002e57d800b004f00bc001400b8016116423b8afd031a12ea00fcc9b1a4600046578afb0f6e0fdc0168afc8017002c57d802f0005002e64d8d2315fa3b240058e89160a152474f83cb000235c40658caf15f61edc0748729052e2c046d78885046e0fdc25e801f1c9a16ec0ef8aff004e1c3c45882fd03fe1f6c7538a81005b0754542402788ee000c0008023137a3acc75a8735102226d44cc830b0f3e157c089804f06122cbc59e401f99360f2c0008d71019632bc57d87b701d21ca46d78885052e08dc69183f7097a1c4457e8e9f0006008c57f80631c6e0754437816b03be3a9c15d88b105fa07fc007c7db01c226d2005c00100062c1400a8023155a0e6c58040038002008c0018a5715fe26f400582c3085e1764015400b95f60004011800314ae2bfc4de8b0110be0bc438885d90056085c138400395fe000457e802300160bdc0218aff0002008c00582f714aa26f400185651295000e00080230006326c1e58d71019601cc14b83f51b0a348c15c8701122e0b4457f8afd1602002c17b81890a9239346d78921105e03144ae8a851096003c6578afb0f6e080469b8663038e007c764803111621c4411085ef0c0a009c0d7849b0506058c15a8253012606744c287710ede07944c881d71d160bf401b801c804f0a4c0c9401f9d9200c44588e9f07ca079c01e400f80022bf4580802300162bec3888003074617bc1108a5508b226f4022800f010a2af41c8801f15fa000c22c818c803f00b404986df168a01ec13c830511aa234c0368a0f0e85003e764800315fe000457e8b010046002c17b8e4d07ea326c1e58d71019601cc6c28d2305721c0448b8daf124220bc2a480c512ba2a144258caf15f61edc1008d370cc6071c01888b10e220e8c2f78221052e0b440c484591d3e18541f2847703ce3a9c17e87db001e00540b4801f0032126c1418827056a094c0568173012619dc5a2401f800612ec0c6400b95fa002c57f8003003e11941d185ef0442116410c87c50772029c31c82e30789007e00080030bde2bf4110860515fe002c161819f003e16e423a401f8746116420c819f0616170c52f826315e9003e00e80030746116476480bb0c2a061c2e180268017000457e80031ae2361464d8d2305721c041fa80c5158238dc1e580cb00e6245c0058e8b10de2bec3db8caf052e0b442228ec9001e000c000800b15fe2bf411085ef08ca0e8c22c83dd030e0a842e1801e801f36bc4ae816b041e00c445882fd003a09a401b400b8016003c2a2800104422bf40018e3707ea326c1e58d71019601cc6c28d2305721c0448b80c5158210d457d87b7195e0a5c168844515fe080458084591d9218541e98daf12ba19f40e881d30a9200cc57d871100062bfc00080230a7e087c42085fb042e2ad2019ce4d13da073c01888b105fa00743ed8d370cd5002e580800f00160004001845915fa08842f7846515fe0a8414981870b86007a014c14f01ea072a00fc60505de15cc0b48341069613bc0b081930a5e1e92007c00115fa000c71b83f519360f2c6b880cb00e6361469182b90e02245c0628ac1086a2bec3db8caf052e0b442228ec91d3e0f94014800307ca185474f83a31c6e00041fa8c9b079635c406580731b0a348c15c8701122e0314560843515fe2bf45808afb0e221edc657829705a2111410084591d92008c00a8549030e36bc0ec8d370b86076c00780eb03a2073c06a80791d4e0bf43ed802705b2007c72640299b5e257433e81d103a6035445882fd003a1f6c7538269039d007e000846500060e8c580845900462c6c46588c907221a34182801f025211e40f8401f8bde088412c80d904fa035c0b68586802f29545234003800600040118b0105ee2bfc00b8057160a26844de801f08fe06c4014800115fe005c001802305ee010a014cafd0152057c42f86a10fae022c4a8815109c226442cb89ea802f000c5808b05002e00040118afd0152217c350895100c1005e57d8b01160a000c4d08001004626f400b885f0a361a8456d8603045615f42a88951127e29cc35487730eea1e8402640179d12000c000802316020bdc2a48e4d1b0a2bfc5828afb007e08046d78d71002e1e245428a8107ea326c1e580cb00e632bc3db80e90e02245c2dd829705a2062441781d3137a34dc7648a551a46198c33482bb11620bf4019805915fe0b1410b800108ca3b24001802305ee2c147448e9f08ee0ebc33381fb159600740148015012605a402381870ffe095c44940598aca00aa026cab90aa900ce52a89bd008a06c42a28abd0065011e19e833506560cfc3ac81a90391010e0828465008d00ae11081cc802f34dc15f40038002) (q (ReplayFast.packedGroup 6 0x245a7402980122202013c009051d008e004897e804300242eb401f80120d6200ec0090ba5003e31e83af06fa033c007400b8e160ac411085eb0a46001c2848ad1111a002a00cc31900fe063a004c0191602007c549880f101a17d4580801f101a203c54987fd0446007400c80010bd624f401085470076017c00485d91401008600c80010f7a2bfa00fc01900022c0457f87bd0f5a10da00ec019000200741588afc803b2c0400e8b01056a1eb40b9401d803a203c3d681c4803b00644b88b0100320ad400080c315f6246c549880f0c42201c40685bf042e2bfc00e803b003e002455a401f8032000458080c315f6246c40386210b7e2bfc10b8a930bb200aa00ec001127e0dba00cc0030c7a10f200bcafd10be166200ac21d1539003e31e867b0925002e170818e801315d452e80bc800b001400140078bd60782002c0411601000e57f80010c7a2c0411784a8800300040028aff0042006411080088003001c0008afb000a2c040138afd0e22000c11084a10935001e0038aff000a008400c822100130b0c30a80ab0d91001e0048aff00062bec58088770e222c14003800b08ee00140d780030002008c183823f05be016c1bb814f0eca04544c8400b9e5e00bc00f400980062bec0178549160a001c7268c9b15f61edc65780e9079600046b880cb160236bc11a86430e52221474f8aff000621dc3888023083e3a247648005161206bc57e8d23059e01242dd81df1a6e07540048a8508ba2a043b88ea7057622c417e800b1e5e07fc01689a104420462005c3af08ee0c1c308823f0802016c2c24007800a06bc0018001004611dc1d78b0115fe001c2c983070c22082c0018afb000a06bc003830715fe164c43b871100320004011840b080202b44dd88a514520ecc1bb88e90aa60db2003cafb0e22000c08b81a514ea000401189bd02561c7c4dd84b3032a23dc47d814d135e1c345248a27026e1f1c0e5814b071100160028003000e002c22c83a301da11fc573400b800a11fc1d7827515fe000401189bd000e295c0018b010896002c58286f3148a1f0442f8ad900ae2b6c076802f0bb22cfc59781bf13fe04f41fe837706160a6c4ec8247023a178c0d682c100ce088c4c887a50bc2214c06b87088017001c002847f075e09d457f80570002008c52b8003137a05ec56d80ed005e17641498b2f037e252c0c9837106e613d43038af0800f00140038afd15fe005c1d1845902b60842003c00b000a001c57f805715fa2c0400a8001052602741d78023137a078c2028615006e003c0f184050ae617ac1d780370ba60264269815c802b00040118003160a16443798a7515b226f45238a3f1196125c00e81b4800f2bf4002800715fe005400bc00515fe015c00587a30c720ea406880d3000217bc22c847b08ca000c01189bd05de05a42b9818d006e223418780af069e187435f8b3115c6023c0c28b2f07d600c2003c6150002002c002800715fe015c23d8a6b15fa02741d78023137a08842f58573006e174c04c84d30616064c597801714f9003e04c801706162cba003c615193600046b88d230572002c0028daf1602008c17b8e371d122bf457f82011a6e17e43a287e1002a3cbc76480070c7200f474f8c9b079600046b880cb1a460ae43948885046a111443781df1a6e2bf41008057075e11ec2328003037e003c0b58029070a1edc019403d807a1c442e2403d95fa02741d7800303c6038401b84050742026441240078016001457e8aff013a0ebc23d80070786223201bc5eb03c622341644033826a2bba014c0d100ae11ec658810b0222043404180b90fb210044168193024a0d74211841b0639003e74f8ea7001e0aec3274015875e11ec17d83070b2601944d2400f9d3e3a9c15d88b1001e07fa005c00b00062c0442f88071045002e002800b002a2c1422c8b010002008c4de8003159e0e8c4d38aff0bde2bf423286390b92170c5128057075211fc571802908b20004011806314be0b8c2c0817d0d7d00a63cf836505be165c1848031121606143da86bf13721a0c014835f14aa0112014c83113be291a00ec7b50b9500560018001004624a4556893b1601002e002800b160a1e2c58f845907321e4c2f7831f15fe012c57e8b0508f6119431c85b90b86005404180a1020604c407f817500a500560438002801700040118aad000600541cd8b00800b001457d802f000500261e58d71019603a439488851d9200241c28a84801316ec38788b105fa2a0475387db0039001657e800500163cbc23b803708ee002c7978307000a2bec00180290dfe2b640008023137a2bfc11f879f05be2c0402d81ad06ee21dc3888009042a0aa4467858b12de25843b886a913221ecc5118a71157200cc3e38767086204e201bcb050bde1164139879f15fd00ce41a81b8800b00a40018aff15f626cc000802301b61bfc1d78b0110ee1c445958145034a15dc4dd855311de1ddc002899101061454582402d9d3e1f6c56587350842199c10683bc80530ebc0058f2f0c222bec0018001004626f418384770a6e0c2c20080ad16021c4457f88770b26157c4d2836d14ea1adc18d8117000a154c3b887730eea26ec47b88fb0d521ecc52480971445002e0018afb005e2bf4005801f160200b401983a308b217bc01b8afd15fe0a4c23b863908ca116411080010bde) (ReplayFast.packedGroup 3 0x400a88c115fe243c2cb805506ce00142f5870b0c6618e45e38221020e07a400b401580262e14000867b111a00aa009c001077d001e00280070e16009a008c2210045003e2308011005a08844468029003e0c6430780150536009435d811b01ca037c405400d88c200ec00285eb10ae088405e80130c52122415682b708ae0054006860f0c12176c00785250f760b9400c400d8bd60884010800d111a134401a4013817a00ec0094031877e2e14433401384421e12005c003000a002a008c01100260eec0d3402d88da00b2004c009000500be0dd8002805b15bc15b85e6801f039415682b706fd0026004800e8057))) (q (ReplayFast.packedGroup 2 0x21dc111841c8003004400980070bd6002c00080cf170a2bfc002822100020cb40b680fb0759002e0098b8503322234015400780022bfc00285eb10ae08840cc82b102d200bc3cc882900161c2c003801b009e00e444686390042041c132825f028208942c18aec80272bfc0008013148629743de40138026) (q (ReplayFast.packedGroup 1 0x185400e400180122c0400080050bd6000c0678aff00162c0400180cd019e030c57d83af000e00a2006c0030061002e0068569001d00160028afe800f) (ReplayFast.packedGroup 0 0xbd600340008b850006033c066888d0442))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880040000000000440020000000000800200880a40004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880040000000000440020000000000800200880a40004a0000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880040000000000440020000000000800200880a40004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 74, 77, 79, 87, 91, 101, 115, 157, 170, 174, 218, 231, 235, 250] 0x4000880040000000000440020000000000800200880a40004a0000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j11.mp hpred)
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
    exact (j13.mp hpred)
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
    exact (j10.mp hpred)

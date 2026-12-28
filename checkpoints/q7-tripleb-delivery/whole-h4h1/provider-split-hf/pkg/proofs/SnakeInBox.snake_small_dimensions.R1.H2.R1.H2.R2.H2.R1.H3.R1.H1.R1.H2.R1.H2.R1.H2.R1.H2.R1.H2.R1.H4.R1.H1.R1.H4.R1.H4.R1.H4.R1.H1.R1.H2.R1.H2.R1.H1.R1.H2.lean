import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ba1742a84d) (leaf 0x122894))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23bc758af)) (.fork (leaf 0x15226444809) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ee35c69857)) (.fork (leaf 0xe21bc3384f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xee19c1b827)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xf21d42a835) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ee3cc738e3)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ce324638c3)) (.fork (leaf 0xe619431823) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61dc3a873) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2f45688d) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61b435863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12620c09803)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc157b2f4)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10aa13) (leaf 0x124898))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023c4768e9)) (.fork (leaf 0x19a2744888d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b235464859)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xde19c27847)) (.fork (leaf 0x16e2bc538a3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21a433865) (leaf 0x12b826))) (.fork (.fork (leaf 0xca12422843) (leaf 0x85)) (.fork (leaf 0x17627c4d893) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13a844))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb8569236)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d234464889)) (.fork (leaf 0x1ca19431845) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a62cc49883) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1d6394718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1de2fc5782f) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ea35462855)) (.fork (leaf 0xfa1b435865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c4e891) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021fc3785f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc8589310)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 6 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfe17c2d84f) (leaf 0x123896))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19626c45883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23646b8d5)) (.fork (leaf 0xde1ac2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2b452825) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12a824))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023f4768dd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1da39462865)) (.fork (leaf 0xf21dc39837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xb4561234)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19231c62889)) (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a224446889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846c8a1)) (.fork (leaf 0xf61cc31853) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1b235469855)) (.fork (leaf 0xf61ac3182b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa212422809) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1d638c6586b)) (.fork (leaf 0x10a17b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xc4d82302)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1aa324628c3)) (.fork (leaf 0xd619c32863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x10c16f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1b235c2c857)) (.fork (leaf 0x17a2c4568a5) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21a432849) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x79072)) (.fork (leaf 0x1ba2f45089d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021e43a869) (leaf 0x13b846))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbd5732e4)) (leaf 0x1141b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d633c658c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e639c718a3)) (.fork (leaf 0xfa1d439865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1de3ac678cb)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1b43284d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1422741081d)) (.fork (leaf 0x1422744c821) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14622c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x121812)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc217c2b81f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13623445883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ae31c4b857)) (.fork (leaf 0xde1ac3384f) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be3446784f)) (.fork (leaf 0xee1bc33863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b22644b889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xea1942a835) (leaf 0x11de34270))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xb255d2b8)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe619c31843) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16224447889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1101df)) (.fork (leaf 0xf61dc39863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x109151) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61bc35863) (leaf 0x12e82c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1322240c809)) (.fork (leaf 0x17e2844f88f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1d239c54869)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc357f23c)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842e821) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15e2444788b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1c23746a89d)) (.fork (leaf 0x10116f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba16c2a853)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21a433865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x5602c)) (.fork (leaf 0x17a2744d895) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021e43b875) (leaf 0x125643484))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba56d236)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ca1d432845) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1be35c678c7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1b43582d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822844f891) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2022043e861) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xca58d240)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec5783f)) (.fork (leaf 0xbe15c2781f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1de39c5786f)) (.fork (leaf 0x15a2744688b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b235c4c859)) (.fork (leaf 0xde19c2782f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xba15426845)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ce1bc33827) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023f470881)) (.fork (leaf 0x13e2744d81b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d239c638a7)) (.fork (leaf 0xee1cc33857) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xb6565234)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1a232462889)) (.fork (leaf 0xd219431845) (leaf 0x12789e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2c45782f) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xde13c1780f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xc6d8623e)) (leaf 0x1101b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1aa334648c5)) (.fork (leaf 0xe61ac32863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e638c69873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021c437831) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf61cc35863)) (.fork (leaf 0x17a2c45682d) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e234467851)) (.fork (leaf 0x1d21a432829) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e434839) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbf57723a)) (leaf 0x1ea2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1a433863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ea1d439865) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1d239c728e3)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1da1b42682d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x15a29416825)) (.fork (leaf 0x1822844e821) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x10f1ed)) (.fork (leaf 0x18628c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xce595242)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc217c2d84f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1922a444809) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21bc2782f) (leaf 0x131832))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ce1a433847) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x112a23)) (.fork (leaf 0x1422644b889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239462865)) (.fork (leaf 0xfa1d432835) (leaf 0x138840))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb155b2b4)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd619c31843) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x12223c46889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x110619268))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2b44682d) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635469893)) (.fork (leaf 0x1d61b43582b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4d897) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11e88c)) (leaf 0x1ee2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c631461883)) (.fork (leaf 0x1021842e859) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023c4768b1)) (.fork (leaf 0x15a2744680d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f23646a859)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xd219c32849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xca13422843) (leaf 0x87)) (.fork (leaf 0x1422744d895) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb956b236)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1a432845) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13a2644a893) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ba354668c5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1ac3282d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xee15c1b817)) (.fork (leaf 0x1c22844f89d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x120890)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1de39c678af)) (.fork (leaf 0x13a2444688b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1722dc1c837)) (.fork (leaf 0x10f1a5) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1be33c6384f)) (.fork (leaf 0xde19c23827) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e2744d88b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc39857) (leaf 0x1398c2))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xb5563234)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b232463889)) (.fork (leaf 0xda1a432863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a228448889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61ec39863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2c45788f) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1d61ac3182b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021f43d85d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11f88e)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca334628c3)) (.fork (leaf 0xce19431843) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19e27c4788b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021c437869) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd219c32863)) (.fork (leaf 0x1622b45282d) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c234467891)) (.fork (leaf 0x1d21e434865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae12423843) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e43a839) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11d80a)) (leaf 0x1ea2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e63ac718a3)) (.fork (leaf 0xea1cc32855) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1da1b43284d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7a0d416825)) (.fork (leaf 0x1c22844e891) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14624c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xcd593242)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xfe17c2d857) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13623c45883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x19e32c6384f)) (.fork (leaf 0xde19c31827) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22644a889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ea1d432835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xb355f2bc)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe61ac31843) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14224446889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846f8d1)) (.fork (leaf 0x1e61dc39863) (leaf 0x11161b434))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x19222424809)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x10317b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc3d802fe)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842c821) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x15e27c4888f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x10616f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214427849) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d22a453889) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c66891)) (.fork (leaf 0xe21a432829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xca15424845) (leaf 0x6704e)) (.fork (leaf 0x17a2844e895) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021e43b859) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xbc5712e0)) (leaf 0x3643c85b0b416628849032))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d6334658c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x128820))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d639c71863)) (.fork (leaf 0xf21d439865) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b43284d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822844e899) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x20220430841) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xcb58f240)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 3 4 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2dc5789f)) (.fork (leaf 0xfe17c2b81f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x114a27)) (.fork (leaf 0x19a2b44688b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xea1942a845)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ce19c23827) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023c470881)) (.fork (leaf 0x1762744d88b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1de39c71867)) (.fork (leaf 0xee1cc2b837) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x11b806)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d232462889)) (.fork (leaf 0x1ca1a432863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16625c49883) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x114621440))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21b43584d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xc758730c)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619431823) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e634c59873)) (.fork (leaf 0x15e27c4780f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021c428831) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023c440871)) (.fork (leaf 0x1da2c45682d) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae354698c3)) (.fork (leaf 0x102169) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239c72869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc05792f0)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da3446684d)) (.fork (leaf 0xee1bc34867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3a4728a5)) (.fork (leaf 0xf21d432855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1be35c69857)) (.fork (leaf 0xe21bc3584f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x16629c51883) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1131ed)) (.fork (leaf 0x15224444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xcf597242)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc217c2d857) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19226444809) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ae34c4b857)) (.fork (leaf 0xe21bc3382f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1da3344684d)) (.fork (leaf 0x1ce1dc34867) (leaf 0x129822))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x110197) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3a472865)) (.fork (leaf 0xfa1d432855) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb0d5a2b2)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe61ac33863) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x11018f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf61d439863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2f45682d) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x14620c11803)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11e80c)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19631461883)) (.fork (leaf 0x1021842f851) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x2023c4768d1)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23646a899)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee19c2b847)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21a433865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7)) (.fork (leaf 0x17627c4d88b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee39c53867)) (.fork (leaf 0xee19c2b837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb8d6a236)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d236464889)) (.fork (leaf 0xea1a432845) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1e6394718c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1de2bc4782f) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ea3544a855)) (.fork (leaf 0xda1ac3284d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844f89d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1021fc3783f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x120810)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xbe16c2781f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235c6a899)) (.fork (leaf 0x1de1bc3584f) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1722d41c835)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ce19c31827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e2744d893) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1da39452865)) (.fork (leaf 0xf21dc2b837) (leaf 0x139842))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xb4d62234)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a232463889)) (.fork (leaf 0x103163) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16228448889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf61cc31833) (leaf 0x13583a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc5382f) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba35469855)) (.fork (leaf 0x1d61ec35863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xda1341680d)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021f43d875) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x11f80e)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1aa334628c3)) (.fork (leaf 0xe619c32863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e27c4788b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021c43786d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe214427811) (leaf 0x20238440861)) (.fork (leaf 0x1da2c4568a5) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c64851)) (.fork (leaf 0xf21a432829) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2744a88d) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e43a859) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xbdd742e6)) (leaf 0x1722d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d633c6588b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1d439835) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1b235c6a8d3)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be3646b8c7)) (.fork (leaf 0xda1942682d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844e891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x18622c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x121892)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822fc5d89f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19623445883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee35c4b857)) (.fork (leaf 0xde1ac3382f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1de2bc3782f)) (.fork (leaf 0x15a29451825) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de3446788f)) (.fork (leaf 0xde19c31847) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1422644a889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1ea1d432855) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xb2d5e2ba)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe619c31823) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a224447889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e635c69893)) (.fork (leaf 0xf61bc3582b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa212423809) (leaf 0x15222414809)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1de3b47586b)) (.fork (leaf 0x102a03) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc357f2fc)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [23, 55, 87, 119] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c632c61883)) (.fork (leaf 0x1021842c851) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x19e2444788b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1c23746689d)) (.fork (leaf 0x10416f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbe16c2b853)) (.fork (leaf 0x1622a453889) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21a432849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca13424845) (leaf 0x5d03a)) (.fork (leaf 0x13a26c4a81d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021e43b869) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xbbd702de)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19e3346588b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1aa2744c895) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1de39c678c7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xda1ac2682d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844f891) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2022043e841) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcad8e240)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19a2744688b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xda19426845)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ce1dc33847) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e470881)) (.fork (leaf 0x1762744d893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d239c53867)) (.fork (leaf 0xee1cc33837) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xb6d66234)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1b232462889)) (.fork (leaf 0xd219431825) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16625449883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61cc31853) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2bc5388f) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21b435865) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021fc3d86f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xc758723e)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca334648c5)) (.fork (leaf 0xd619431843) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e638c59873)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021c434851) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1d239434865)) (.fork (leaf 0x1da2c45688d) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a233c48851)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e42c839) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xbfd782ee)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1da344668c5)) (.fork (leaf 0x1ce1a433863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3a4728c5)) (.fork (leaf 0xea1cc2a835) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1da3ac728e3)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1b235c4b857)) (.fork (leaf 0xe21bc35867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xea1941a825)) (.fork (leaf 0x1c22844e821) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1121ed)) (.fork (leaf 0x13224444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xced96242)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 4 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc217c2d81f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3ac738af)) (.fork (leaf 0x11e23445883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1bc35867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1622b41882d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a233c6584f)) (.fork (leaf 0x1ce1a433827) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1141f7)) (.fork (leaf 0x1722644b889) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239452865)) (.fork (leaf 0xfa1d42a835) (leaf 0x1388c0))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xb1d5c2b6)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd619c31823) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14224447889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1e61d439863) (leaf 0x110619430))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e635469853)) (.fork (leaf 0xf61bc35863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12222408809)) (.fork (leaf 0x17e2844f897) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1d239c64869)) (.fork (leaf 0xf61cc3585b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc2d7e23c)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19631c61883)) (.fork (leaf 0x1021842e851) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2744680d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b23544c859)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb215c2a853)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233c668c9)) (.fork (leaf 0xd219c32829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xca15422843) (leaf 0x4f01e)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x106a0b) (leaf 0x125643274))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb9d6c236)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19e334658c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2744a893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13683c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1b43584d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4e821) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2022043f879) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc9d8c240)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1de39c6786f)) (.fork (leaf 0x19a2444688b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x20230440841)) (.fork (leaf 0x1111a5) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023fc70881)) (.fork (leaf 0x17627c4e89b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1dc39837) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xb5d64234)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1d232463889)) (.fork (leaf 0xea1a432863) (leaf 0x12781e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a22c448889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61ec39853) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1de2fc588af) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61ec3582b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021f43d83d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xc658523e)) (leaf 0x3703e0600b916c2d054038))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 6 3 (by decide))⟩,(low h 92 [91, 90, 96, 84, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca354628c3)) (.fork (leaf 0xce19431823) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e638c698b3)) (.fork (leaf 0x13e23c4580f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021c437851) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc214426849) (leaf 0xea1cc32863)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c234467851)) (.fork (leaf 0x1d21a432849) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2744681d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021e434859) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11d88a)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1131cb)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da39471865)) (.fork (leaf 0xea1cc32835) (leaf 0x13783e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1b235c63857)) (.fork (leaf 0xfa1b42682d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xda19416825)) (.fork (leaf 0x14227448821) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x18624c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xcdd94242)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xbe16c2b81f) (leaf 0x123816))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1de3ac678af)) (.fork (leaf 0x19623c45883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be33c6584f)) (.fork (leaf 0x1ce1bc33863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x10210418821) (leaf 0x110a1f)) (.fork (leaf 0x1b22844c889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1da394628a5)) (.fork (leaf 0xf21dc39857) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x11a804)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce33c63847)) (.fork (leaf 0xe61ac31823) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16224446889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023846c8d1)) (.fork (leaf 0x1e61dc39853) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1b235469895)) (.fork (leaf 0x1d61bc3582b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd212423809) (leaf 0xba1340e80d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x104a07) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc4581300)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19a324628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19e27c4888f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba3546689d)) (.fork (leaf 0x10a16f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf61cc2d853)) (.fork (leaf 0x1d22c454889) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233c66851)) (.fork (leaf 0x1d21c434865) (leaf 0x12c828))) (.fork (.fork (leaf 0xca15426845) (leaf 0x6a054)) (.fork (leaf 0x17a2844e88d) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021e43b839) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xbcd722e2)) (leaf 0x10f1b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d63346588b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1aa2744a815) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21d439835) (leaf 0x11762744c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21b42682d) (leaf 0x130830))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1c22844e899) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x12622c41803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xcbd9031e)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1be17c2b81f) (leaf 0x124818))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x2023c4778d1)) (.fork (leaf 0x15a2744888d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23646a859)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbe15c27847)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x5)) (.fork (leaf 0x1762744d81b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ce38c53867)) (.fork (leaf 0xfe1dc33837) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb7d68236)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1b432863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a626c49883) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d6394718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ea35462895)) (.fork (leaf 0xe21b43582d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xba14426845) (leaf 0xea1541a815)) (.fork (leaf 0x14227c4e899) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc7d8830e)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca354668c5)) (.fork (leaf 0xe619431843) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19e2bc4780f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be35c6789f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x134838))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023e440879)) (.fork (leaf 0x1da2b45282d) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11620c05803)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc0d7a2f2)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1da3346284d)) (.fork (leaf 0xde1a433827) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3a472865)) (.fork (leaf 0xf21d432835) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1de3ac738e3)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21bc3582f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde14427847) (leaf 0xde19c17827)) (.fork (leaf 0x1c62cc51883) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19224444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x122814)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14a62ce855e8a4f22f446082d686d30da41b382d48a4b0934580824885272abc473829311d5148e1ab835305a91486190832705b1147e7af8f6e878f0f1c6cf451b878e367228bc3c71b35140e1e38d9889ff0f1c6cb435186a232ea27dc351197113861a88cb689970d4465a44bd86a232ca1aec35d195912ee1ae8caa89630d74654449d86ba329a24dc35d19490e261c48c8e892f0e2464644958712322a246c3891911122e1c48c868913002c63f447d87a230a223cc3d1184d119e1e88c2488bf0f44611445d8736301a1ddc3bb17ed114e1dd8bf4877b0ef45f443d9877a2f9a1c3cbd907b20e1c5e5445187b22f1a227caa50c8101665518058889b29cc216c84d134d10ae55380a70832040a214c8c7081e0f7a213c3ef07c110963b68b4d0ed5108e1b182d488371c743b54405858e0c521fec83b137221921fdc107154d0fce6d88db305910f1e6c980011b2900ae5538103005604221dbc97312ea0b5a0cfc19f0e9d015e179805705f50e765ff8c01012319bc0488aae8713320c1738c8486bb32843948ca286b3324457c8c9286a332bc1828cb086931a7c55541bb98de31b45788c428017002c6348c5880170fcc0dd83d118560f2c60e83c7181a0eec5fe835906a20d741c4839d0692002c7b68f6b1719002e0058b9a86930d245d4439d873a2eca1c4c38917810d761ae8bd086a30d445f04359876e2fba0ddc3d107960e6c1dd83bd187e31046168c2f1852306460d8c0f18122fdc5f483fb070e0d645e48bcb178a2ee40dd8bb687f72f645e980f3154d0fce1e883cb0736314c62a8c4307da30ec6148c1b180e2ffc56e8c0087db310c6168aeb185d0f661ec8bb505c62eda1ecc35917710f4660f82eb18410f2e1cd83c718150e6e1e583d107360e1c1ac8bdb17ba2f545e48bcb178a2ee40dc8bb687a30ef45f543cb87762fe21e3c3c7077a0edc5f643c787762fea1decbe300062f921ddcbf105ca2fca1dbc35107362f7a1a8c35d06a22f3a1aec38906ba2efa1c4c39d07122ec21cec39d076e3dac7b48b8a876f002c5cc439d86922e9a1cdc351070e2f321a8c35d06a22ef21aec38906ba2eba1c4c38907363da47b38b888737002c5cb438986922e921c3c35106b22eea1a8c35d06a22eb21aec35d070e3d9c7b28b86870f002c5ca435d86922e8a1acc35117560d641ae8f631ec22e0a1aec00b17210d661a48b9e86a30d441ac8f651ec62e121acc00b17250d465d0834995462e72005ca9f171d00260048b4300150d1e0048b4100150d0e0048b3f00150cfe0048b3d00150cbe0048b330015001e0048b17001500160028acd000d0c160028acb000d0bae0028ac9000d000e0028ac7000d00060008ac500050b9e0008ac300050b960008ac100050b8e0008abf00050b6e5528aa115710b665518a9f156d0b5e5508aa515690b5654f8aa315650b4e0058a9d00110b460058a9b00110b3e0058a9900110b360058a9700110b2e548800a856b2a2c00542a19512002a14ec95100150a664318006852f2184003429590ba001a149c85b000d0a3e42b8006851b2154003428b90a6001a144c851000d0a1e4158002850b20a40014283904e000a140c823000509d6397800684e71cb4003423f8e56001a11dc6fd000508e6347800684671a3400342318d16001a110c6610005087632f800284371974001420b8cb6000a0edc655000d0766329800683a3194400341cd8c9e001a0e5c649000d07263238006838f191400341c58c22000a0e1c60f000506fe3068002837b182c00141bb8c12000a0dcc607000506d600386050009064e00386030009064600386010009063e00385ff0009063600385fd0009062e00385fb0009062600185f90001061e00185f7000105de00185f5000105d600185f3000105ce00185f1000105c600185ef000105be00485ed001505b62f1800882d7178400441698bbe00220b3c5d5001105962e9800882c716ec00441618b7200220afc5b7001105762d9800882b716c400441358b5e0022099c5ad001104c62d58008825f16a4004412d8a720022095c535001104a62998008824f10b400441018852002207fc425001103f6211800881f70b6c00240f985b2001207ac2d7000903c616a800481df0b4c00240e985a20012073c2cf00090396166800481c70b2c00240e18532000206fc2970001037614a800081b70a3c00440d9851a0022069c28b001103461448008819f0a1c00440c5850a002205ec177000902ee0ba8004817305cc00240b782e2001205ac16f000902ce0b68004816305ac00240af82d20012056c167000902ae0b28004813304d4000409582660002049c13100010216096800080ff02f4002407d8176001203dc0b9000901e605b800480ef02d4002407581660012039c0b1000901be057800480db02b4002406b81560012034c07d0001019e03d800080cb01e4000406380ee0002030c06f0009017e036800480bb01ac002405780d20012028c0670009010603280048073018c002402d80c20012015c05f000900a602e8004804f00ac0004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0x3162308ce550c22395a3bec7e3155518ce55587f90c6506960d28aa88ef32ac453a87a30d1d1dbe06680cb05a91db6553827b009a040a3b1ccef0ef233c23afc4e309ea281c4ed4759869614e41c14753887a0b52084c109154d106e3b8841a8e9724744918abc8e930c5418b82b900be0b623a3ca070e87276c5b789d28dbf1b7c5eb446788ce31822bcc5791e651d062bc8f30873b0e7460146d58daa304a39fc1810306108a39ac9ff13b51cce01e806105e9137612a825305b20aac26e82fa8e63029c13d82428a2b08ac57d822e8a0314542808aba8e5f3c345048f0e8e5b051405e822c8e57380c1948e048da30b941ab86d08e3f34fc3e78d408e33395448a8e568e2f00ac16c47158f0e07cc16d8713800a0b62388cd79079a35da385cd4b1a9a34fc6a08d33162a34aa382ce03115e381237fc91f15791bf61ef8ae907cd1bae17d86e9959e0bda373c36b0ad51b962d1809f04851b8e55785390dc32abc1a583ef07011a1e20986868c27283c32f89d28baf0abc2c4846c891324444868abc88f30aac252847088bb029c2d1824287db291445f8aae87a314440bf84d8879b206455543cb8bae2ac21cdc7270ec90e261e68915155d0d7621c84e308d90d66171861286a30ec41d68aba866b380c19a8e0480170d64370835106ba0eec64f838908f21174005839b07960f4463f8c8107da12246178c6f0d4a3002244cc07183612246168c6d181e03ac55344899852305c6138c3d189e3164632445d88ba30dc24481bb189511e624481bb08f2313c633800b19011b8665e8cc686b3336c66c86e119920d6466546e18776326c25d84fb092f32f466243bb892e1b842338c67077611e462846e198fa119c6308c5888cf0eec6268c4b07da0ef61c38c3287770e1c22e8c38870f119c37086e307760ef436f83868dc70e7460246e18daa305236fcaa717a601545ea46dd9b0a001c6c346db9b7e00146e0441f954e3a4420f8e8e8b173c0c27a8f048af3162c79785791e59162e2c58ab08db33d3c1a38f5088fb3d5c0048f5888f3117461e847d0daa0f2c60c445d88f21b641ce845c8db31b5460b46d78862150a36acc0f01523042369cc6d18de1bdc37882da8da3022404046cf8c321aea366c2eb05b11b2e15f829a8d9320f447746c78c3e1d3a362c71d0ed11b0600082a505351ade4ed8b7113a91ad64e389b08d633b8c2578ee48d5f231433386628d5721a44f489d88a7714ec16b46a3955e0d145ba88ec868b2394557423f8eca08fc3b3433b868a0cec16c46a189f2015a34bc5a30d2e1a7e3278699813e0b6234bc1510ca11a5672a8e57076a2494557469383e6068a347cab1147e2dd4523442386be108a346c2e50d16020c040468b80d601bc114468980fe01e411445658aca2ac2343c52105b201242c14685956229cc4b38a3e8d070e7c07283a48d03257c4b082d68cff1d24554467d809e0c5226ec25104a6095c16c833709ba2aea33cc1fb03fa0b5233ac2fb00ae11d423680f90ce919de52a8957149119d605b82d88ce71ff41388aa88ce32b7c116466f84a6050411746698b02095c115466582ae090a26ec4dd06720bea330c1fd0101197e438887305ad1976272843b08d9196e25284a705b1195e55788eb16ce23b232ac52105e9194e4738aae8ca3094c125464f84860924057864d84aa0b62325c6f30dea2af2324c9bb136e26d44dc82db0dda1bbc55e46479dc626f4772464586da0e84320c921124e0b6a31fc22915b608b231ec4a7028611ca2e9c34f0ba50af615e83bf074116f62ce85bc8c771be437d8abc8c6f199c35d4635815a0b62319caab0f521f8a317caab0b721fa2316c5db1361188679a85a51e6d162e7968f2f0b16296c55746038a12180a30ec7f90fc5184648c891705b5183e2c483788c1b26fc4e18abc8c1716cc51f460992d625a416b460799ea342a302cd3f04b23502301c2c7063d042e0858aa68c031fac55545ff91de2aba2fec4b5157517ee4d58b6b135d17e638487008bef1c8c4d345f59e2e0cfc78c43b59caa0ed472b45f39dc63b944e389c905b504360868aa6820f2a9c57081068be30f8c59483de8bdf389c71e45ed9d3a0cbc74f45eb941e277a2efcf390bbd17a62bb85628bcf0d841ef45e3887215822f0c511062d0d0e1a18f428bbf0d0c7a045dd936e26d455e45418e4615022edca6f14ce2af22ebc569161e157a2eac9a9170226b22e9c5750ac517462bd85cf83fe15922e6c7950e01172e40487730ed517263b98777157912a677184a91dc9162e796858b1e5d16f60ff856a86873cf41a18f3e8b772cbc1f245b98f561ea416b45b3919616ca2dbcb2b07c1087610e82d68b6b259c22645b391920b5a2d8c7471551109639984248b5f29a45388abc8b5b11c458e84728b532ac40ff85a88b571fa4555429385262aba2d4c5770acd169e29a844c8b1f21a44eb458386362c8418b45718f462ac22b7c3430b7915b620983168a8f2aa43fc85468ab7158c55845479552188c4f887468a8711b423a80b7094a0b622a0c2e70f3a1c1c380453d829a093229dc7230ec914e61d983af05b114de1d88593074514d64b7897105ad14ce5398ab086db243c299436b86d60db416a4293852623ac299c91305b514c639189710e0114be3b68b5b0ecd14b6088811305b114ae2ce80a50485) (ReplayFast.packedGroup 6 0x192a44bc2a7053522560ef81e30a71222e0a987bc91132aa4279814703462c0c0d2488583be078c16c4883881e0fa2325c2af09e60bca043c0a5010e192a43ecaa9007a078c3d3487b956229544ae878090ef258c4b282d6908f211c3e9428785060a1c4d348659cc639941da8e491c5638d2431caab0fea1e22430cebf1db1217e75f8ed28a073ac474285029033396c737480b9c62392a403ce311c891ff67048e1e8fdf0fcc6f947eb9bba37ca36ecddd1bf11b6e36e86da8fd335146ab47e79a8a357236cc6d91a5d1f9668d8d2e8fc7346c69a44bd897a342a245c48b19cd1f866678ce68fbb122c67047d9999e338238ac711101639c2388c4ff100e397227fc4ff0ffa391a27fc4ff0fde38ca27fc49d0fd6388224ec4530fd2382a229c3f30e2237d21f9c3f308a6127427f8da887e70fcc6ef44538e2a114c3f38d6e8e2b1c343f28d588e1b1bfc3f18d468dff1b643f08d308db31b643ee8d1c8db312f43ec8d0c897b126c37f8cf68937122c25e8ce28917126c2458cd0805f0b8c027802e8c871dfc0f587148b9b256c17387230e1a17322fcc2e712ca1ea42fc45f5943a21da2c5ca1d13f91086547864280b7108402d4387870e20621ecc38718ba0f6436c8c7489370e1c24d85f518bd15e62c585789027162c409480d901a204a42ecee11de5216e76f8ef290b33b8477848579dbe3bc242aceb91d99214e75c8eca90a339ec28d484f9ca639a241fce511cd120ee7298e669073394473348359c4e38fa417cdff1c2920b67008e149057380470b482989c237a21e3cd63078d209e6b283c6904b34f46a748239a76353a410cd3d1aa1207e6898d26903b3454694400b8016340a40dc00b1a01206662e849a870f20641c38c34903330c4624447d9e8e11f227dcf4508f912ee7a38f4a892f3d147a543bb877633aa228c3bb19d1002e1dd800b19d90ef62288cd28777206424b84fb09760ef41dd8c9c9033114466b481588a2335223ecf4908f90d0e79d83428af33cac2bc48139e5215e23a0cf270e81204679287408b173c042c5480d9dfe162a36fcefd0dbd1b5677d86de8bdb3bdc36a451b9d1a146a28bce8b0a2d107e74485ed083e3a5a2f6c5ed1d49202e72c88079c861ff671787ef9c3a1fae70387e99be21c461f98dda89c336bc27044cb9b5a132a258cdab09611b6e6d3849c87e713fc38886db1b4a0fcc6da46db8db6370a388cdcd1b9d0f1e6ba83c6891b35cc246445f9ae2117a36ecd6d08a513fe3f384ff0dba35ac3888d7a8dbb1b746c447e79aaa1f966a187e39a5a1f8668c87dd9a121f6667986ff99be12f62458ccc893731cc1ec448b8db21bfc25e849b192a31c424546ff997a32fa36ccc5b0beb30c4622439d978a0e7228fcbc3073911f628f847d0db23d5223ec47d1eb9147e28f85f50db23d4a2fac47d1eb5162e2fa8f150b163c2a2fac5f51e3d1b7e36f8f130b163c2236fc5f51e391b5636a8f110b163c1a36ac5f51e35146e28d841f1d35146e2f68ea88a2f145c20f8e988a2f17b475345038a06107c74a45038bda3a8a270c4e10a060fcc6de45038db6372a270cdcd1bad132e26584e107e636ea270c6db1b91132e6e68dd4896312c426583f31b71132e36d8dc6896337346e9449d893a12c41f98db689631b6c6e2449d9b9a37421e3c3c7093a1c446c1449d8dba3642246c51b091a1c446c0448d8dba363a22fc51708be1c446bf445f8dba3632229c50308a61c446be44538dba362a228c45109c20ef464c84b088a332f466143d987b2132c24e848d192d0f6665e8cc0873b117c36a839d08a60f6422886de8cc30104089805f02460bd41fc86be87db15dc2c6858907d9061617280a10cc104de173818502a604da34ace551cae1a5437f46b590861ad2365caaf0cd6247447546c9955e246c36446c58ee21b12363c365081e0f7a1a3c3471525163e4f8858e8d5f0004365469385ce10dc09e81368cef2aa43ba86c68ce30b94357466f84a60504338866e8ba7174c5584651955200f4349408185ca0294040464b85ca1982324c677156118de0a686508bb326d44db864b0c91159e0048a948a631a6c31b43fd800a0ff2273c2e70a6106a635e8b4f0d8505e61fa834709ce17042ec40e981d203e4238414f860a129c0a781df028605e20d3caa9034e2bd40d445639562159c5978562820f041c085454192e215023ebc7e5155502fe17580be8fab159c558455f8abe2ac22b4c56915611d3e3a78aa886f30de455747d3800220b219fc33f144d1f4600288648f9f0d1c2ec47cd8fce2aaa3e5c7e315551a4617586908f9323b455747c791d22aba14dc00105351f0e4758aae8cb3000c32c47bf865e254a3dec2e7026d0dde1bb8aae86f70dec557437d86fa2aba1c0c381155d10be197842e86ff0dfc55747bb85ca02023dbc2e3005d0b7600282dc8f670c140bc453f867e14fa0d6c1ad155101c600180708347068c55447a783522aa20d5c1ab15511c0617387008523001c148474d8e9a2aa23cec34715251e6e5218ab08f23291c558478d80122a523c5ca3f15611e263f48aaa8f0b29245584783948a2ac23c0ca41156104160828aa68207040c55345618ac22ac2331c2e50cc517963f28aaa892b1f845554467801217921dec49508ce31dc0dd8c7918b2317462383bd185a0d24617446788ce))) (q (q (ReplayFast.packedGroup 6 0xab436b4b2b92ae22ac4d74b1f86322c7c18b4b29857e0d3444b4b2394e61922590c2a305f92c7631c8b198c320d62332c5a30cc917f67718ee50d6217f258bc2f716320bd2589c3c30add2c3e271865483db07b40f88aba960b12dc16c89c7157d2c0e73b8edb0a2e2bfe5408ec695f3029c5794ac5955206045624ae782062b9c08246e989c61484374867495ef199c41b82d695e70e9458f83a295e306ac028863495df187455547f58fea2aaa575c2c9058e2ba64d88b5b13552b8e05383a495bb01240834adb814e2a9a568c7f70cda1aea562caa909d62b12567c3170636144c16489a68feb1fd43e54acd8f3229645254acb8f4629d45254ac9924e22ac563c003077e0b62562c03f03492b0e158835c95831f24158813f08d92afe00182da95732abc41b8a550bfd2ade1578674956b212c3e9499f9556267c3c487a31567092c5708246955b04fc2364aa595561e643fa877c954727c44ef4a9f879a203c54f4aa1942a1132431c86315552a7e0538242953b02c416c4a9b92ae29cc5254863901e218a54cc1490f4d2a5e053810487f70fec0368102843b0714142821c952b2a9c08481070136012432d4a93954e044404e810889b7136c4764a9199de33c40f581f305b12a3e20c8a8d814e0e7a545c2af09c60bca05ac227016a08aa544c2a905f5178e55885750bc528fe27185d6894b12944fec2ab08d527ee03d80750449263e2bb898e933f0f34407824a811f2abc0478a3f0b122c9c1bc4935860a0b6a495c92b126a2af2428caaf133e1f1a397c9fb10a1140e4fe89fb0a0517b639785ec883f27ec20f48158a3e205236dc90b0db50fce28f890b073a0fcc6fc44b1921612c2265c90b099520a6485882888a3147c22843bd8a3e0ef2245c39d0a3e122a1ddc51f0775114e28f890b073a114a3f7c39d0a3e242c3f746d98a3e0e7436c46ff8a3e0e7437f44ff873a242c28f84fe893b0e7428f890b093a387a3eec39d0a3e1f72386c39d0a3e1c346ab44bd8a3e0e7425e449b8a3e0e7424d41bb8a3e0e740dd481f8016207a40ec00b10392036397880c8af31cbc2bc48138e5e204a36fc72f0dbd1b5639786d490ab27f442a485393fa214a28bc9fb0a2d146e4fd8e7d0a352a164fe8eb4950327f475b459f8d361a7416b44158b3e141c20a827f0b8a119a53fc69b0d3a0eda53dc1570f7929c616a8423058a0e7a028c1a500a206aa536c2d90cb60aac2374a6b955e0b5c52388330ca529763028d4a94b727844f38abc87832aa433b861f0eea0f02528c40b07bd0e6e3cf87a1101e1c9c14382d703860e6a526ca21085e2aea492c8491249291e46188c505ad2916554874f07832d6433f43b987720f0455d4a43940e276a51fcaaf011e16241bb4a2b95621e8c53b878a8b9f2ac42ce85ce944f2abc71683b5070d28962d181590489288e1ce851f09361d8c3034a2186460c9455d4a1f8a420aec18e408b811609541174a1d8e56384250dc9fd13f63aec6f78de31bee384c7128e391c9a398c73b85171d6e3b1c5088ec31d6a107c7398e5f1c9238d47118a178e563832508c72f1dba261c42e88130daa282e1a18a099022177c4fc49d990ce21ac16b481b87ee16de2db83e28017147c40d8a0919ba280c4ec800a941311440054a0383ce33224feceab12da3ab228fcc910292324a1cec9fd073a189428f49fd9552147c021839c93f73a042008e7e93f33d3423e49d9877a0eea4e5c50909b1270e3b18cca80672aa401984e5028e06920a1c1df0285269653a89671495265e4cb89ae93432abc158866d0ca5267e5a785fe933b27c44ef499b909a26ca4ccc2a712670b0414d4401880224cc55741db806e1eda0e8c1db03a21ae24cbc28f134d1bf620586fc932b02ec16c498f8b3615aa2b3ca710acd262e3b882da930f3bb477784a91d9e3b5a4c0c8310fa50f663b18cf8870f38d47248e5e83770e1c0dd83d892cb38344b0cde11bed079e67781e719e1256e72a83c51cad254e483867e92a3168c163839f16620eaa4a7c71d135e09d43b5494d9d863b5a4a5caa71293029c0814947908a0b6a4a2c49709f5250e677878719e1250668b8d1e927f15dc2b5493b92e62492320ce550c82395a49cc14708e5159e5058566846717fc1198652924b20cc3e9492399de1dfc67848fd894623f20e5c727140e0e6c0e5876a923b103c553491b8e020b5a48cce4d1cc5245e2098aa6921736841588da285870b0c14d490982562aea483c9e513de2af2482ca070735240e7638edb1dd90e261c482d891fb128455d48f19a3e34ca477c00105ad185e30b835891db13f426c48018cda200435d48eb8ff21fb2474c7310192239e39489a68193168c0ac8730818f031c06482d491cb13ac01f82f291af091c57e824891ab0d6416b48d3955e0ab41d7838091a32ac42ce83ca919f186c1ac48cd84a6053445048c783020b5245cc437086a0b5245bc247057a094c16c4155827605543de408786c6031c04348b5827605ec3de48b1941e274a457c2f516360be2456c255013e091a441c76f110522ae4dc89bb05b522a60bf861d1551229e55782af08da11d405b86e291472aa40f1803d034d22861258ae50499227e4f589de8ea710ec3a9489d828e13cc15785d7166a11aa44dc2a30535050e0a181aa8ba3174455842098412081c16a4899806e) (ReplayFast.packedGroup 6 0x2f4a609c289052a2ba2608cd5b1c1a117c4b04c0f900a37ea606c8171579178e2ba84390bc62c442b449039726240a49cc4e51271302e436886f05ad17462ce834f0af6156c59c85d0814b0b54052839e981310e42e38361127d159659b8564980f1e543cb82d68fab10e43ea4c058a4209845104c03828a08a2600c1bb18b12bde557885115ee195a5b6c9ad16da26ba5ffc121067a10ba5fec04100be0bda5fdc03900520bda047caaf055e023a23cc2ab08f22bec23a4b9b87d62e6a49ac3bf124224d2546c5a315192fe616385a3151d2fde55587f70ef92fd655587990ef92fce33c866497e3029c5934bef88be35246ad433b9c060cec7024bed80ba00b40824beb85921ca42ea40938126090a5f4cb711d852c9e1cf8b27074126ce39389b297cf04f4236482786f201e41c0469382ae1a4a22fca8108bd138654084e08db72a0436d448d950212323f7ca81104d0f1e54083c688a72a04229449d95021fba1d1ca8109390d461a5839f074610341a84935926a0b625f2ca0f13bd27764b38a0513b92f8e3a984e309b110262048121021d0136066804d0f6d2f861b4855a80d30194034824280e70ea4039839e87d30fbc1a583e897bf24bc31186ba8f372ac452c88bf0f352a666fe8a1c8e0f1c1c54c4bdd828a129c2394bdb9c6a393c4278b8510ae20341a189f90bbe204436a8eed1db62bfc5c98e6310ca2f6638c8e409283352c385871f128104be098812f08e52f5e2c4822692ef13d44bb896d08d92f561e687d68ef71c743bd876a97a718146a446a98d521a9c52245738ae61f3a5bcc9a716f226a25e8cee91dd6191c75d885e97733b8c77289c917712f3e52a8a9a979b18c43ba87669797094c1164bb5845a08a413880910d7502de05b8474928f2cac455871d128e26c2384c17302ee1c243908bb480f701ec1244bc984ae094455d4ad784a605445594319863a2b5c18c45198a32014c18a4bc78e5a0b624d2c7250e011e4e3c989a4978b281c25f89da97870d943c54bc18b1a15d43c84bbf814e103c1cf46ed8dda1bcc2f94a819ad209c46b343bb95020eec5de8ce487770eec67e4bbd99de33c45848cdc9777386c1b28e1897733b8c5828ee4976f1a744674bb590ee246a067c227019e08a25d9c2ad08d5111e0fd844714f5144e2898509135d0ade15b829a97632aa43d487ab11aa010c0d34baf940e27a44ef4b6b80a6104c18a41e583ca078455d4b6992ba16e452546638cce198a035c2d90c9a02345b48b6b00d602fa5d6caa7081e00aa5d5c3ef055e015a5d4ccf90ec6079a5d3c34b08162d6a0f3cccb0fc22aa467c8cfb03ce33743ec49a393463b3a5d2c3f90f85137e26f88ec974739ac1f185f107d62abc71585fd1016215c7328b9315fe3b6c7768813068625142ef88110dbe3ba476b8ec316e21d3672f8e610e323904403470f95521dc4387874c80ab01545534ba18e4e281c4d34b9f80860d625cec65f16392e6e1fa8aba96b70fbc1f34b29948e2ca258ac14508d52b3e1168adf045d0dfe557837f15be0e02412ca0713bd1f5655885770fa9208641288211a7e350469b8b151a5508c635e82310d752b06007801508460afc205839e950b0d243e548558cae2b02429caa70846103c34187168e5f1cbc42a451b8a362152258c51b10a5117e22f84b088a3114467e4a81877633fa42aca8110a91c565408ec8883f107c72d8e7489c3140c485839d0a3e1c52265c4cb121613846f54a198996379a402c4cb1bc9107e20f8a848a2f39e428b419f8c4a067a138c271100a2aa24d5c583159d17ee2fd89af1356286416483149653061c5ad4ac3831225cc32f82b10fa5290650389671339266616a8753165126261a98998924b20dc561414382862aa2433c867124924ee436893a9177138c27a86b691670ac44c481470b1a11b20aac17b02a9225e5588a5512ae2902162c435058a225a1adc44906b50cee459833b117624d2582c4b916092e6621d834d054e1aba2b3c93d0acd1b0621a835f058a1b025cbc7950e0e1c021ecc3d90fc320543f04b95954e026c08444f194e61e12276c4f109da2aea499c7990f0123ae40787a311d511162228932972739dc28b423f940e08fa5c8c6230c4a0bca5c7c96715612e3651082fa9717013c0854b89887e110416a46158c2a0d625c3c41307d12b56553810915aa042a5c2c72f10a52e0e394864d1565126e24d84bd0c0e079c66e410d954e042456b810c80d701ac037822a96ff397c5b8ca851ce6107a5b0caab003e005c2f287cb079a2d8404d864e96df007c00b864d0136235a08ec11d154d2dae03c807f04552da603a807b0455262e3ba898a96cf1e843cf82d696cb31bc636811d154d2cb603a8b2c94c329843ce4673955619cc5b1c5e516c21f2a5aecdef061d2d6e34088370fa528261a186df14112c967018b251c09206640c850296b32aac407878896af3b145084b53955617943e583cd16c209225a8c6471dae2d3e75d8ec2965b01ec11447d59562158459687d4835b2aa40d68ad303552d361f78aae96972aac24a8b550f112d26503896b13b510b6502842c968b281c4e94b4381ea0b6203bc22700ee08b25a0cd331a91240e36a8a8112052cfe77686d48c9b094c3264a0d940228342444b3d9562166c0ff856286b70d6c1518932966700d41794b318b12)) (q (ReplayFast.packedGroup 6 0x143427e8bc897ab16842334ba9854a1dba585c0550c722c7a584c8a10a2a0f3413887d683af281c4cb823b075a2abc3a78a4705c628f479088bf1c820d941fe8bbb0e4e34ac3948e2b186639ac1458e05051a395c1008d0518263cdc0c9818f0be63b3c002865f181608740e18def1bb2300440a83bb1a2220740eb8aab1866281c4cb823b1816376432f8def075a2abc3a78a47037a070c10e82e3147a3c8445f8e4106ca0ff439387291c560a2c702828d1cae3cdc0c9818f0be63b3c5848a07132e1c9c69582011a0a1e6468b881f0c0a208c619823b1816376432f8def075a2abc3a78a47038608741718a3d1e4222fc720836507fa2eec3948e2b1cd60a2c702828d1cae3cdc0c9818f0be63b3c6a983c7105220bc2f78839126224a460c8815077634446918d371a96357c24688051bf638447128e391c9a398c5c9851b10ae2c2c3cc820109ae133426983a70c1a309a585cef51822276a584cba9139a135c26684d316160fdc5844b0b8f32080400283a716161f5c3ce81a9079a18344508aa70df61934053804902092ea65dd8d2b040234143cc8c011cd63bd44ed8d531869075e1f383df07d60fd41fc83450cda345c3028d23104634dc6a587ef105220bc2f788391556354c6af848d100a37ec7088e251c7239347318b930a36215c61f89db17aa133c55381d719ba33945d48d0f097a356c22f8de11bee38347118e351c92397c5b887151db63bb4409834313f2177c40886df1dd23b5c7618ebb13722bac18c8315064e03dc60f4bd597aa032c5534bd593b608043a98be3074e22845858bd4987f273477a8c3497c7276c3a98be309c623b42868bc89803305c6004c3787ee102261acd17103e181441183c7105220bc2f78839102a0eec6888d231a6e352c6af848d100a37ec7088e251c7239347318b930a36215c608c80d068627e42ef88110daa3bb476d8aff0e2a3aec5b889eb1cbe079c7248d0f1c6a12f46088e22984f1f5c585c271032600143ed87f91552051c0d688851615183600283cd1012205c450860d154e1934575832706312c2e321852e874f095404f88a1079a1f5c13887f90a2a2aa40418079028e0e9c3de82bf05a92c262048aa68e9f0eb41468c1310a114de18182fa875b0d2c1d683ef07ca0ff62078aa6875b0fbc555834904021d3c1a583ad0b3a13cc0a38c3715d20b244228bbf154d0eb61fe8aab069208040028ab10f321e8c0a38c270326063c2758b0b07de0d2c00282c9108a210c2058b5b0b821714584826b154e029c1d38537075a3082584c4eb0cde2c2400b858a96172c2c5744c27940e265c4ed872909ea30e43268c2711422b7c1e6822f04e21f5a3a7caa9055e1d3c10087991562174c220843f18791d3e62084e30ff21f5c61a8aa7019a032c3a98b910e9e291461f4c418b121d1c503899713b61ca439384f51756309a61fc149147d30262ce8c08987b1dbc5534c3b859221145df8aa6987300f41938b16984f0014613864d04e222841e685e4986f064c0c78b0a8b1700f432a43fd8e8e2a9c27583ef15560d2c10080a7019a103c06583e70b8e17042e28ab10f32162c1fe82c9108a210c1d38537075a30841358251159d30d63a88757132d162e06580cd0e8e04fc4cc43fd85160a3457483fd138e162a619caab051a304c110820b0f8e0d2c17282010f562ac42ce857b0ba20fbc2b18a0713b61d1c27a8c3307ca30c2619c2af171200941794c31881e2a9a617caff1db5174e558859d0ba52cce54f85e487ff0ffc5994c2d855e0d72463c183118d30ae3378b0898531fa436d4c27800a1934035814504592c3e16c803b161d189631280431551309602186ba9843288455d84fd06392ffe05880bd11412d7e15782fa9683201c40c4b0b9156271c157858908d52c2632682d9011a08ba4fbc14b05b10a5e1d38ae507510a2e145829715d112f668b86051a3e2d020e7cc170402341400281cf0c0e33bc678876316122aa466e8a9116ca12f462c47b18aee08b2045c14701150a6621c857712710a36146829915d1162e3a985ac811709b4045408f87fe023a276c41301860f8a204c41307d3030c1f241cf839e2a9c60c87d919ba080450389970e521c9c147438d95561d1c4ed85e509ea2d7c3ff87f90f5a27dc2c587b0851f167439841d784f6080445080530bc20c9c32641cf954e103c60c87d919ba2a9c0298c190fb233745538ab1051e2ba44e3829904f608046098005014e073c50a89970e5208ec39388a10e6216842c98aab0f56184c45d88cd04aa193412885110a420c7c15f8c2307d21704087840900ba30820e7cc25000a2ac414781d7057e09ec1008aab0f462334613834907ae1dbc09f815311421cc412a864d04ae09442d0838d0a422ffc2768b1f1616073c4cb87f90eba1792613c27b014e040a0ebc27b04020c6c5b5832703ae2e8432688a0984b30943948a07132d30965558ab104021e8c3c2836504f62334450873104aa095c12885a10a422c7c2828b9b07cd2d361b288bf169a0f92611c0cb019a1dbc3a98137827e04da610c53f15750fa61f48aaf085221420e7c1cf03ae21f460fc64d114117ee2828b9a851f09ec10080050592210c147840b00a62dac18d85fb03ae0c9c393864d11413076326824c9837302c11087849833300460bcc2d069230ba60acd211a66) (ReplayFast.packedGroup 6 0x1aea349c69314b50cfe2c2857f15762e6c20182f3006e108c1f342ff828e132425f850d0efa080417f80910a2a11dc1148227019e05841378b8c85ff16a426484bf0efa08043d18c09099e259c2868453028e281c612832706520c8437385a906420c9c326832906460bfc10084c9097e102c0a3864914de299c2d28a9b097e133c2868147140e16142c4857f1842001c1358591125224c452d85dd157a0cfc0f7877703552a6e23b828d16a602c434585208dcf11c4236815b0b1a16145108785000e09ac5378a670b4a165c0d781ab00861aec4948931120e2af44e086e68a2b16142bf8a9b0afe1614191851514412a6e17d83eb173614565e4826b0a291b9e3bb833e8b2f031405d869e8b23295435d85970ca60a040de85b881fb16a40a38baf01fa19ac04885a9188e08040a385908a0f141c32d8b9b00ad164626484bf099e133450389cb0a1a259c539856b0aee2d1c61d8229044e033c4a3816104de2e6c00184dc81fb16a40a38baf0b52051c26484bf0ad612fc61284530b52051c26484cf099a281c5a38c3b14aa03e42c886e70802015c179803701fa2a6a373ca5512ba12fc50386bb0c4a0bcc1f786531322311454d4591897e30942648c3b01f22d1c59d895d0aee133c2668a071396143418182ff06460c9c5b68c010e522f8c326822d0f7a09ac13786e70b223082623c4c9097e1a145e78b468bd727a44ae88690bd52ebe26484bf0efa259c2b587a90f562d1c6058bae8d2720242f2459792ba29544ef89910ca515ae4b38a730f0a19242c6846c81fb15dc100864d045a09ac13780fd06d61a4c62387bc81fb15ac1f385970b2203f2623c7290b6903f607e8aba988b1ea43d5865f13bd309e6208c2705f5310649786270d7530fe09584c9097e051c2384c2585f610042298c2505ed30ee0a3857708ed30d63048725134d16a655884c9099a16742d44b11909a26c2022c0450f6d15a6558856916221582619caa708260f7a576c3e115da0f9a613c4011849307e3de876e9827100435d4c118e3a26ec5b64b8d97362e32600c2010ef92f8e5ca8aa697af026c0824bd588020bca09ec13d0f792ec653e8ba0972b00dc066802e809b00dc0264b47828e15dc2364b4384ee04645ca4b3382961ef2585c38d06c2103c1038b098ede0f7a484c40f0bcd0ff616b859f0c720ff446a48e588e224240adc46d02b611c2229c3f711c90e8e1d38bbb182e114c3fe874f0745282e3108813141506b65548141035a02e41164afb82ae2a7a54cc9670e8d29763f3845e94131ca43b249f992ce1de24dfc7a912ea2f0a48bc4f30349222e07d80bd05b1220603e805f1685207629088ae882f105c23342f189e60bc23e3c14717ad1d3e5928dee8e670e9c688881c8e1734e438546b39562259c3c8460d93e2276a2b2c6bf168e1b0a134c349122e17c2132c26904ca0b622afc34907be103c55343fd8c3606f40dc8b9f09e60bda1d6c13d11150e9e68282011a0d08866958d3714b9082e110820b0f8d0e3655883610b3a0b2a11dc03d05e9071611d8173039e2ac461982010326063c2ce8361074e171c5558b45140e07144cb87290e4e30ec57488ab137e0a343ed838c874f073c55883610b3a0804165428d95562ccc553423b98260eb4619828d0476073c55883610b3a08042e384390abd08ee503899704760b5c4e9828510a10b2e55885650abd07b623a8afb08e1075e0918104839f2aac3cc83ad155e1d3c46181d7168a138c50389970476291c4ef87270e520a341008c13000a167c0e78dd9110226745db834515521d6c04881470fae2c24138864d064e01442678b0a839f2aac1d68aaf0e9e230c5038997047630442cf8c431aa61c9c69582011a0a1e6468b881f0c0a208c1e38a47180220541dd8d111a4634dc6a58d5f091a132c0eb8a3d1e4222fc7208bbb1c5639ac1458e05051a395c79b8193031e17cc7678805105a17bc41c81ed1bde210c58e8ae91996079c4558d0f1d7612f40e78b851ab61f9442b845f0fd2378436d8a990dba38947068e391c46393471a8e631c922e4c72f8aff16e23b6c7618eed1dae204c7748a0883db3b3c0c9818f0be60a3472b83ad155e1d3c45f8e411c562eec6a98a07132e1c9c69582011a0a2aac3cc8d17103e181441183c706ca08ec5238c01102a0eec6888d231a6e352c6af848d09960a2c7028805105a17bc41c8dfb1c22389471c8e4d1cc639ac5c9851b10ae075c4ef88c3168a0b8c51e8f2107fa1ca46098f370b3e0b2c55583ad155e1d3c4618a07132e08ec2cf879903ae2d142718a470e4e1ca4100800501220e9c2e085c509ae1334584864d04ae0c9c5858bb716322ec4554873307d607b21d3c3ad155e1d3c50389970e4e0804555879906ca08ec5238c331186075c5a284e307fa1ca400283e707be0fac1fa80911556167c584864d04ae0c9c1d38aab099e2c2c5db8359163218945548aa705ee06045d443a7874e189430c86b3034e2aa43eb81ed079a14345ea43a791aa2f8c58542cb868a0fe4165892907ce135c26684d3074e2aac3fc8b1d0c1a1f5a1d3c1e71a1e12f46ad845f1bc237dc7068e231c6a392472f8b710e2a3b6c7768813068627e42ef88110dbe3ba476b8ec31d760e9c4dc8aab04022ba45758843062a183402a8c2698231d3c1b28c37154d2fa672f8be897c7)))) (q (q (ReplayFast.packedGroup 6 0xfac1fa84010be2132425f84cf0f0a169402c88370ca60244113806989be143428a4059954e029c20784c9097e133c2388c3f008605b4124802b0469010e5e488e504ee0922003c0070fee16a43cc87ca800f010c00387f90ef9001e003804300b6051c0348059097e133c0d28365099a0bbc5768aa680d312fc267812d03561fe43be405b84e21f2a02cc043000e0d940a384bf099e016c57781a5006e016202dc0430b52001c45f8b7506ca051c25f84cf00b616142bb857f0f961fe40d58069101e2d2a034c0690b4a1aca034c4bf099a14340678217018a092456d405b899212fc26784cd08ee05e4396822d00ee05843be87f903560144069888b05b2033c073816b02d20ea202cc4c90cf21aba021c4c9099e133402185a9000e230c2dc8a31146e28f43d187a904022dd41b28147099212fc26784cd140e24bc60d88cf13be01544f489f108e211b40ad858500b209c43ed81ab00a202ec0d986390c522a9c214840f13961abc4a781cf0ede0b6c3de82eb0e52079416c4059940e28dc3d48a31147a306c4ef84c9097e27a423888cf0c3628c451b8365099e1334503862913961bf43eb81cf046206da021c4df0b521e8c00388c30b72080445f8365028e132425f84cf008609c43fc87db034a06ac02886210b0a15fc02c84c9097e133450381c307a214343b381ef019d01665cf8055099212fc2668a0707a21434205805b019e2b9406280db0209010e2d487a3000e230c2dc8a31146e08041b28147099a01a42c2857f008612fc266861900b1010e021826b019e05a40744043897e133c26681a500860162034c2e3099212fc2678a0708da11dc59d80f904d609bc3eb83cd00d2128c23f86e50a0d01a64d789b10e520b243de88a10536058410a82d5042e02040b4806881f312fc264847708a605e4116822702c20cfc04882170802309435d80f9037a1b9a0f2c0f9135506de3ad82db139226ba0d9c50f036e06cc0f288a1080619341ef8aa701ce0a6c611462188ee05e41168161042e05ac0b48234893718845ed43a7874e305c24d451f8c422d5a281c621174513865dd8c17074e13821cecbbb182e0e9c540850312160e7428f87111cdd189e3108a108c0f18845dd8a1a8bdf0e9c60b8a228bbf2eec3fe43f3874e305c54083f28b2f2eec41a44ff977617ba245cc170915127660b83a70939103660b83a70db10ff660b83a70dfd0d465dd83a7182e2a0427f4343982e1f7217fcc17074e1c320ddcc1703750ad61d38606853b0e9c40f400b874e002c6898d2883f318841a141f78c42177a0f4cbbb1c4506be1d38d1081fb0e9c68740d797763892067cb9b1576100c1f3405988a6143428a840b0122304c1f340078992133c26684df000e016406b85a904e21fe43f987ff0fb6259c2d48147099212fc3d587a918162a7423685850b1a056c5a387a30402133c0d58a0713be1e144f185a50a22176c19780cf0a19035e2d48147097e1324266896701ad016607e85a9000e259c26784bf0b5209c40a387f9035608043d180090b1a16142bb857f00b21f6c0288a070f0a169402d40fd8b52051c25f84c9099a259c06b40cf9792033c55d40d78b220d4202dc50d042e016c17d8b9b019f03140f7824b0e521daa02dca21064203140f4869e80b3259c28781b703661e1410b85a50495002626484bf08ee08b40bc8161042e1432003c0fd0b52051c26484bf099e281c2cb82010f521eac0038c0b18122a74238846d0a22259c2c4858d181624bc0a38785133a169407481a50356014405d8009012219ac117825504a21934445864303ee03e407381f900b6016443383fc80b3102c1d0831b014e015401180588013189c60586bb14d6035406b88cf123a2eba003c0fd0b52051c26484bf099e080460480070122033c2c681af019e15fc2c485850b1a001c04882010b52302417f87ab0f52197c2298147097e133c503895d13be1e144c885a510a20ad4074822f153609440d4840d00120a74349440d95760cbc34988170fad06be23881af0b4a259c3c241af8afe1614074822f042e103411a803d05ee01840d74baf80aa041a54eca0712ba27a44ef4597899212fc266896706a216462c685770f010d46236889706c216f211ac2550c9a222c07c80e705ee0e841d48037046a1ef4211433f85f6015c07c864c842f09445cd805709b903a610b8b5315b5033e0038091040203f42d48c0905fe1eac3d4865f028e132425f8a0708da11dc1148227019e257452a8b3b02c2095413789df0f0a141c3eb89910b4a202440b828d14ce2a9c52d8729046a103c2ea82c907420d4448f8850800f08042d487a318120bfc3d587a90cbe114c0a384c9097e133c6128007097e309410085a918120bfc0a384c912ba29543c285a501d216245d5847701f21934114828d011a2a72074c5a912ba281c3d587a90cbe277c4c88a5508a616444288929056a1a4c40b85e4800f11c4236815b01d21634373833f04d6001c1db8639163a2eba003c26b000e281c3c289df0b4a2a6c35d8401125224c402b8597035627942ed433f8b1a08042d48c09028e132425f84cf099a2e6c4b387850b4a015c2bf8585184a137419f8abb0f7a052c19b82d9013e2d4a5d7cb9f03492a6e312874503491b9e25f84cf140e05b40b48bff0d3e259c02b803d00c2277c20081a70e8a) (q (ReplayFast.packedGroup 6 0x941a484cd15562a9c0038aa90ff20c2c022820103f616ac1e6840f014e0f7c0818423009d01160228a07000e2aa4555802506921334553840f07c60fd405384070d361fe434e84c9097e133c476850d06262f2421583cd04ee2d2c55d84030b2607b44cf830302bd0c2e55587a316b10c0e39485a6808b00941a484cd15562a9c2148967000e132425f84cf140e23b42868269082630cc36c8303155609a47158d531a562aa43b18c590376332466e87d9056a0f6407e8c151ab6117c1de83bb035e3494690870b1abe123450c8def1bf6287406b8e390e6620841e384cb105613fc1a48aa708261b6430284290ff21a7476783cd04ee2b845a5862f08361e6468b87e50fd21b6c28a81e91c6a393c4278909061629cc2d28a29084e2aa44f583c1106e0d1c119865305b61a9c35486c90ee60112213c15f03d90c2e79083e31cd6259c3c2864901023aec0a48b850a8e37641fa872b0fd6177c28143039212029c215802b009e0c2c21182e70b3e0c0c53985a50742193c1df80fb157207b2181c785027e02020afc3e3080e2e6c1fa8bc9096a057c4cf8beb0741056e1ce83511c821c6440c40c5919a1a7a022ca6714de056a012c7d1000e2aa4062892f097e100402b896715561fe42f282fb05e62e444988929099a0114190830306ca1b644048817004a2a9c0ad8a4f036e1f2c32682010a9e0dac5b089f7133d08e604d82d8836f299c3c2415b955217244a940c5800e2aa406287f91555035609f87bc818b0314100877c818b1df40038aa9018a1f4406a8b1d0c66291c37440d5940e27444e68c451555031606282010ef903163be87d1099e133426484bf1396259c0038aa9140e03141b288c511862dd451886fd038a2aac31987d70b721864118898b0cfe29144e681ed1632109c0db40c58dd2001c66483bd07761ccc0d78aa90ec6144466e8ce519f203f4692882118b206ec3ec82b51a421c2c3f784cf099a132425f89cb1d9e37bc3e88aab1aa618cc55288eb0f56357c6058d171a5612346ec80d50fca181425e8e6b099620143958ba70fce1fa44178dfb1c56117c36d84ff1c221b943f580d703d2177c71c8e371016393c732874d109e2e4c5b8851b0e2a3b6c42e80c50cd608c40ad86190472242c2dc40c5939a1d6c4b38ecf099a281c2f98eed18123c840628a0b0dbe3ba476b8ec31d761c3c408864111e91ba655387d1099e133426484bf1396259c28688ed000e2aa45038aab0fae23ac44f83cd1012205c4ce89df03da029c4678bff10362d4c39485a5132e26bc44589c9138a16340408907029219dc16d82eb0cd61bbc374815a92170a043e448f59c822d02472c6c505b52106420898091a321a455148cf84ae0944467481b9142095c46840d590360fdc06a82f291a3228412888cf97360cfa445cc090f09211e39087008e1f2aa44f5870e906b2e4435d481f87de2ada408ca730782251a3fec9c713511f760b88b9c8a530d8429447d195621324266836111a119ee3d0867a8f0f0bac455477f8e3a27245b6475b95521dd430f867e8e23271c3e8453799ba14da203c40707d60f8a386cbad0dff1a0c32746e792f62142372cdef1bb21cac4b2467b8cf6198a29bc3430a6d1b6620083e28d5f20dc42346938dbe282a315c091045d188632682468c2b256c16c85a99caa0efc72b456b93d221a44ef4565917e2f3a29bc2b513860e9a28acdef1bc637dc50b450f9caa395c4ad8ac70c81141e41b88490fa5137e0568ab2878b0f1416c447f8b4a16743244453906e194a213c629039d100e3d487ab0cbe16e44248b2887c31dfc3c382da879704ec22342658a4208d613887f90359085e69f82651a81079631581cf8c2a0b5a0d9c13b0f7905e61b083ca82db29f4216416b881e25220b4c1510f6505860a3808082b706a4312856517aa1afa095c36514a1011629b83e6806300c402240ff83921ae207cc9c1138a2af2074cc3505ad001e0038aaa81b72dcc1a240d3876a38aa067cc6d16ca2ff416c40c59d8a01644c386df102620440fc81f7128901a631c8b9e80b33b3c76b8bd0808720440fb40098b1a29942364007899212fc26685a9028e001c1a48a7f154e10a40408059001212fc26485a9028e02040038349099a2a9c2148a7f0d361a7410087a90f4616e4605883312762a741648b47187e11b43c285850b12169442888f5081e029c1f183a101fe0efc021816d0056193a02cc9090f01002625f84c90b52051c040800706921334553842914fe00243cc89090f01002625f84c90b52051c040800706921334553842914fe033c25f84c90b52051c04080070692133455384cf0402002413780590122103c1f183eb09be143403480c4819f24243c040c5979208a202cc4bf099216a40a38081001209bc3d180070d3a16e41008349099a2a9c2148a7f00b216a425f84c9028e001c1a484cd154e10a42b584bf099216a40a38081018a001c34e85b90692133455384290aee0d54492865308020bec1f18302818b16a4003869d0b720d242668aa70852051c26484bf07c2109c2008653106e2d1c2b54059881e30241f185f10f0a10041f585a50ca620dc02c40818b1a29542364009800e0d242668aa70b52051c34e8a7f085208043d185b9010208040a384c9097e15dc61d812b0011020604084c9097e15aa040c40f07c6) (ReplayFast.packedGroup 6 0x30262bb8568980b18e45db4c01859221345df4bfd881e27e228bce5f0a2d2fee0698516970f28646fd4b11830206ca571c76f170d1fa633587e88c7731bc31d8c6c879706041e549f98b3a2b8a103c59d040e27e227dca731621125e24b84fa93531c744d4495f84f6029c20786fe8d5f257c3574beb83761f625f1ce1108a12f6e1aa8bd787de2bb23d2c65f11261e92492cc290db917b67628ed71dde1b542bc81f908fa24942f684a91dd124ee5ea864d12760b625eac0fb05720e825e8ce4f1cc51db63b7876c83df33bc0f78cf083ef3ba40fb4b3d886615dc59e4bc58f3229fc5fb4b759a2e0ff43028c288fa31e3c3e8433797920cf419b425f980a097c5104acd803e20a604d864e8cf71a6c33d46438c8633ba3f7cacd0fd51e96390876487c333bc1f08cf08bcf102c2f341e5960a2fa20b8c69d02e207922f1c96b0f2a178a384c1890f4a1c22265c7ef09950f1e1e384ca8b2f1fbc41444bb878e20a20fcc1f90975125e0fc849681af035c2cb4b5981ae38ea228c0d71c7106be22881ae87770eec0d7448d9ac2123207eccfb01f91c2e0ff870a96630d845694a37946e2aaa561c34918652a6e5ac8ab08dd31ba455349598f322aaa317ca050c5d141e4ac85068d5f22f435747dd82e61f724dfc9bf156113e627c8a9a8ba317445584a2783fe30223d6c187158515ce00f801b166113de10087ac875b11041d640c189ee15ca01ac0c10069262627a8bc4833f05240cf4435886a2622162c34d0589113e02a844e81a7034c51346db8d522ae2206c40d0db52b763048b74920b18e4407890482272a9c0898adc979f20243bd46178c52185a07cc0f91dc9073e13880768393167c0e481ce830b02240c24bbb86c2272a0b6c72502d929864e88eec94530d8451440978196020e04b808282fb24c4530417b82fa05ec16a42ff85fe1b6a026c17d009929e63ff87f30bb927464e88ee2823b2a9c08e8bd68fdb2cec2cf45bb901e1e3c3f6415f94f2057a1fcc3f90b761b625d7cc2705ed29766a48a5c96872d0c5534ba386aa2c725d0cbfb17fa041a5cec991131a214219bc3370c99147e28d8b710e2a147a418c8310f912e5e0318226960b38dc582880a8cdf19bc2bd806a96f716740624b3f8bfa2cfa5bacc0b052a0b5a489cb89168d1fa648987c8856b0ad43f143879c560e1a206c40d0c0a1fa25b9c35516b52d66529878496af1b540fb4b3b94fa212c4b48ba091ef23dc47c8b7883cf079c07e41e99c1e07a259bc3cd0f110f164078b4a82cb09dc47e415d82ca057455d42bd857a0f12594c34b163b0fbc1f24b05974e38aa039c2c700e51d06637812318d907de2bc85ed03f21d0425d81f708f92bd63fb859f0f952b9e0f180708cc7198c16b41bf85ae06fc3b242cb95620d841654a1194222a9a563cac70db52b867718ee50be61b3625c84b70d99153e2a78aa685e300f417848439372210c4d843ad82f60eb21f4c40f07d1217613d8102806f00dc17b4387870e2dc23c6cedb0c4e21747618ebb0c8e1e3256dc7151db52b4e1a48c3107bd2b3636d8811158f25243f44ab988e22cdc2354aad9bb237bc3958402954b27245824833954e029c20785a3058e2b04052876f009e20cc0834aa39bee285a48bcaa9007e245a0bccab10b3205e2182c30505b12a763b789089503357c2464a6b811a1d622b9c5bf07ea15ca528c4330cb630ea3d8c1470f6128de4078b67169528a620783e48d031a044ed4a2399f203f250ec9d716f6274a052c4230149286e1908a888c87190c6784a179c1a07a2508c27b085517a60ff859d0bd10cde19b8bc88d331f6415a46078406081416a42dd86420b7228acebb143a035c71c8e411c9a213c5c28ecf0a2a181c0f48e551cae256c34c89271771282e5868244941307ec4fcc1530e6127463548ee49397103c3b783de938b1e8c5a5499d84522bd41154981856a34824bbc97713ad259646b86830c99254e16489a692930ad43f249478696251629c83a8927702c41234935901e2d2c3cf87a10c12184a47ace551cae256c47a493393f22ac2492c74103ed1c2e2ce870a923b296c4ed490b9bc637da47ac927126923b639488ac91a3282412348cf8fca30a244fcdf71c92222e70681e91c69220628a81e890670c6c44083a090370ae4190831a902333bc6788a9105d60f823fecaab0fa3203c5a5479395fe3c8c3c947bb806e069234cce411c761f421d4c3a9074a0ae434c445f9ab6117a041c0830f751f9e01e832705ed1f46726884f10ca2e145c9885715fe1e4e76d878d9dda1b5450545e992da259c2f447338b0a2aea14dc2bf053501ce03985208ae709bc2b946e58dca07a238dc2fb15a60be2385cb89127d1c0e2bb814709e62e24236470192da255437ec4f3168d1ba606580a302051b2606f86788d5312dc25c82d88d4f0f344078a9f161a029c122467f92ba227a069ce371c921d340698e5e8c5f259c46845e38e061c6c38043ad840e0eb22d3ca590f2500d601a802e8a9f029c57345038e462e5a25fc577155912f65318a5f1579127624e872b0bbd109e4b38a731599100e3f585de852b20cc55a4289852a0a244d643d987ee0bca012cab114b224ca003c4cd004a0d240038ab112122a9a1a3cab106aa178a181c8450ff9076613b810282bf205c3c6404583b21ae2003c5090a22))) (q (q (ReplayFast.packedGroup 6 0x15e1ed895d1dea2aac26684c309a617042e280b307b63bd455584d7099a130c26985c10b8a023456f822d02920344075822d12ba0fbc3948085015610b43b7829f054601ac2f5805681d703ac07b85eb026503ae555808d15be08b40688149049a03cc2f58132816719a4115822f073e1ea42dc80b30cbe0d241f785eb0fba18e446a8aa90c4a04ec0d682f2816702cc0658ef50e5202143b78c9b195a0b245038b78816702cc13b80f704c902ce12680eb01e6026c18b8a21016614824fbcb4d08250ce616b865f06720bd4312863906b1267e31282f486732574502856a84cb288418b40b381660a420d6c2a30edd04ce1a483ef09ce0b5c3ee8639155206b46518cb881a3032c068813306922aac1e680f70fae099418b4133814e0932068c08501561484159406984e2257446588c91dea0d9445f8aaf07de2bb455584c309a632c45bb806911920d9445f8aaf07de2ddc02a8413169a2a1407980f70b7214941268caf0e5232dc50389a7193201244fb4069997e09c477a8aab09ae133426184d30b82171455783ef150a0f6c1a487a90b7203442f587dd0cbe18e465b8cb9155201a417981a705460ce460f40d19dea0c5418b82c90a42034416084470edd0346138895d155e0fbc5748a07137a2de4394899f0f7a1ecc3b780d105462884099837e997f103c5a64cbd84d631d42c08a2099771f74554826b18ea16045104cb985ea0c5c312865f11a932de55782a9151203d607a837e996b307419b8a8886f30a8c1bc49c5938a2aaa5b5c51116d532ce553841300a60fea2d6c43111fa16b23e7c5c10f9d32c655587a307890ade0468228844b0234112429f853e0ada657c86f176d32b6151844484f309e408c8290995707fc5e4822c8f73104c3dc4ca986920f921bec08d07660df2653caa90ff20f02652caa7083204125afc2c9111a0c525a7c4e316bd189e79087150f3a2d3c3134ca38a4204d4650c08d13390e7e2c6857b0f210da600a800f06d216741cf46c383521b0c35e809108020de234cccdd155233243b186988bef25ac50385f685e30c9c17842c18a120b0418a4c9f942a2de2273c7a909cd150e16c82ab0a8532767308b7099370c54027889b05a90ace18c83170092013c16c82b305a9326642585b905c60b5415182c28407094c1014baf808200a408249ab8a4226aa31ac2710ff20224463805086831bac5d7433980c218d219bc25304aa0cdc19c834105b10aee56b82d90a420aec18c458b89d6005c00c858a86570cac5e44c9791460b6213ec14d04f9042e55381110215325605782488ceb209c33a44899012205c2444c9384d608b248dc723123519760a3865c96af3b3c7628ed700b23bbc5ab459b8b362ac2648c59d151d323e151829a80db01f403683a4991b25b450389d29283347c1108d391281322e39487270485322613882010f95321e1a483de87070abc1c14a8d88462a32642caa705aa1dbc02783fa82d3196c033c2d90c9a05a2032c06500ce0f7a641c5c70d1d32062878be885ff34ac17f40f981f23b8a42ecaa70142217263fc92f0a6131f6218865b127131ee199853e95232a443b18aa8817b02a408140b1817a02c41224731829a1cc263ccaa904e2051c0d24a8b87de2a2a63bc5a5014e1a0a63ac2010f322672441c34b110502e65538053020d02b605680b9048900ce554826d006531ce1aa8bc298a3005c00c801b0d0d2ea646384eb09b1166e2cd855a894f0514253846e90ef2ac452a8876826f2a9c0298ba918a2315c50881370edd314621d8c5098e322344d84c6b920e197c50289de987f23344f98c3e98c30514630846a90ef21dc3c04c4d956214d46264c6988022bb2633c13f0c7d2b762938adc98cb2ab44034c63816202ac55c40b7816e11b2630c0bb0162077262fc31701c60c5262ec20115dd316e2dc878098af0d7c14d49f38642315a3fdc1ff11ad05f64f9817c882f1934101413586420c9c09a43318c9a0cc45e4427d82fe22140ee42678ff6099a12fc27d082d04d609a825e98af0ae418e4c558e522de2629c2c9109a2daa5d4cba901ba31465538053087a1dbc508410f8816014c053827b0ede043a627cab10f3229645c04ba9954e014c5088137175131165028c44846f08dc11e822c989b29cc347413783f604da625c7f912592c8e31f822901222f7a496c59f0f9519565cd86548097012c18b4267925a099a3dcc76f07c91e7655888bf1645099e529879c84c727944ef425b84b62882127c7c90f7217fa09ac26704c60b62098c131026a1eca101c14d049d055610181548b2b07fc2ce855a882f165420b4c49828a0b625f0c59d17c1311e29a8ab4984b094c612454f954e10642a74c3f8d3e30ee0258c35864e2c7a619caa700a6167450880a7184f2b043b74b0988262c22612c1450c7d219e4b7886697031e0c5c0878098472ac44ab8778891b35242464c2192da274a60dc07705b1304e7248de3182525de70880d68e3f30a438f8b748e0b1c146ec477b92ee274a2efc6410ef61a520dac3f715d9063e2ef8e5f036a063c3204aa39bde1cac5514bd78a462f5a60bc08305a9305620780c307c91fbe2cf8bf68bbf397c3a685a90fde177a44fcde1113d304e6fb888a88fb13940a3858908ed07e60fc847c8217027408548e78592239a2b4c58d14b215a25fec36117f9) (ReplayFast.packedGroup 6 0x32c6207835f07bd1f0e55786a30f860ac40b04b6b92ba1ada071cb6b0826014c07185e0995b33743b18c88993725045404c558b4a152c3c54c3f84ea09cc3b44945881630fa1d4c539128a16941d4422f845e1f92572c09f00de09221d4c3a9052e2b9416482b918aa3072070c2bf01c20a5a3ffc7f30ffe2af2316ca0713bd17762ee862c99330da4104482d95521864522415588960552415c82b105a1d3c6fd4bdf90d221345418bde86d3106405382bf06d11f6660c87d880131f241588008992f16fc2e18aba97a70d845df445f97a6117a182cb650e820c143694c8999ca288a22cc4591dc532162c48c249897007c0108c4a91a3235c468425f8b86097a467c9670e8d0f2623c864c874b34dc6a540bf82360f2405f407f845e233a037c06f00fe0e9263cc5a518ef255450389ae87130d2c1c44c5b881627ca625c40b0455311e3d587a9178926ce50389b2988b27ac4ed4c3d93d6276a618c9bb0e3a175260fc2bf113530362d2859d0f2114a62948ab09813262418b4237836604ec11b484392ae210a5f0c15311692f7e53e80e98a6e03a25e7c2a90e352f2e2d289b08a7b094c29e4bc58cbe267a5d9c1451795251e2058946922f2aa40a38916935326a438e8c9f08e92e0650389d296f716342bb820c83af2a9c02381d68b5f16bc500c9071402276a2bec90713b50f3e27a84e313b50dde557857d079e0dda5bbc2af0dc1234e557834b11a52d8e271800709b12d5e6058a409683102c1f341a598822f7c0d24b3d9562259c278406980ee01a2599c139166529ee09f8a7a96430b5c4ec8c04960f13ac61c461d8c3a2aaa32ec2a50cb929c62d18a708f772aa42758753028e1eea047c08f155d2b7e1a7853907552b661e6842a85370a9414d4a8995561fdc60387ca8eeb10cc47e84728c531dd43148768935327244d44a8392d20a52308c967140e276a055c611000602aa52bc40f165124b64968aaa94930d7c64348779562230c43b4a2d954e028c5d6413d85aa1d4c09e4a1f814e3072509c3611785282e50f82d893ef281c20d44fb940a13ea4cfc967140a274a452ca0b04850ca645283590652267a2aec967140a274a189c2010ab90c461898311020527d65b883b51cbd15762ae878a8d5f21c435741db8dda03e2006c00f001a015461e81da84f307fc5bd426184c209e207dc0ef01f611aa4e7c2710fad27061a48c3107c926566188ca8931f0e8c5a045ef956216cc342422f983208ba15bc589056d0e9e2f783a7155124d616383ae894f2f7458d84a69237106c5e78c0c91ab108c4e543ed8aee0fb455841af835e33bc1dd83bd199633245838cf091831694541406b8fee01aa44ccc09156122460b9891a90cf24d4555482983fe263a0a7c14f154d0f161e28aaa9007259c62247ef98962aaa3f4cbe115611f460c38c468f4b1fbc555475591221e920b8c17502e10df61be8aae8d3329cc63b46938ff231e22cac595156119ee3f48aae8cd32f14555415f9426057a2f6c5ed16ad182e3e88aaa852b22f414a4427917e109a2f5cab10f222ddc3c045b194922ac205ec3cd0179099e4fa82668ad72d8c555417d900605f22b3c8c310cd151e59e8ab08a6f230433d40ab81563952292c3ef113113c62788ab0888f171c5ed441182ea06245588a730c150f6e00d801715210076010801d15210ebe2d183a086ff2abc15483af06fd0e4e553827b06f10e3e502856a871314e414b406988e601a40d54379954e029c5d6433991560b6c160c84515d10a9e0a382a6848b00f412242b395ae31444148686854f13cc2eb429f86f22aba049c099012509964e089ae849b2aac31985b91895091619388ae846b281c4ed422f8a6e1a62115c5210445089662d8ab084470c6c56c831c841b2e0455841d595561e645fb415d8b1205720dccaab0f321fba0aec2a70cb9053e2098c8482673ba4790869281ef205c2b340f3811207f411340ed87220e4c12240eb84a6077c3d940e58d522ecc16c40d184a6053a059c255044902ae72b895b071102162e2841107cd015e02b8aa680d71fe411a8c9680af3bd41b288bf155e0fbc5768aab0986134c2e38b7700d6257402b879914ae1e42035caaf1dea28fc15785890292051c4138547156d01a6028899480af3bd41b288bf155e0fbc57684d300ae22fc557806b042a02340448223041a01a2035c40f12ba09c446588c91dea0d9445f8aaf07de2bb455584d7099a130c2e085c519622ddc5a68ca9150a033406587d7191228b42dc83cd00d616e43d48ca91dea133426184d3155e015407680f3195e021402381d5196a0932042ccb70156015419b80390a4a09340e28729140e1da44d38c9906460c940a5808505b208a417580bf02ba262c1358aa881570bd43128baf11aa193460e865f139e14943948953063101ae03587550c7206e418b8a45026a32f2035c5b90f5209c477a8caf19720cdc65d8315059232f45548b190c3227ac4e78a450b621d440a48b790582111c16a405780ae07ec03588bf06ca2abc1f782a311360e3c1bf406b8ede103c5a64057919623241b288bf155e0fbc5768cb116ee27dc77a8aab099a130c26985c10b8a2abc1f783db0692032c02b833700d60ce417386330ede2aa4151889b164200f41bf80e50c9901ae1298255062e0acc02a804905ce193416b8caf1511)) (q (ReplayFast.packedGroup 6 0x213c4a789b1162e2cf40558aaf1c5625e4731880b1d7612c466fcb931cbe336e5b8862699b30d241c94cd7954e104c0894cd58b4a28f2669caa7014e00aa668c4e3182d10ae553804f08551bae19086ea84bb027c2c9825d0491305e19082ab05ed2e2e55380cd17152ef61db88b0961b05dc0c387ab0fdd1f5655881ff0fa90f2612a865b07912b2e1e685e48e6715fc3994a41886207b2512c4e5028e07b4235896d0b1a13c2511c7f915521394349499984e209b435d41a7910a0b6402081a69143029c0648b0d14490e561ca8aaa90df274408d85fc90db197c4e9439586c209ec436820115621ea43d5835f00a6106409b8bc510de0d841a58aaf04f624cc4668a0902a60e544508255045521be3b7842a90db21b4029842a90db0d84558896706962abc1af876f155624cc50985a514111f864b6843302d903f63f08a2301fa2ef43ec45c98c7a150a18ec5c71889099e0b38bf4807700ec457424d84ce2abc5658aab148221b443785b916962aac2dc8aa7030a09343f7834905ce2b64027899884cf2b2c555862f099a259c2e085c50b8e04dc3bc8267140e2904436886f0b72320c2d28a6f14ce29cc6688aa7014e2b04353831d0e520cbc2e48c170692093218ecaa7014e0f34205824d06922b641bc831c99a32aac520886d10de16e45a5431d809e19e43278249063a2f22667cc291522252264fc2b50c0a2fba3c6c7150f19326e205801b05720e2264ac40b16512b2e4f88610863b0ae418e4a97954e09ec54b473994aa266c56546cf80a61d92300c7f90c01147e40c8b930a3d19f62cf87f90d9d0cce16384190cf90cae19583330c990cc62f287390ed50cae19583308e971d2c4c54c3d8376270c5114b1b8fc6088233ec67d05a9119e3ec8948883b107423342dd85560b72237c473163611ba60fcd2b0c0a34cc24641bb8376288c07e8bbd17d5306655f8ce501fa32b46658bea8d570a7435543c780161f8c4108221078d122e55f848a88a3384c2284b599c262d6206bce1301ad28667088b58905728644154c05943237f2402c80510552fb64028dfc835f06bc6914be1835e34921ddc3bb1a451f8e1dd8d2480170eec00543a7874e1f8a3f2c3a70fc92f361d38d208fc330643f04815983220520ddc1bb0fc12d560b9818902ee281c29d405f8ede017a448c18911211fd63fa8aaa93ff16744ff495192e225420e3c969038d097e28e825e94f707ec53d4a8392ba30f23eac7d5156121de0c38876871f25541c74829886620a20b8c17302e1061606581848fa305d43e84013801e004a525c1fb17c100c60668030862725b418949cf8692273a435c86d1505218e4358c048feb1a743fa46ab90421aaa1e3ca81078d1aae64d83c6877b283c35541e783ce354c25d41e790c6332c1de83bb1496079c0dd8c5890c7218c1dd88150376316256fcd2b0c0a208a431c00b10c6348c4108d5309752afe0dd881490c7354c25d8abf1556345c3c78862874b34ac30283a48dd70aac3754abf9a56002c30288229497002c6928820869b0d3460f4a3d8b1a15dc2d84a3993263aea177c2ef1bb128ce1e58a709423255c60649ff8b4a1aca4e2cbaf17da068a4cdc1ff117e2a9c1b28bf913362a9c5198a39117e0d9450380a70b3a2efc6458952813b2a9c04e806d0209266e51e83cd1556059c24a497d86f2150a1fec34915dd0bfe1fe82fe830b0d5c0c244ab954e104c25549518e462a820e3c871156903fe0e380fe90bb196c35484fa8e6b203c4e242ad855a03ec1bd471f89ca231c26c45f98e4617e2389c2eb13a11b3636682da883728545e6841b05b518864be899a8bff2abc15783550ce912fe22084be85ff1c7c17f43ff855e0ffa255caa700a62172240c9e50e69059e55389ff02cd0e865b287410e261b4a143c4810f6504f6463813c8467008456f416784660d242af8419014e16741d0869b0d3a14d41b089951586059c20085c70ab215542a285c31702281c4ed8a57169a0fac27a8aaf050e28bc52a8b4b079a0924015864f17920aac2554287955e292c3ef85b9050217fc48a89510756253c14382b906da1ca40018620895712ac23a423386921064053859d074208cc1a485c70bcd08ce4b38a07170207fc52b8a2906c22f4c200868317f20b244d385f70e521c742cf821d048e2a7c1408b4b145e07143268233157d157e553805314210e861d08aa714ea16945aa8a35014e0d842af85590f120f3464a8a9e874329cc5538a750b4a029c20783610d062d5451a834915a615643c483cd00562b9416c40ef857203bc1d04c178ed61da402a8ad8927f07fc49f437f955e0d2c1bf47d1831216cc3e84ad586921f5a176c2ed05d207b2551caa3164a285a196c2bf0edd0c76196831c80bf108c60b40398072017c0834935954e02740368ad48fd72a9c0538419021a01f449a459b956215dc21981ff0b351f3e3938c9e83d3285c0f4874f0fd51f060668aa68c1f08041e687c10d3d004e009860e840b0814303860f854a1c0a2c3caaf0112183a1f8c58704de0fc43e74ccd8b8e1362663c521063127fe3d1880f1695278e4ff89e313bd33160e1852e99872a9c20781089983395448f8e56997f37bc395882e95bf006c15c8ade997b0aac16c43b983ea0ee265dc64d11a132e62bb859488cf09fc2334cb5865a0caa202c40b0809) (ReplayFast.packedGroup 6 0x2ac4539879a856b0ad43a64495954e103c4414459892a2a9a0f4c1e91c69115e771845913a2115c4134883954e09ec4a5449584f612522e8cd2b0ba109ce4268a05136209cc216403b864e00ea436c7950f1109f613e82d8869f0d3c21f8c8e89572a9c3b784ab05a912f63e48851125212f200ac01517ad213e50b8b588ff70d243e546bb88262e8a1adc35b0f7106d60da86ba8aeb0abc2ba88268f1b2e1c3c6474f9bc20bda35dcc690d7519c6502886c8bff22f40e345d193021d3a2d3c981056914660b387ca898715542ff43d587aa24ca260cc870f951256553840f040e1dbc4a5445182fe267a1eac99b0b4d0bde6028450855b2ac45238c4e83e7171c48440dd8ede295a054c0a70b3a1fea04ac44117cd018616384190a3101760ff85d080a30ab455740418b4a18dc34f402d802e2b32014ccb91561006e00d803d1551006e020806100522a9c5078095003600b40288a0f098613d44eb405180a2135c4e98aab12e625d41a480a7138a0f5c1e682f5092a1eac590402d941e025455880a903fe16741b085770ab5006e55582f70082025406e805d005a00a42608aa900a2005c00d8041110a283c04a805d03e600b40148aa707aa18e43b383cd014e0412260c349154e12541e680a702090f563d585b9177a00040c0876e85ef02545588a0f015207fc29440dd955213d42758a0f13ad02a64b680a900a2130427a89d4815325b426a89d2812b01040308029154e21a404a806107ae22ba04ac0a9109e014417b809501ba1dba054c02900822aa4434887310e2018444182e70cbe13cc1a48aab05ea2c5c1ea8aaf113216e433880a91695220e4348aa715521dbc27982a505ed213e4b684c109ea1ada054c0a9079a2712020c84f034500a601480410346213e2798aa8808300b402e8106805300a4020810680672aa416a88c700650e0e2c483828cfb196c520417382e605d433e473992ae1ce461147cf9a561814563426784ce2aaa376c6ed0be61bd407c478d8e562f8a3a7cd330e9b18145f7407b954e026c03d42fd855e0bf2368cde31bde22046fb8e3516b2393c42784b11cc63994367c7191c82392229cc3cd101e09221dcc53906960eaa0f7ccef19e207bc1dc8a908667142419946539bc22fb2324c0550d9d04364d282d680f701ec086425d8a420974510416b82d62a9a2ffcaaf0aea0fbc2ff40a381461b4231fc40107de194a300cde30db9177e53a87ce8baf0fbc441451f8fca25245b28642847308e460e45158c022aaa24dc4eb1999034e72080d289172ac44648a2a880725dc19a80d6853b03f46568cca8173259c3d587a91702197c14e80b918a22a9a05cc7a301720a742d187ab0f522e0432f840b043a122c1008aa7014e2b5c419843702ae22b45038ab3116e276c1e78b9d07910a762458e2b0f561ea45c0865f0e5637bc3d187991a2e0a7456f8d531816376425d882f09fe39ac55780b91c820d243028d2b1d9e059c7908a0713b6126c0b38f21091638ac3d587a90cbe1cac6f787a30f32345c14e8adf1aa6302c6ec84bb105e13fc735821d155e02e472087df069218146958ef500060f6c193803b188620545538c590abe0eec3a0874f19ba0e9468f83431502327c4a48c0f0dca30a45f18e350a2a100c7268e490c92279c4f088070e9a213c4328a6f0bbe147a24dcdef1bb23bd462c855f157e1d3c66e83bb1282347c5408d33181e2fbc5f186e51c9a38d442788651c922e4c28d878d16e2397c3a6895b0b52126a01dc3f70075126e55689d1152230a424d89491d762fac4f58cca89170d2464a41af858e168c20c8bf0831f0b5445c813f0bad02e63cc87a30c0a354c6958d1718b202e466481bb1a3e34cc5f78abf07760e945408a431bb237846028aa9053a2b7c26588050f52167c4648e6b06921eac77a8a7302ce2f146f786e50e5637dc5ac8977031e0d2464a418f955e38ac38c86491c6a20ec75d8e4f170a398c5c9862716e2397c4058aad0abe30a466e876317d6252209cc253180502e61a480b902ce1e7464a8aae81a3095465040b98f521eac5e287a90b3e212c1008799028e29fc3d4859f119229cc51e81af0f46290c1a48001166a0aac326863f1886354c68b8c59157e0eec1d28a811bb237bc607872b055e38ac5f18aaf02ce0a7456f84cb100a25dc55384131cd618146958ef50c22034475d87190e561e8c3cc8d1718b22afc1dd83a5053a2b7c6a98a81099637644028def181e25dc5f1883b170a059c0a387df06921814695820116ca2cb424580b9020e30f466e80551a3e0d0c2978d330e7a2fbc66586e50fca38d46148e4f0806398c4058b93031e336a068c9d105b230643728bef1a66347c068874f15d201342558885029a0b5425c81390f65306675d8f2109363b3c2d18ad6966b2a9c209814709e611b42358b3515d21aa425a84af1686026c03b8b2d021209bc13f8b8c948729fc3a340d1902a03f46648ccb01a232b23a7ccdd183111465f18451066b1d3c6fb41af8f461e6468b8cd919ba06bc1d2829d15be354c54084cb07b639ac3ef83490c0a34ac3d587a914fe167c5538c590c2623243a08c191bde32fc68f833519ae01242098d331886041c01c8bef068601045c3894912ee30a44408a190e8e104c02480191dea2ab46288e37062e0c6c7278a071312290c1648a7302ce))))) (q (q (q (ReplayFast.packedGroup 6 0x219a386c3cd154e103c053876f0e192b863d1880f16950ad662c8c9f056a31bc6368b650de2190a4fdce6b183124f67208e4917e121be49e815e88cf2aa4664876308cd1b1e7208e351c923b3c75d8bfb100e30bc42d880d03f2010c36a8eed130e3b8c7728ec309722724287841e824b049443746bf8d8223522f9c8651c6a39245d143af8be6076c07c866b12521afa15ec5a3014e103c56b83af164e0af442846658b4a167434743c9814e19945a2400d8b462b5c36083cb0862029c27183c905b2234402f8183001918f63d487ab0ace2c82278c4a111fa09ac6554471889a13c4394858d0cba04f20fececf1d7630bc47a811b95c22dfc7768ec31999006e51380a7081e39041e68aa9028e138c507868f0b4a1a9c394863d06ca2efc164801b014e103c3418e411552138c1a4811b190e0de408484d70dfe01b41078af08037016c00d86ff03fa07ec36380cd0ede29c43a982a50baa11c44e489c70d991b1e34181090d8e01b426b8af08c7b289c34785a5014e103c554814709c616443c0865d0236016c00d863d019a032c33c87530c9e0aac0b0463d91ea016c2c88a271d7604244fd8c7d13a23b3c7358b29172638ac6178e351dda39245f48ccc8237289c053840f09c63aec1a48e6b16520de40848b931c5623d471a8e4916fe3b0c5bb8987199a1054218863d0a8624e45a189fb04de046c47e4ccd9d763b3c5708ccc8d2f0f3434b4ce3905a0b5a65ec98510a130664058b35172632f438c883b16fe306265ece411486201c5c28c9d074f3b0c1d34c19970a189a5f8cb3517262fc45ec81f697472e145c98c2f10b62f344068ee31dca125c25c89c90086143c60c48bd9c82290c4038b85193a2e8a17fcc59154e310c48c88231c9238d417f88bc9453138c5b28741197a19f217fca2905fd32c665888d499c30cdc38d445b9dc62ee422d8cb584aa0ada5f9cbad05b1147e621851f12912f3e7768132968b1dbc1bc48eb8c0a34ac68b8c430f9e30a428fc9230fca147c0c986d28e2b3b145bb43a796ee1c545e742b58e9a0ad44e183a690ef27ac4ed48478c7221da1dbc7a90f5602e430987dd076d1eee0fc881900b232d2018c41500611b8655786e107162ca200ac015031d1c86403881910b116b660c8042858b061416280a717e60b522c3c58710e62d12212ca0f101e23ac34d8a7f0c26276c42387210849161e4a885ee8ae703cc3dd40bf955e0d5c2c340b38b8a00c61f884e50ae60f2c0ae81470b12061446382d5006231f4326809b011a02cc13580bf0b59336e1da8c32853b205414e4cd99dda335e7618ccd9dae04ce57f8132987b39041da8c3c88ab3b8c4e88455175532e61718a46996b1b7c0214c0d892e1b946064c3d907230f242fc80d10bd328602181f883ef30bc77686d510762dfc5c28ec30e2a3b5c0fb43878a1e0e1a64dc81910c1323e02c86de9407280c07e4a619dea1b523c9cdd90e9e1e4a19ec33d00e127c653086d4920727ac4f884f50ce90cee19d8bb912052dc675d8b70987b2e1461e45c989e617223c9c6e50f25322655380c319ad31a61da8bd790762f442588bd6979f20345e7485f90be07e2619c83b17a22f325b8cb71130e1b544368c3303f1280e5018c888f2738d441f8e49170a2cd43c94c4b9c921cac445490390ae2f8c481479390ae2e4c3c94ba39d861c545b88987101a2e8a481ca251232240c0fc4c3d92322f5a481c90310d915e62bc8043092d30ce2bc8c2390b62bfc2548ece98332dfc36a8ec3130d303671a80431c921b545bf8eed18073b0c5b84bf1907e39245c2882317af215c5c9880d185e2f3e0fc8eed10bd2f365c28b9310ae30bc4068eed1747125c42fc6d50085107e72f841e90b3217c77547158e2a21625bbc7151db92bfe57f885896e32bfc76e4b359c9e399241fce4d107d208e7268e648017002c411482180162082406cf211019204e790881280873c840214a259e462032436cf2300850436304810c834f069c55442998532289211bc1fb046d1db64368aaa801f003c3b64b1996ee2aba2bac575155d0cae65a832a961b008464d4a7b961a2aaa448c177112121de34e8b188e6b0d4c44d405d80ba2ac220ec5a1083913a639a8aaa874f2b7c1d343f189d20fc221bc43714f505d60ba887682e321cc0b84adf81fa2f32566ca0713b52b1e27f883a85fb13cc17e46ef86a20ed440c46ed87de2f3a0edc1db0dde1bb2131c96704c5228613d88a084f309e4558860b11ad096e12d852091af2a9c1038c3290cb3904432409f87ea16fc1f3406f813e01bc46b48af944222ba432c865066a3932521ce41107e20e472683b51c561d3a19aca19066a2d6237bcc6f0dee31b250eca0f14391db655380a7081e1db2051c0cb014528ae1fb83e8945331bc63687410dee23d24ebc5770e0a150a4eac6070ac5269604f83b315e50f6601f84f3054a0f624c0c2b918950e4e1b0836510f509e63cc87f70f962a9c1a4839314ae09e455743d586c20d9462742798f32259c52c8c0d07aa1fdc553827b014e103c13c8c4f06ca1a0c542893505b205344524279954e103c053827b12ce1e6452c8c0d07aa0d8434182789297030c51448bd9bc637dc55147058aee2f72285cd4104b234fa24dcbe30e0a1d3a069c0d316e1110e285844302fe126a45bc36b1051226649a82d88f37) (q (ReplayFast.packedGroup 6 0x18f44ef89e316961a3c33289ed10fe0f3440b8a670c7600b41f983db1522190c49d82b905ba0efc33586a2803738ac7208e6b002a289c5548aab1aa633746218ccb0fb2345c14e8d1f1a5634cc5a288eb1bc63aec40a83bb1282307c41084cb105613fc41c8b8505ee24645c98ecf185e216c3858aaf12ce029c2a186051c6a39245bf87591d863b5c4c388130266125c7718ee50086271c25b86df1022216440c8807093a37bc31e8b4b0cca0f3400d80030c9d1f06503896710d218f44ef89e316961a3c4f688090bb51c2e7158d1718860a7468f88150776250460f88210996337466587d91a5634cc00a8b45105613fc6a98a271cd618147208ecf155e3aec6ec8de1148630145c2870b1caa395c4ad85a90d7e249c5dc8a910dba2a8c4328e35172639246178eed02663b5c76180d30eb20e8c62c470b9d7639ac7158d17053a347c40a83bb1282307c41084cb1a5634cc00a8b45105613fc6ec8a43170a1d3c6f08d53144e390448c8b930e1631623acc6f70e8207f2385cecf1d7630bc42d86051a5633746218ccb0fb22aa468b88eb0dba2a8c71a8e4916fe3b0c76b8987102604cc24b8ee31dca010c4e384b713921b7c40886d3131e21622a1c2010afa19945604015802a2ac40ff838c8a3f1b4c03f401589d20052217c4a708de29b425188fd165a1a24510842e897f048455d449f879a1922233c54307bf262450540159a2e34ac302829d1a3e34cc00a8d5317dd09d666e846681f733745548ccb0fb2147a00ac015174e2aba00acaab140e259c13a801501f62e044ed848113de259c3af81670ff222fc30e87d7154e28bc2448bdb082621441588281097e16e4171836b0e160f7a17ec03d05f90e9e41d8b7f170a0e9a00ac01515550cd615783ef11c620d200ac0fb04ea0cd45538015117e1fe434282010172126c3eb4015955e104c0c285f1019a259c3af8014866b09d407d8cdd093e33243ec8ecf153237646f08d17053a347c40a83bb1282307c6028821099620ac2de8a990e56259c30884f51cd6376453987631dea3aec68b8d530f9e2a9c36e8413142e0cd43ac8aaf1c5a0fbc5ad8bab0be238d450d8c7306a61dbc66d864d040204fc15b89d08eb339ac77a8ebb0e321a3c41d83b7170a2ab471b8b0517a2337a24fc49f0f8203ec13a8759093d1f0644e8aae8f63285c39547598ff21d6410080b909361f5a3acc8bf0d09127e0a380fb1532184427a87591a2e310c14e8d1f102a0eec4a08c1f01f62a646ec8de1180a09d453989670d1e0edc3728335117e2cf452780b91042132c41585bd0c2227bc24087f919ba1f5c62c88170c760d0c24f4759955e09a45d582af07de18741798a1b0402068461540f383fe2ecc0a380770a420abc07980370e0503ee07d8aaa8bcf0e8c40340fb8bce03ec1b0882881f7179c66e8ccb0fb22aa468b829d1a3e20541dd8941183e2084265882b01f609d224dc6c10b460f345538afb093515f6100867916960f343e0842a81f7168c1638d53095239ac0a38ef51d76259c539857d153218446f786e51bb213d45c3872b113a16f450c8aaf1c5622fc3478e35147a080460c8493155a22b43e783db1522196c07d41f183fe15dc55481470f6232ac0d181f10c99179e68b829d1a3e20541dd8941183e2084265882b153237646f08c050b7a09d466e8ccb0fb22aa45d38e2b0e9e127e6a9849f0bce1c2c553449f95322e9c5578719107622fc7158ecf1cd63bd475d86850f561ea45e286e51c6a30cc5e88ee31dca127c4e384b70eb11c2e1b080cd01961c2a3acc8110f9d03962c4814709e60abc23584b907de0bc43ac808d01c922762c4889c8fd7055c0a8842b0fd6214a249c487092611ca07dc0fb05b909d613a8ab10aee0d842e746bf9a2e256c2d4850b199d16f63958976893f3b3c7358ebb155a2e9c5828ba3155d09d662c8aa71cd609d46f78e411dea3aec68b8c43053a347c40a83bb1282354c27486ab150234ac65f86051a662fbc5c385f30b7a12a40d78aaf1c5613fc3c6849f107e30a45c2822f0dee1d0447a891917262bfc4068a99181916f67358e411dea2a646ec86e50e562e9c6f0833512ee2abc715883f0b7917ce1b0859d06d224fc2208b08893f3aec7208def170e378c4408335107e21942588e6b17263bd454c8dd9155a2e9c5828aaf1c5622f425486c684eb09d4558857706c2173a13ac275174e2aba212c7a308490c462d182c708160de43f5842b0622196c53888b902ae127a2dececf1c823aec2f9427584ea15f62d18aab133e21cc43885b90d822a9c5a583cd0d4e055c24dc6bf0ede10aa13acd531a2e0a7468f84e91a5634cc3028bef102a0eec4a08a81155639ac5078b251dea33747678967133e2a64449888d10e621c46ec85b9174e37845538c59169619947158bed102e2024353849b0e521da42ea89a704ea0a842de8e4118862464432895b198216a43208a17152215f437b89c28b7b24942bb8361165216f2492cc43053a347c6998bef102a0eec4a08a810d5620ac6f08bed0806290c7208ebb179a2e8c7718e49138e38d43698a17045e24924e1cccb07e5252650e8873146d147e4a489c30a3d2d163028d5317dd18c6001863119752ca62ce83cd154e2f4c053890901be024c3b74b27879a2a9c053876f005a322c5d68b6d0c9e1aa44fe4905920a) (ReplayFast.packedGroup 6 0x354c54086ab0c0a347c6958d3317de20ac27f8aa7082639ac00d8aab0ff21cac0038a73155e22fc38c8ecf1d76040c13a8c291bc60bdc41d8b85032e1004497892912621b645768dd915aa1b7440b8809142e03e471a8bd1172630bc4b389bf1dda29ec0db813318d63b5c55681e4832f259c0cb87230e3a3aec7358e2b102a345c1dd829d1282354c54086ab0c0a347c6958d3317de20ac27f8aaf000e1c6408182751852378c17b883b170a006c00a8a73155e22fc55585b1154e104c73584e30e561c647678e2b1d76133c26a868514f62d5c6ec86dd142e38d45e88b93185e06d40e38aad160a2dfc7618987199a01241938316838f2abc1b68b5714e622fc51e8aa709f6213432f88470b7200040e387ad1082237c0f682db10aa0bac3b78ba10d5106d63fc88bf0c3e1d6c33b89cd029202041588ab50b3e072435e419780362abc00388bf12ce2a9c2098015025e2a8455587f914e6281c267868514f6269c4cb87a90592212c2cf82d7062a186402a823111c904be5558a73140e1a144d38629109616e2081c015154e001c5398aaf117e006c0c18181032e016451e896d0c2d01660a3865d16120b5433c8b96805f37bc6fb87b0800f13a475d8e6b1c8238ac62188151a2e0eec14e89411aa62a043558d1f00361d8c66e810319921f6464f882b09fe1f3c6f182f7107e2e146028aaf154e17cc3028d2b18b23b3c53d8059002a354c00d8e6b0206337466487d90ec6345c3e78aaf154e17cc14e8d1f193e378c40a83bb12822a046028ebb1c8238ac355882b09fe0bdc41f8b8509c6181469580a7083231641a48ac30b6e0d8c00384d509921d4c20e804f171610ac3db810104ee0bbc36e8aa31c6a21941fa8e490bfa0efa003c007002a2aac1a485b7155e04ac00d8aa7014e259c2a18a7b1d7639ac7208e2b102a345c1dd829d1282354c54086ab1a3e1d8c66e810319921f6464f882b09fe1f3c6f182f7107e2e1460285f30c0a34ac20c8c590ff21314267841d01de1e243d48b571bb2101c1fa86dd154638d44328e49077e3b8c77285fd096e12e413b8b4317e5001e555801515860d8c1a485b7155e04ac00d8aa70832292405389670a8629ec5038ebb1cd6390471588151a2e0eec14e89411aa62a043558d1f0ec633740818cc90fb2327c41584ff0f9e378c17b883f170a30142f986051a5631643fc80ef09b21e2428680070f522d5c6ec840707ea0ba436e802f15460b5471a8865027e1ef47248729077e19240ec85fc80b318cc5ab8dd90dba2a8c71a88651c922e4c1df8c2f0eb23b8c772885b074612e44e4880701a6143c40c805881df0d245538419079a1f7c0778bad0b22199423a8bd50c9d040e274801500362abc55380a712ce29ec2a1812f154e10645248103087a0c0a081caab15860d8c39f83490b6e2a9c20c8a490d3a029c4b3854314f6281c27287f909b2136c286800701de1e243d485b9172a101c16f83f5027a2f24394876b0c921cf4081862d04ee090432f828317360c6c2ea857f096a0e142b7412f8c662d5c097843b087a0c0a097caab0ff21f5c1e684e5028e2a9c30b8b9516c60aac26c84db054a143446a831f025e06d40d0826b04de0a2a0dac5a5028e1fe411b8365148e2bb430c83f507d606d45e4862a846f28f411b431f96a6193c12882571736162a145cb9b115d03be1a48aa708320f343ef8bad0cca03bc327401b80362a9a03cc07914990586422828b0e21006e274801500362aa4557843107961424272841309b2060c45b870b01e3189c218850909ca051c4b38a730d0a2cf451e820102c224e45ee849301e2120c2428ab30c9a09540248521063d1c2e20982c71519189e1b288bf17f1185e35182a518ad15e675d8e2b1a2e310c14e8d1f102a0eec4a08c1f1042132c5548d2b1a66337466587d90e9a20ac27f8aaf0e3237bc3c6883b170a181447588811c6a2f445eb8b931dc63b9431384b7138e27245bf88110da6127440543038d46089e5ca88d48037005451384e9002a354c5548aab12ce2abc00d8a730d1e1ea43d58201117e06dc51e8a9b140e13940a380a7060624bc4358add1816167c1718caf0c36185c4f18055044e0f3440b88090fb6329455e86fb0d79089e3eb894f04e20db411380910f8610ec21e842316110c0e7358e2b1a2e310c14e8d1f102a0eec4a08c1f1042132c5548d2b1a66337466587d90e9a20ac27f8967155e006c53980150d1e080445f8a3d0c0a1c645038ecf09ca3aec6ec872b0cba1d3c41d8b850d462e5446a8011087a2c445f3847112721ca41558def0dca0c0c3bf88111c6a1b4c3e78bd1155a2e4c5828c2f18b22dfc42d815b00b33b0c02c89870dbe15e2351c1830302235200dc4e9003519ae40b88090d290efe7678ebb18862e4c3ac8c2f07460b7677680d319ad06de52781b68037310c40a8d1707760a744a088211a3e307c2658d2b1a6618147208ecf19ba332c3ec8aa91c562abc00a8ebb1cd62aac5138b451aa620ac27f870b0036395472b895b0b52330435f8927124220446f18bb9180a0bdc41f8b850f8237bc44088651c6a2e4c7248c2f0eb23bb40998ed71d86034c24e8c588037316468b8c43053a347c66e8ccb0fb234ac6998aa9002a2d14557870b125e259c0538aab0a86354c51386050832281c4758de30e56006c4408a1710d2))) (q (q (ReplayFast.packedGroup 6 0x1455588cf05660a2c04880bb0c7a08dc27281470b8e3b3c2368057049a001202bc2e1034a18f44678057099a32bc55380550ad906962bc8c5882bb250c491881106da058205dc005119e0acc45f85c70d0902462c482b315560014467823709ca051c0ae8b0d06960a9c15783ef12da134423589c1031606943be820105820b6432680bb012204e2162c2710ff206aa048cb230f4e024462041a58b1209c43fc85728317095404689a518ea19920aecaab000a233c11b815d0566171c53988bf054e25b426884c70d1e1e1431e88e3052a0fbc49784e5028e0d2c62d89c103160692160c32705f906964cc81a4852b186c43c82950b710ace5578005119e08dc26982a680af171c269846d05620acc02b802a856717bc3d585b918161f42055ce2d155e3aec6348ee5139212e4055883b170a0992145c7a3101e2d2a132cebb17a2202c5c98b7f185e3b0c120c85b130e217a11bc005049a2aa20f2c8651c6a2e4c49e8e49185e3b8c772885b09722724406850f0b5a07e20e4c517074d06de304874683372c5416c419787de02fa08dc121179100563938d2a800b0054002811b032e2aa455582690ff21f5c4078aa7079a104c2f880cd0589065e0188aa68237005400283470235062e13884e5028e08043e38acf0c6a1932099cebb1d9e39041da8dd91bc20bdc48c8b93185e290c5c28aa7083238d40998e4903162dfc22d8cd8826737646028aa71d9e3aec7208a4310ca0ed40538e49170a2e4c5bf8c2f1d86261c6668327175e2c5a08dc015000a04cc08d4173954e01240918ca482672aac13487f90fae2a9c4b38a070efa04cc1008a8b07de05cc21d843d0bad05ce2718589147e2adc0cf82eb16c21d444c585a5132d04ce3198a7b16ad046e0028aa9002a2a9c153843d023504be389845a823705741f7810306ae2b8a081c15d118e0a9c5ca8752800b00143ea801480d32aa40a3806881f32dd4556406585d6262a002c005144e005200dc77508e6048432d400589d2259c0024007856631442d28b01147a129c11c4005800e2a9c557862700362aac3fc8065000a188c63f8058800b2aac5578007154e189c0328a73147a1c647158d1718860a7468f88150776250460f8821099618146958d331aa62fbc41584ff00361fe47358015082a104c62c843109521d8c75d8cdd1bb21cac27184a70e9e378450380f1145220ec664868514f60fcc1d18b8504021ea45518e3710162f4428b8b7f1d862ddc776813310c2056c6f7884d0cbe126c42389df15aa16e42db8407000a1eb41fa827711fa2902002c0a7081e1fe4507837902d6042402a87650ece1ca439d88a5143e169400288490b62106c3e988db11be1bc435c406580362aac3fc8aa7002a001c5578bf906c60d7c032862318fe18bc07c8b5680cb3aec7358e411c56345c621829d1a3e20541dd8941183e208426586051a5634cc6a98bef105613fc0038aa717f20d7c00a84310a120d8c38f82751852378c17b883f170a301466485a300362aac62c84a90ec62abc66e8dd90dba15f45518ad7093638d44328a2913ee39245c983a30a1e019207cc2e7066501965bf88071d8620644308b77179d018e6378c6d16ca1d04378806303da11bc1558c4880c72d943bf8aa505821b4a003c007144e0052017cde1005d01665ab802b8f521a12008c15b10b1001e2748aa70826006c55587f9002a001c5398aaf117e03e44b38a070b6228f45278a53002224a436c80cd01962b543a9881710122d8c55e82a50cf21dbc09f80d508de1ca4132401181f2281c4b38e2b1886205468b83bb053a25046a98a810d56181468f8d2b1a662fbc41584ff1cd6006c555872b18b22a9c5578007117e1c6476787631d7633743428a7b0f522d5c6ec8de10e9e20ec5c28011199209d461486dd142e38d45e88b93185e216c015872900b2018c557801b1d9e001c00a80f912ce3aec7358e2b1886205468b83bb053a25046a98a810d56181468f8d2b1a662fbc41584ff0e322aac45f86850f5229ec5ab8dd90e9e20ec5c280110e56378413a8c290dba285c71a8bd1172631645038cc900561ca402c871d185e29cc2d88a53149e2a9c20984e30ec6337407b884d0cbe071c4238263087610f42dc863b0ede1eb41d18ba1160a046a031cdef155a2c145bf8ec3130e204c66684970e82010c0ad8c8e80b33aec617872b155622fc34287a914f62d5c6ec8d530c0a345c621829d1a3e34ac6998bef1bc209d461486dd142e33241008a730b622a9c2098e6b002a138c62c87190ec633740c580030dee06d41d1843b087a2c143b78b7f07c6101c76183f51dae261c0998ee31dca2ee425b809b1686307413f85fc80573aec7678c2f0e562aac45f86850f5229ec5ab8dd91aa6181468b829d1a3e34ac6998bef1bc21b7450b8a730b62294c73587f90e3216d44d385cb025e2ab44258b050b3e2dfc3eb8ec3102e3b5c4c383af02650046100800714e62abc45f801512ce28f45038aa70826138c00d8b950cba040c394871d027a0044065806516120164203806303360684135826f18ea04e460b825504ae193429080030fce00ac1b682b104fe19ec55d82db09fa058429f41038f5208043fc8a730b6a269c4cb884b0b3e16e430c81730c5208c404882db18ea04e4362825500aa26aa07cce2b102a345c1dd829d1282) (ReplayFast.packedGroup 6 0x22fc25485c718b23374539803904021ea426b8967086e28f45ee8a290746202c5bf8ec316ee2f3c430815b1bde213432f85a30d82211c3b785b90f5a29045d0867d090e22b2048caa9000a2aac1458023154e104c2e380f080eb10c42718aa70b120abc51f843507de06145a78ab7148204fc1918165029d008e01884e3002210c40028aa7155e16241578a3f148204fc25084a30b8a170421a8bab030a2e3436b8277029d00460028aab15c234ac269800500622a9c555801100462b8462188151a2e0eec14e8941104237642cb8d53150220140488e2b09fe39ac3028e411d9e171c62c872b1d76347c66e8d3317de37845218c05170a02dc0558d170062376439580050b8e2aac6a98011004618147358aa7012238ac05b8a0712ce3aec621881507760a744a08a811042165c40284ff1a3e34cc5f78a43170a3784602874f15c210647208ecf09c631643fc8a7b01761ea407785c10b8a138c5538ee31dca1ac403a84b7096a118c3f38b8d13a219341358277168604641eb80cf052103be0778c29045e31bc63686f70e821bec37c88f512322e4c3ac8e491c6a1b9432f862d04c6211c4f782d7148e176c42088490f5a28f44d486d281df39046ec86dd142e219471a8b931c9230bc66c8a0712ce034c5bf8aad1caa395c32f8921124e18b4131841b13de19aa055cccb0fb223ac36e8a1710ca38d45c98e49185e1d6442d80ef01560efa077c3db128607f2067c19d05e502de75d8c43102a0eec14e8941150220842cb880509fe347c6998bef14862e146f08c051c823b3c62c8aa719ba2aa466482750ec630a436e8a1710ca38d45c98e49185e1d641df885b01570e8c7718ee501a6201c4e484b91d86143c4c388130f7502462718b9907de016421e80dc80f3138c155832105f501967678ebb185e216c66e8c43083e3b0c4c38813199a07e437b89430086138464740598b120abc5d58ab7016e29aa011caa7014e106401884e3000a2abc2c48b990b8a17045d58a8b07de2c644538185169e0ec421e82d514421dbc01181d880233b3c62180311aa6001455584e30b8e31645538ebb14e6016445f87190b8a170414584131a56019471584d709a6259c5038b3d0d0a28f404882010f561ea473580110cbe16d427d862d0e52035403c8aa9028e2e5449c865d08e212bc25a807f06c61ee2008c8151a2e0eec14e8941104237642cb8a81100a181468f8d3317de378460284030e562f8c41d822f18521b7450b8e3517a212c45c98c2f10b633746f78aad10162dfc76189871dae204c5e781f900ea010c5548cc90dbe1d8c008407992ce29cc13987a90f56197c271884705ae17fc46d88b3036a071a03acee31dca12d435881470402138c03f824509ba274463a8c9300ea01e203fc3eb17362f246494065800a2aac02c88bf14e600c427185c7154e16241578a8b07de06140818aa90ff2134c4b38b3d147e07b455b88d911c2067c0b0806480b300c42718aa7000a2abc2c482af0b8a170420983ef05f6134c55b8675011a0ddc1ee8b431441015e40a83bb053a25045408e2d1bb2347c6998bef0e9e20842cb880509fe2abc1578ecf1d761b9471a8c691dc63b9405584b9096e2ab4067807e806300140188ab100ae2cbc014405792da2ce43a3403180ae00140188059119d02ce5538bf906c6029c2d183cd0d4e055c188883280b314242d182c715562a9c0d78aaf0166080431e87a315ae17142e088330632055c02c40b3954e2fe41b285a315562dec0598aa7014e168c55587f916962a141e687eb0d4d02ce554814709ca124c3538b4a80b30cac5594031919e01640028aab00ae00c42e3828b154e104c0784059955200145558a7b0b8e00c445f805880732aac3be869d189900c655580310f46015c00288cf04022abc55380b315521fe45538413086a0b1c2d180a715ae0ee41e48049079a180c56a80388063015c00288cf155e2a9c0188aa71556233c2e38a73155e2aa43fc8a7b0f121df45428435030a0f3434e85350f1616cc173842b05a9015e7358056812328f40314057955600144678057012238ac15982370b8217142e386051a2e0a7468f80ef1996069431e87a31a5634cc5a28ebb1886205468b83bb053a354c3558941150232fc27f8e411bde1e3441f8b85170e34ac66e87d91d9e2a9c62c88eb1bc622044328e3517263924617875903ca395472b895b0b5207bc493849d17720b720d2ccdd188603bc66587d900ae39040488e2b056608dc0028aab119e17042e285c71d9e181440a8d1707760a744a08d5315021aac75d8d1f034a13a44b387c1169634ac33282cd059e0cbc16882d319822a9c62c82b50c76029c475882b0a86378c27f853905ee20e41288bc912322e142fe8b93185e2f3c76b8ec316fe392471a8aa307e633bc0fa8cf083cb3aec617885b19ba2dfc7618ed7130e2f3c4098ee31dca07e44e384b70086204436f849d0e4106965558005119e015c20582b30b82171426689671696199455380a70a8614e41958319062e0ae4024864c81df0934002402f9d76205468b83bb053a25046a98a810d5620ac27f8e411bde1e3441f8b85170e378401781e481772aac55380a708161e24542877d079a1a7421583790a6a1994560867901de0d9437f4057800a233c2698005119e0acc45f85c700ae163459e40579aa6)) (q (ReplayFast.packedGroup 6 0x267c5478b5f179500be557834b07de2aac3fc83b719521f2a011caa7000e10640068ef518b200c43958dd91886205468b801107760a744a085971a3e001466e8ebb1bde20bc0118aa919962fac5558d5309d22a0415a88eb181e37843728aad12ee28644328e37148612c401780570952227401c8e2b13f5015e7208bfb09d2029c55484f31d763b3c5038967185e150c42d802d0d8e203471581f90b120d2c5d5818b13e2010a017c0071c8200c46218d17053a347c0118aa918b233746658beb1aa60ad437284e911d62ab471b8e491d76376440a83bb12822a0439580110b2e37bc4178c0f12ee290c6f0886509622fec3028d2b000a13cc5578e2d09860ed45d5889d100e0192016c0a7155213cc0a384190a9615542ab85450b8616fc5fe802d0d0611cc3448271127600f412283eb03e1008e0188dd9102a345c00883bb053a25042cb872b1bde20bc5538007083239040068ef51a3e001475d8aab0ff2354c2748a811a56303c3028d3312ee2fbc6f086e51432219401184a918a21b040d785a3016615f47158ad71cd638d430a8056804700c4002800d000e2aac40a8d1707760a744a08d5315021cac6ec80110b2e37bc4178c0f12ee13a43028d1f1a5634cc5f786e50046286455380a70ff23bd475d8ecf140e259c3af85431cd600b40178e2b07de2eac61e812f00b100b62a585570a32059c2f28c91146a239c54f40238ff22a9c20c8aaf1c5a0abc2c483ef069606bc654861d1596259c308875f0402240c2618e6b0265001e0068aa7006200140118aab000e104c0168aa9113a2abc45f80390d0a267c031c7a90f56197a01cc4f3028e15542ac85450b8616fc23984a1094613c403f816f048a10ba016caa7001a2aac0038413006203dc00280230ff210941db8a85169a29ec30e87890d3a29fc1e68809177a1adc2c888bb0c26223c44389ef13ca0b9c01c8aaf0912018c1db861d14fe22ec55384130ff22a145a68c550b221e241e685550ab21c14016897c80c7024449487bf0df6029c0844039954e0abc1f78435030a2eac50d814f0cb6066a003c00d1556001401184a91dea316455380310e56376462188151a2e00441dd829d1282165c68f8cdd1d7637bc41780071552332c0a384f3113a2fac5578e2b09fe104c6288d5309d22a0447582b5155a22043a78e37007239ac60c40398aaa15642a280b3039e275a003c00d155600140118aa70ff2018c2098c5109d229ec05980390402259c0038005154e00340118aab0ff2018c2098c5109d202cc45f86850922123c0554007800a2a9c006802315561fe4031841318a213a405988bf0d0a080405c8acb000d00e63fc8038815702e45b082ba800f02ac00f80068167152c2aa85590a8a2b5c016846712ea25cc51d892c805b2d8401680b9166d02ae628865b000e00841ef8478812322fc3c0878b14a6293c2d7406392ce2a9c0118aaf07de0abc05f84350b121b84066875f031d015e72481c88047003477a8c5900623b3c5398a0712ce2aac1e78057117e008c539800d12ce015c45f8a3d0e32281c3028031000a0f3c7678ef518b22a9c3958dd91886205468b801107760a744a085971a3e337475d854b0aaa15642e185bf00c6354c2748a811a562014699822f17de30a46f086dd180a100c50b8a19107602440188dd91886205468b801107760a744a08597000a00345558d531502201450389670c0a347c2748d2b1a662fbc6f08c050806015c38c872b079e29cc45f8a3d154e15540318c59045e30a436e8a17143220ec0b385590a962b347678ef519ba3aec3fc8763090227bc30e85e516c2122451783b71bde2ab47358e37170a2f445c98c2f10b6207c715885110160ac45bf8b470bda33240ad40919552332c0a38b47054e11cc15882ab1c56057471a83a317a2202c2588517185e216c7358b7f03ee17b477286b102b612d403f8def048a1134476885c80471a3c49985b104021ea43d580b91cd62f1405580310e56376440a8d1700220eec14e89410b2e347c4998c1f100a37bc60789771a561c643028a07079e31643fc80911c562f8c6a9802281572aa40a380ab1aa615e2055c2af11ba238c1f78bab14360bcc61586251331024646e833480af00345038967155600c40028b81079e3bd462c8d1718862abc1f78bab1436085c2618e6b1aa613a4695805710e2161c43985b880473aec41d8b8518860a7468f8d3317de1b947678e3517ae09947718ee5155a1dfc4e3851e80230eec410400d954e0044011841917f2029c1b18091006237646a980051556138c00884310516181468b8c43053a347c6958d3317de3784553802317f239ac1e98079102a0eec4a088210b2e2a0440281af1c5613fc1ee8aaf0b4612a42e38c590e563aec66e87630ff229ec05d820115ae28a405983430f9e1b7450b80ab155a0e8c50a8cc9048a0032055cde1180a21945c98a43170a390406988071d862ddc4fb8bcf0a1e326a048caa900eb1cfc5ca8a32804700c400880050b8a170403a8e2b0022024400880ab000a2aac1458aa70826008c2e380f0815739ac011871900621cac6a980051556138c00884310516181468b8c43053a347c6958d3317de20541dd8941150237646f08c0517c609d461486dd142e38d45e88b9319923aec4108597100a100c41d8b8514f61fe43b18aa70826) (ReplayFast.packedGroup 6 0x34ac6998bef1bc230144bb81ff1dea2854767857719ba3aec02b802f000a001c5588003004600b40ff8b2f1562004c2798147142a15dc2ce85950bd211046468acd164e224c01c405799961f6447586dd142e2d6438c8e350b8616fc5978e6b10762f445c28b93185e16742ca80a70bd2216c2208c21144a2c9c3dc889303f223441f5886d04a22cfa028ce41148616741b084190b2a029c57c8a8f0882308473586830d120c3c386876f112621c44398b850c62041c11f88d1169614ec32082590c9a199c10d833b0246249c34840398e7a14ba01bc4f3055e06142928912805f2a9c00280071562000c011802d155607fc2bb8aa90ff22cbc01c80310e5637646a98005000e2ac40018023005a181468b8c43053a347c6958d3317de378413a8c290dba285c40a83bb12822a046028b5915522cbc3b18cc918b22a9c0088597100a25dc77a8aab1d9e337475d886f005e1c64735883b170a01440118003155600c40028007156200b45538aa908262cbc3fc8a1507de32a4565803680a338ac71a8bd1172630bc5b885e910b63b0c5668a2516fe27bc0fc880b10da0e8c36a8c6f03b63bb201cc3690b3a16542208c8d0e1a224c4388b550b3e1792017c41315622cbc3fc8a15155e0fbc6548acb006d00b64828aaa8047001400385c71561000e018872b1bb2205468b801107760a744a085971aa62a044028def181e25dc0038d1f19ba3aec62c80231a5618146998bef1bc21b94017805100ae3bd401680571dea00c4028802f0e56205468b83bb053a25046a98a811bb237bc6078d1f004634ac699860517de1b9450c800718b22a9c0088597100a25dc66e8ebb0e3220ec01c8023005e001c558800500a2015c5038aab0ff2004c279814703fe2a9c2bb84190b3a2cbc2b185e9088232345668b270ede1d1439e8b4b0ed614bc66283f90a621ca4391805509ee2acc40d87af0c9a1084001844e8073332c3ec88eb155a38dc5e884b100b200c42798007156215dc079827100710166715880b0a2e2dc47618e6b16fd00b67208a4310ca12c402e8ab11dea01647158e6b0059017666587d911d62ab45fd8b711d8639ac069405989e6051c0ff857701e632d40d08b170c9614841b9813880af001c55885c70009014601780310e56205468b83bb053a25046a98a811bb237bc6078d1f004634ac699860517de1b9450c8007154e00442cb880512ee3aec554827518522ab471b8051000a001c2e38ab080a33bd40288aab0ff200e2028ce2b0da2202c59a8051000e3aec38c851716e23b0c7358b7e80a339ac0164039940e00c4002800715622cbc20983ef19522b2c01bc41303fe167405385e90466193c1e78baa805f001c558802303fe2a9c002857700622abc1578039028e13cc15380f3196a15442a48c39005e2674559808918c600dc38140398062354c68b829d1a3e008c6958d330c0a2fbc3728def04ea30a455680310e56205468b83bb053a25046a98a811bb2303c50c8e2d1c6a202c5578007156207fc0088597100a25dc0028039155e001c02e40399dea2cbc1f785751cd638b471a8b35155e3b3c75d8b93076a174c22a81f6806f148401b402f8c9a08540284023954e00c43958dd91886205468b801107760a744a085971aa62a044028def181e25dc5558005000e2ac468f8cdd0e4e203c01780230072015c00280070b8e2ac202bcef50ffa1e8402b8aab140e1dac198873d0d3a18244ed405799961f6415a8b2f00ae004c2798577055e0fbc04a87b880af38ac735802c80732aac40780310e56376440a8d1700220eec14e89410b2e354c54088051bde303c4bb8005000e2ac468f8cdd155233243b187f90fb2327c73585e50b8e0d2477a86bb1c5600b2011caa7000e2ac42bb8aaf055e0d3c01184f3012a0372011cebb00621cac6ec8c43102a345c00883bb053a25042cb8d53150220146f78c0f12ee38b45f1802f155e0ed441d8e41123212c45538ecf000a001c5588d1f19ba2aa466487630fb2327c73584470dca170c2df8ef5004500be002800715622aac53e802f155200e4557853709e6051c40787270aee1ff40ff8a0716761e7c3b5839b037e19cc03b86510b8e1dec61082ab178e11ca01cc147155615dc1538c2d12da2e043fe8a07073500be555880f0ff22d2c2f2879f0fd900b66ec8ebb14862e147208def1bb2303c7678ebb1bc21b943c988651c6a3b8c7728b931c92272425c8c8116e1008e62c8aa71d7638d45e88b93185e2dc442d8ec3144a2dfc0fc880b10da2ab436a8b751dda31bc63687410249003655782af07de0a9c05f8752800f00c43958dd91886205468b801107760a744a085971a3e001466e8ebb154e31640068ef5000e390420c8023005e015c5548ccb17d6354c2748a81056a23ac73588051bc21b746028403142e290c50c8865170a2e4c01684a90d8200e40d78bf90b4615f471583d315ae38d41228e490c2a0e9a016c4e9014e2aac5548a0f1c823bd475d8ecf12ce267c6178543112622344388873005a16e41208b4b0cca3b0c1e682491916094c2ea80e5187e0e1a02bc02f001a001c0118aa708322aac53d87f9076e1e243e58a85014e0f3456c8a7f08560c3c332861315820b9c052402f806200340038023141e2a9c20c8aaf055e0fbc1a5802f1552227415380e50e3625b418383010612)))) (q (q (q (ReplayFast.packedGroup 6 0xc0038aab0166018c035896d0ef21554598805080d72a9c026896d155e003450289d310e621c42dc83fd14ad018e5538007155602cc035840f00060134279814709d2292c211808100c6000c55380b3054e2abc4b384e9009a292c053827b0cca080446680ab18ae12aa031c09d114602fc0318450813b2a9c053827b114a053434180c505b219e404e82a5038206c4236820f035502fe55380a704f6103c1bc89c50692016a040c0030166001c55582a7155e01ac27480bf154e01345258423014e09ec5028967081e13cc0a38a7b019e08043d488cd0cbe02ac4ef846d01021d140698aa704f6103c1a4869d19a6291c66a895e81a71fe455380a704f6259c20781a903ae257c2d285b10fba291a067caa7014e09ec332861d0d0622941a4814d19a6226205fcaa7014e292c13d804d00261bf430388cd015501ae0018aa700d6228405982a715562abc4998003155602cc0358aa7028e1e8c53b83ed09e611b4152804d02aa181c1b582d50ede020c2e4827b145900ae0158bc480d702cc1538aaf117e000c5538007155601342798147109a29cc4b384fb085a28f4394846d08de0a9415587ad097219e445a876f05aa09ec05f82e512ce1e8c3bc816d02ce0dac5e2892d11521a3403540bf945a08e2059caa91556001c00180b3000604da059c96714f619c43d483fd0abd02ae553840f054a0aac3b7805f0e2d029655782af032d024629f8b9a80d3001c03488690ab901a60018aa7017e0134555800d00d2110c49988a080d3000c55380bf009a00340bf84f3028e2aac0038567019e21f4034896d087210ec21e87530ef21dbc1728679014202ac0018aa7017e0134034896d001a2aac21c80cf0ea60b940bf84f3028e21f40038567117e29cc0528a3d0d1e1a7404882550c9a0aac42e82988157103c211888312ca015433287a90b7227645db4069800602fc0bf84f3028e033c43e8007154e01340068aab140a259c069840f04f601a452580a7084618f433280b3114a0d2405540b3954e029c0a386650f96016c34188a5058a050c05982d880d3003427981470f4629d43bc8c830aee0d741028b310556016c03440d392ce22fc539827309f616d451e87291272197425b885d0d6a12e433c827b05d60b6c11c817117bd033e3178006817f001c3178aa881771eac465878a81731ea43e540b7954e09ec053800f0406214a055c935015502ce0d8809c8157053442940a58b72313204ac1e104d60982003c003000e01845534091840224bc14a8bb4811b09446494065955e0d2c2c4837d11a60b6202ecaaf0b1202341d9834b06f5001e00180070abd016637b8640800f001c558857700062a9c1ca80cb019a2e242ca40518ff215aa020c03d0ce6222201bcee31dca1ac44e884b5023e12fa017cd1718b200ba018c6a916d900be0dd8d1f1a66142c5f7400780062a9c0298c591bde205468b8011077613a469583a50c0a016477a89670826001c553841312ce000c274827b00a629cc01b8aaf117e28f4044802f028e00c403280190456281c02b402f95562aa43fc896714e600dc55788bf147a2a9c209800304f6014c01783fb023a00c41a481a9027e29ec319861911de1dba017c4e900062a9c2098a7312ce00bc00c822b140e015a017c4e900062a9c029841304f60172003c8d7072a157c0538d53019a2a042658cbf000e157c1a48aa70826014c54b8981072a09ec048802f002e01f450f829702a60cb2017caa704f623342098053152e029c2af896700ba08ac2908749175e047c15f8a070a3a14144c4876f0c1a282405282f4800f332c0dd8d1f1a662fbc5c385bd000e080433c82a518ae0afc560831b140e199419380951c5a1b943c68e3500a1001e55484f3028e2a9c2098053152e09ec374898112ce2334017801716de04640188041143e16842c2872904ba001a017caa9130208ac01781a6814b164c5cd406589e6051c209827b00a601940ef8253029a18dc5d987b30262324c503826f0d5226c41648c5306361474510409592ce1d0a032c2d900ca27f2044c20103fe1a1202bc2c9073223a201bca73154e104c4b3800309d209ec157858907de06140448095028e13cc29282a7006e1f9c325871b08d6286c19f8325014a08040fd867918e61a3c06f838100ae08ac0a680ec814b051c2c4846b154e104c13d8053192600c461582d904de06542598b8d0a3a318204ac3ef14e62a9c209896715520254100809118e632a204ac3ef154e104c001827b00a602541fd809b196a02340668105027e01f4052409580062a9c02989670826022404a84e904f60172052c523070502561938c0917550246100861c8113016446740658a420b64073822280bb206c46682d880b3000c09b4057955e053c1a9882680a32abc7678ebb1cd60fbc22b8c688073104c58e40318d162cb4082402f857e05ea011c1450e5a11ba003ca0712a6088a002cb9b0489000e0038ab1000607fc21985770b32158a001c0310e56376440a8d1700220eec14e89410b2e354c5408805000e2ac40018023005a181468f8d2b1a662fbc6f08c0512ee07fc77a8a151d9e15dc75d8aa7005e051c0098037155e38ac0288031000e2ac40028003004600b4553802f006e38ac557801309e6051c62c872b1bb2205468b801107760a744a085971aa62a0440286051a3e) (ReplayFast.packedGroup 6 0x198409380d90252325a0dacaa706c22b4c48481d5019a32642ce82ca83632abc33685cd0b3e087409241ab8fce1b6a0bdc0bd111605ea0d3c955140e1c8c5a4897f16d906962ce890111d106861f78b90831b2e145c9819c823b281c4aa8876808333743ec829d0ba2248c66e8c430fb20a74695845f0ba20474020417b9726392428d8b7f02d306340b441399c922ab409c416f96fe146c0b0cadb10b605840fc804302de2d440bd419f8c0207a20b4cebb0331050e21f83670535035e0a18bd901ad00be3238ab102d22f8c0ad89191726146c42b816103f2010c0b78adb16fe39244458601121637646f789e9005d06766178aff03390026557829306da0022087c61f01fe074408741999806308c0b2819903f106760b0816f1941066e32f8506833321b40b7817b09523b3c4a6419790da39240b7882316050656488890d141a24720c7c64d066e08ea0c6cadb10b605940fc886d0c8e05ba055c0ab1561062e40a8a03053905fe777881282f73bbc53041799dde1b7a0b7ceed14c105b67628ed682d3378c60241659dea28920b0cef5101905764bb883e81af035c41f415b89fe20fa0a9c9771071054606b8838829f25dc41d414381ae20ea09cca171c6d01fe1fa807e8267203c386408192aa0202086cb67021901e603c8b0e80a30144555400f8a12003a05dc0bb156104c62098b728147013405182d4825f04d46518141045904965578a6508a5048e50e88711291034e00187fd0f42171c0698a1c823b00741d04045839a0112087c6f30cb104162cf8662815705e422580aa81ef20243f985e4817325745578a55117e22c407b86af0d6e223c443887313ce27842dc8b69169629a4404848914b624a43df865715ee1a9435680b88207314434382ab14a1026e04d8255020314e446840f386a20ed420f40f1956223244b185b081df1e343a78def077a376202ec2a300b903b639a813c81d72ac455380a7081e1e642d18a5903aa19a45a583490f020f341b2837919861a0c03682d902a21a9a074c6191001039e3b987770e950396558895d116221cc43885b907262fe2069c80f0ea9033e5558ab109d2033a012caab0fee2ac43cc866909820d9401240cf814e2ac42d182c70a12189c43d820115ae01d43d4841914aa2aa465387f90e1e1914428883d106e0b6c2dc859f05d61f74663407597f20d8c20c80a700e9031638e8a15032206346188b2b0b4a300205fce6b172502f672083b5123100de55385fd168609dc01b8108816f0b2411140b3984e2b62055c17908922a7202fcab100be1e2a050c3b50a2d027602780bc81232ac42a082ac810705d40dc408193d218b2009c14d002501be286841c80d705a40cc8c2a80d32ac4539895714aa22fc2d840638ec214443ae8c53134d017e5be878280bb0d4c222404195be34ca018cc8717ed00be43489dc80472554566401f88161674037836900a61cc450480a9021e1ee408087490a0a2f2200dc80b13e9005e1da8bd080270504075400f940e3042003c017000d00364398328800f007c4568afd0189000e0068ab1001e2aa40018aa700ba2a9c007800d15622aa40098003000e013400d8023088215243b7805f016d008e0068ab10aee16742b1401b801a2ac45538361005d001e001800d1562003c5538aa9002613cc0a38577018201340318b2f0b86001c2198155094a11bc16a876f01061724442803d008e222413588fd00360cf2003c003001a2ac40078aa7000e2aa40a3804d00c6171c597801309e6281401183ad04f60b543b78083014214f429585e9015628b439480311571008e5028aa9155601340348537004625b43f0865f13a5008e53e8a05109a2aa40a385770dfa0ac415585ff01d21a7402086730046306a034c4f3155e0294157891280c700345538ab106c200ba007c00d156207fc007405d809a0812007c00d156215dc00784330b32158a007c00d1562018c001805d165e01a42f48007001a2ac403185c70006281445d858f00ba16fc2e18b2f001d01a65538ab10aee16742ca895f087e011c22c400f954e09ec5588577119a0a3c0548207014e1654394825504a2095c19b800f087e2db45c480ab08b21dbc51682fb0362074c354809080c700341c6405d801a2ac4555800700ba171c028869d10cd01760068ab1154e0d84017cab10aee1584220843f177500ae152843b16c500360018aa7001a2284006806301662aac44e8aaf086625b43bc400d80d6000c0598aa7009a018c27981471556001c006802f00562a9c026843b087a134c3b78cb0805700ac02e8c47017d0176053827b081e25b402e896d05ce282433287ab17890176211805d0cca1ea43d58bc480bb1bfc3648bbe805728144b688bf109a29cc18988e90a9a02ec015402f92da1e8c53a87791426004c2aa8441139500360018aa700c602cc02680691bb2205468b8011077601ac66580fd1282165c767896d000e3aec5578e2d001a02942c482af1dea2e2458c805d1aa62a0440284ff09d234ac13d80a7005e1d3c04e8a73085a0e44040409d9cd6115461e40818e522292035c08100062a9c0038aab0166018c035804d12da103c04e8aa712da22fc4268a7306262814474854d072e02ec015843b087a134c4e5409d940a0274026843b087a134c46a409d93a621cc43885b90cca282421180ce8103)) (q (ReplayFast.packedGroup 6 0x2e4c020851b02c204e45bf406b801219341f781611d9e01ac21a85250cf101ae0a3864b056e01aa022c02907de00240ff800312aa04745668aa909ea30e450d866f0c9a09c455386bb069216740538b5280832ac40538b81140e21cc4388893044a16e41b288c5148e1994020830f178a22345df85a50bed010629d82e7016500a67358cdd188600240018a0700522ac45418ccb0fb22aa455780691c8238ac30288151a2e0eec1d28d2b053a23c4246801109963764402872b12aa2a9c6a98bef0ca603bc0ae8c5911d618044458e4910462e4c3978041155600240018aaf005201a45588aa712aa2b3452a80e517f2189c1638c51072608044c882bc80833b3c01781611caa395c2d48c9d12420c1440885e6806f37bc7208dd90c0a34ac5f7889f006d00a60048a07000625540148c45155100a655780290e3200240ff8e2b0c0a205468b83bb074a34ac14e88f1091a00442658dd9100a2aac3958a0719ba000c4aa8e6b00820c745978b81159a332c6a987d917de194c077814f008a166c4c8897f131a3b3c0d38b6d0e522a9c62c88eb0c02222c5e88b930e5e05a45bf880b155a167454f884d0cbe2d2c4d888f904150116004800312aa281c5558041159a27844f384f5155e00a40ff8a7302ce266c2a280b901ee2a9c0a3897f173a12240ca85e502be09c44798bb300ee040c4d84041805207fc555838d001215dc0a384f303fe2abc001895514e6059c4cd8acd173a02e44f389e112fe244448684890fae09c43ff8bb300ee057c55388f302062ba2014c009140e000c4aa8029188a2aa2014c59d001207fc5558a07000625541b084f3159a25fc014800900062554566897f13c2279c1b0859d155e281c0b3899b01ee2e745538a8f17fa2fe41648aeb123e29bc2ee40298052151c23087e7154e2f4c16482b9170626b201bce4116fe327435f8c6480132aac0048ab1006e1e644b38a73084e2abc1f78bc118e60abc1c087f70ff60e2c1f2400b864e00f457340099556002455386bb0fee07fc13380cd01962e242e940099556002440787f70f1e1e22004caa708262aac004869d00162cbc55782e3006e109c02280091556002c3fb869d0f962a9c5578413165e0b8c01b842700820fe40658b890051010601b8aaf15561a7456881bd00822e02022caa901d20fe40658b8900510106557866d0e021ed415880db1341002e5558aaf006e109c0ff838c80132aac3fb8aa70826002c0208349013a2cbc2e185bf0eda32a41e683eb0012014c24a400995562abc1fc87950bc625ac1738177006e109c33687f7140e173439188910a0606dc1e7804502922aa41b6800900f60ac455c87e7015e0a243668b6c80f70d142c688ff120210ac2fb8433028608243f44009955e0db40a48009049e10cc2a4855305622db403d81aa815f196c47e8119152902765988040808b03fc02287688083002c0c48a8880172a9c05783490016014c24a400b806e2abc293866d15562a9c04e80eb082602bc1a483f9024a3aec06f8b2f195221ac4b481871aa639ac5038b810c260a0431f87c90cf6297c531890d122a04141f08aab159a281c62c8aaf0cda002c665873d0902036448d82da801738ac01b8aaf0e321cac62188150016376425d8def105e0a7458d8a81181e2f8c5638b8519ba34ac5558427008225844458bd1172606645bf880b155a029c2ce83ab081a0ae41824105955212044c5891b01b20db2057c037155e2aac553809d01d621ac4b485bf0b86149c209866d0fee281c5c080f70efa07fc1e78acb0bca0a040828aa9014e16741468b53015e04d410f821906822714155860e820b2aac40b8acd155e19b401b848113de122425e40eb980e2bd204ec037155e2a9c5558427013a000458540df955e243c41840d99556281c3fb80d901fe0744087861f102e196456686f5120d0276555859f0139002e6958605001502765558037155e149c55387f7180e0b5c08287cd05ca02745c48aaf01be0d842b440df955e19b406f8036813b104c066809c81bf037c47d8ba481bf0d845a040d9808a03fc3b34091909a17dc32f4037902a2aac13c829d0fc620845038e410fee39ac01b8ab10f32259c4678611154e31646ec840f014e354c27481d5169612ec58d869d06920f345408a5706f204240b58805155e38ac02a866d07aa03ac33282ad01220f947678bbf00da22443918ccb08022d7451c8769008201145c389610f1a274447a81511232063201bc03706c217a45c04093814e037c04989ca806f0d8455587f70816027c553803707de2f6c52b89950b862a142dd81d50bca07fc3ca8797079a302c1b489f9014e167406e83b307622d4c12180930296096c2ad894706de2ebc17c40379556316455383610816027c3958d531cd609e4621829d19ba39043fb8815155e38ac33681b50b86099c3058b1b078e2fe464889f9014e2a0476782b901b21a7434d8349132a06dc1fc83eb1bb220140d88ebb006e049c1428871050237bc3e48c0f1242249c5f183e1060a05741a18b850ba2215c4b081651116065c0fc41278c120b241338a07180e0b5c3c487230bee205c56c89ad05420c3c46088750bea2a1a06ccaa706c2182c64882b90b3a029c20589f90b8619b43fb87cb0bca07fc5658b530f2a1e5c54f8ae502c6096c605865f015e0b640248ca5062e) (ReplayFast.packedGroup 6 0xd54553803906922f6c0288aa90b86104c04f80090af6000c4aa802d140e1c9c40781ff17021ff43248673073604bc2c1401b954e002c00d8019804200640ff80448037002c004801f1556001c1aa8aa700720d245ed8051155205046a988151a2e0eec02089411502332c35585c30826027c1f7857b0e5639ac00e800312aa33740168a070e4e203c27481ff0e8e1f646f78cbf0ed619243398dd900462e1c0f58047025e02d400d8ecf0e3600a41ba8e2c803f2a9c00f800b004200640ff804584f616740538416803f007c0228009154e2abc0058a07000e2aac40787270ed619240018739155205040f58067008f104c1b0809f0156160c20285c3026a12641434045805a001a014c3b51c8225843c6817a8047169c3a6400b8012002c503800312aa21da00fca070012000c4aa8876801701145588aa715520304005802317b6170c209801f0052011c004857b000e000c4aa81ff1762328c05b40478012001c091800280530d541f7815506b5007e55380451562008c5ed800b1552001c016801f055200a2011caa700162aac023805700c2001c53e8009000625545038727176231dc01188f711fe25e43734057954e2aac0238413000e281c393880f0c92206c014c0071556203c0e58a070e4e1d9453e8009000625544e987fd03860e6c51b8687109600a2023c0090006001c55786af0a6e281453e895513b6274c439865f008e0432005c04515621674004804515622a9c038805700a6103c40d8aa9009a0d84001895503fe15dc279806b0ab6025c23082d9140e002c3f340718012000c091800680d72ac42bb81431712275202bc05700cf001c5558a070012000c4aa87fd17021f141cd4057808a2ac45538aab140e001c393880f0c920d8420780090156166416380d300e60c6a023c7250c4101162748006807b39045bf8c9d12b616a44038a9101f1007e2e1800901820fbc2bd800312aa07fc3a3801e80531e1c4d9401f99461c6a00dce41076a1cac0a940119016005c05040078012000c00389eb12aa08d2003c0090006001c4aa8746800f00240018955007a004400382010bd6281c4c689da800f002400d8aa9000600f40088069000e2a9c13d83ef119a0abc17880648023001c0048aa7003609ec55480450c0a205468b83bb074a34ac66580fd11e212346ec8def181e1cac01e8ab10022132c40283ef1cd6000c4aa8e41161a0ed405381531aa62fbc4b0884f017a2e4c28d802916fe0abc2c482f11c92222c7168a55003e0b642a180d0808b006c0048aa9155600f45588aa7009a001c0c2827b07de000c4aa8a05008a01a453980bb00ae21cc438865f0d0216e417389bf09ea17ac1cf82d5196e25e414f82a309f61a84023882704262214033847b090a226a023c64d02b2034416c824b0906004a022ca0500360024554803d15622a9c026827b000e0fbc001895506962284053840f00a60114023867915820a8c1a682bf01c2169411e871b07122254183801303ba26f4638845080af15745584047919a0ea2022c00709e630e201ecaa9154e006c003803d01820d542bd81ff07de081c05485cf0146170c1518ce0807b0024003857b155207fc068801b154e09ec098803d0a9618da01ec35507de00e409885210aaa1c6c52581ac8053001c1f782af09e60bc450d806a801727a44ed4007800e002400189550e8d001e004800300520024001801b000e2ac45578a550f3a2a9c13d80a7003e3764735872b11423b3c40a8d1707760e9400885970c0a34ac02088f1091a20147208e2b007a001c0058aaa807b37bc6078be302b600f4724888b12c2354c5f7403d9302014c4118b930a3605845bf8e551cae256c30a83c3110a148401e8c3b00e2047c122851d0bf500a608e8aa8803f053429e88a504022842005c00900062abc5588a5512aa2e04566887310e2264c11284e7148d001e004801b0006255400f8aa7000e16fc2e1800b0012006c0018955109a28140ff859d01920a3c0d288e90e5223e45b689831979002e0058a070089001e0038028808b0c7455440418012000c07e811d1995002e029827b03fe16740548981119a251434f85050236002a014c1ff0719001e557801f0012000c555802912aa006c5398007154d00be1618ae8800f104c13d81ff0b3a23340038a0700ae08aa014c5650f561ea45e2401f801207fc00d800312aa16741b08007154e09ec4af8bfd114202a4147873117a6011c39482c9003e2814014800900062abc52a899b12aa28144d68ac910a225ec5b54029935a26f401485bf0b860c7419b8aa9007a078c0388121179214142778c7a8053024c294401f881e0d840ff825f013e007a00dc009000625543a38009000601145588955159a00bc539801b040226343c8401b8012181440a8d1707760e94695829d11e212345558003008a00bc0348e2d12aa281c5588a8318b203ec52e80ef1bb2194c53980bb00522b3427a83ef143639ac5548c391702004426588050e560ed46a9814f1852180444580171726146c035801b155a21cc438889301221a5c29d402f80122a9c7358003140e2aac0228ab115062aa40148cdd19961f6430288151a2e0eec1d28d2b053a23c4246801109963764402872b1aa62fbc01788eb18b100be1da8e411bb2194c0a981af1d9e2ac44aa8601005e213c71680bd14aa))) (q (q (ReplayFast.packedGroup 6 0x127c549400b97a21b3c59a4009956200144b389590f3500160048ab109d22a9c555800b0ff200940028ba7192a0d245658a8504022c341a5803d0006001c0d780a70832281c26684d3005a0d341d48c1d02960372005caa9154e00140128c95019a0d240038ba70b8a00f41f88b0d07de0d2c275800300122ac45558419140e135c26684d3005a0d3406e867905ce04ec0288c2b008a1eac02d4005800e04dc5578005155600244994005954e029c014800915622abc55587f9000a002c00185f9148e1864461859f03521f5c1e68173102e189c020817d18ba28c42ec8c77003200945538419000e31dc266872913e6287a00cc75100562912005c0091562230c2a081b8800b00940048aaf156200c40018029155639046f7872b053a20546a983c7105e38ac66e801f04422a043028d2b1a2e23c45f7878d02b617e462c87f91cd61d8c53d8019154e001c012803100ea002455780a71562000c52a80291556255c2d885a5158217e40248a7b02fa29bc3fc841913d6281c0228825000a133401689f3007219341e68acb048e167c3948837050617543b5800b10a10066664827507820bfc6148b931216146c4458e491992000c6a98cdd1c562abc553802500123904003870f019e01143208ecf00322ab456d880710320082018caab0012313c55740299cd639040128def0e56310c14e88151aa60f1c4178e2b19ba007c1108a81006218146958d1711e22fbc3c6815b19961f640148b930e5e2a9c0038aa900ea3b3c5578aab00122ac40018a5512ae029c20c8a070a86011c462802b099a00b44f9864d00ae16944ff81c50f520c1440880451bb200dc56d8021073a316202bc3651556029c5478539048e0b245a5872914622de2023c009156200c40018957155e2aac0128aa7014e150c5038007155201d452a8419112e11fc3d487ab008a00142e085c5099a00b44f980390c9a09dc080824700aa1ca458f831514420b242bf89ad137a261458988508057002455883651556000c0a38aa7014e001c271841900de10a464383e7019a032c1f583f50ea60a6c0238b6309b611a41748bc900fe1a4c2c98b52800b2a9c0538aaf00122ac4001847f158229540a3800700de011c015843d16c6136c1588465055611a4428808d00ae193412b800480af2c4c29c822d1736273c2db4047954e1a8c003404598160202018caab154e029c00384e3155e10640048ab10f321fdc02283d5008e2fdc3c4803112e222441a489c1079a320c3328cd319861a64579807d05b202b4058800709ae134c1768706805338ac0144039814e106401c40499562080433c8cb9041900960128007026d00960048ab109d20124012803d000600245588a5512ae00941f7834b0b120abc00384e3007a102c5cc8ba7010a170455387b900ae04fc0fd8bab05f61374180822906e20a5a024c0a5000e00941a58aab07de26542c482af09c62e6455380a70f7204fc0fd843d08ee012455487f903422b2c3618bff02e60192024c007087a2e641f782af0582231c59986e2808f2ac452c8aab0f32083446187a4808305d43f7402b8056089a012caa7155e00245588041000e2a9c01284d300122ac44b38aaf1556029c2a18a55008e0b9c3d48b4b072627fc14d8132808f00245588a15009239046a9829d19ba007c1108a81102a0f1c5578aab00120e3c6ec88051c5618146958ab1008a345c4788bef0e9e056c5538007019e3b3c01284d712ce029c2a18a151cd6051c62c806106ca23144618a47018a197c2cf81710c720d645cf86410c5a13e451189e113ce016c3eb8a311012210c02386d300b2019a030caab00120e3c5588a55000e135c2e085c512ce029c2a184e3142a225c23f87ab0cbe066c112859f0c722e7c0808cd11446063c3268acb07ae0de2020c00300c21504020406798860a744788bef19ba00247208ccb01f630a40cf8e49166a2e4c28d8b7f15b6263c01040259556002455880a708162abc003802500062954067806705ce1ea41c989ff1582272a033c40b001200940018ab1142a0124003840b001200940018ab112ce029c2a1806706ca2314095865f019a032c316875312fe0a6c5d4813d061a1ca463c8a8e80cf2aac004800708160094001838f156229540378967014e150c2718a15112e11fc3d58ac10cbe066c112859f05c618e45cf88d5013604040c0843d1666094412b84db0ca901260248aa8808f2abc5588a55142a001c02385b11086291c4088b9f19a1018655481471556002455880a7081e29643cc800709c607545a586b313fe0f540128349079a1a9c34c84d719a6330c37f806d04222bc202cc65f0cfd015e55580091562029c2b38863044a16e4523866505ce2b0406e4051835e063c61c813b03662b3c0a5827115960ea2024c67f14f6197a022caab0b9a0112023caaf0b4a28c42ed809b12521b2c321404595562ac43cc808280870abc3a9847c805700ac003404195622aac3cc87f5055900860b6885b02fe00840fc403d80122ac455587f7154e2fd41a48a568043010c0bc8ee90042216201cc02d13e6193a016c049186900a648c88230d7e304a010c6471d75007e0c58be08013289c003c009156213a4003401b8f1a25840ad888b1c922cd428b816e8033310c01e805916fd002e4dc80e680132a9c0058019000e006c53e801f1556) (ReplayFast.packedGroup 6 0x37bc0078c590026002468b8d53003e00a4664804f1a561d8c66e802d000a014403f8ca700621814621819303221b4c24e8067053a2504540878d12161cac008806b170e005c005851b003a00943be88171012202c5578ecf136e26d40108003000a01444c180808043011c30c823112563764735808901e60082013cae91096011c015882c80431c540104025800a167c3ef803a803b000c5558061005a001402880150d3a167c042884b13062ba2009caab154e104c0038003005a0014028804100c6038c28880530096178457489bd003a009400385c50b822a9c029851100ae2abc0048b4b04f60804009827d012a01ca012caa9002a1a744c18084803b015c5578aa70826001c0048269002a2aa4275804d07a217c45ad8523139e026409d8c2a802b2aac3fc87d6801f000c00789b913761b4c5538413000e31640048d17005a00140288c431aa6005402b8aaf07de000c00789b90ec62aa41bf8810802b005466e806301c614440258217185200745538053000e14445558057155e31640048d1718861fe43eb834904d201bc13d8d2b19661f9413e8cc8803b332c01387e4802b2aac6a98c590012345c001802d000a310c1a1802500fa1f3a007c00718b22a9c0048d17000600b4002805118862ba416488451096010466e8d53001e009400e83e105d618142908c29063208bc00a8512801f001442282c9000e2a9c001802d001d00966a98aab18b2002468b800318860d0c5ba87cf1996011401c880f0049003e18286d30642003c18c4017909e005a044cc590012345c62186ee801b28140064085800600b400280510102011c03b408383062e52028c0510a650066028801880af014402b402180a20082040c05101e1017e028805e80ff014405d407d80a2122a03dc0510bbe2ac2030c05100c1016e028805a80b3014402c407980a217ba01dc051007501de02885ea80eb01442d8405580a20152027c051009d0126028804880db0144359406580a22f0a022c051008900fe028803e808f0144023403d80a200f201cc0510ae100d60288038805b014401a402380a2008a013c0511a562aac2b883c4802f035c03b400b8016005c557401f803e2aa2012c59f0a29006e028802500362aac032800700ea00641008aa9122e07ec1ec8679018e009c56c8b4a804b01d40038aab003209b4554401b954e2aac0328007005a2e3c03a8019155213cc036808b0dd630dc012801b176616941b28a3c8037006c558406d80ea01b44998aaa80ef38b455783b5158d01d6047800680970c9c0254073944216046514071955e0aa407a86ec80d32aa4136813b158900de001803700d101be2e3828b156100ee01d841080db001c1fb894b154d01ae3558cbe803f332400f402d805a0022033c0091a2e20541dd401980322ac2032c8cf156101862fc8ab080b72544558405995422ac202ac8031561013e1858ab080932d3455840458e122ac201fc5b3156100f64648ab0807725bc55840398f562ac201ac9571561008e3d48ab08037001c4b3801b159a233c55484f5007609b40a3803f0116193416c84df03450066028805707ee006412684ed154d00660288057154e030c503801b07ee1024276841309a6135c01a835f084619e459980d50032012200dc05100ae2a9c061805100ae281c4b389db0e86006c4e98aa7145621cc43885b900a2015c016836516f613d455388930dd632242af864d008a108c0278ad90b561cdc297401b954e10646a9805100ae259c5038743005a24cc62c8abf1a2e0eec1d28a811bb237bc60789db09ea1bac39581e7100a18144f78a831d762a9c69581130c9a006c028805712ce281c4ed84f50e861bac0168933022619345538055009e008c553804f00a2080433c868f0b4a29cc0538ac08047029c08085a5186e0d942118a3d0089006e083801b0222045c296811513a20164720855f0a9e32b41e6827f11e22fbc4b0884f01ae008c100868f0b5629bc53387f10e6e00e43b58919134612c405f819c8047259c3a18dd900a2015c0f388051bde2584607872b109e035c01680591c8205144ed89ef15063aec2408c25190a16142bf87331c56008c2808a21095a04b444584b11d9e0c6c3d98e49033a0b2439485170b96269c66085da8037259c50387430e5637bc6ec805100ae079c6a9802d1266316455f8d1707760e9454088050c0a276c4f784f5154e34ac0838317062a00f408b8115064a0164720855f0a9e0b1c15f8cad079a09fc76788f117de1ccc61282010cf21a3c2d583ff14de299c3f88e2b007239ac00d405980a2259c02b8a73117e022451e8c2480af0014034800280a3289c00383f706c20fa4553403d807a041a024c3f700f1011e2dc8ab0808b07ec63340418a22314a01ecc5f0a5900e66608a010d29007e0dd8cdd0ec6007a001c009000500c6004800311562aa43fc8030806f289c003400980722abc00480370692001c0f98aa6807300dc553834914ad00de55587f7006e2ac43cc87ca806f289c0034031955200140188ae90ee2212c671403186720012016caab005a00c41b0802c80630d94627834b155d00b655383f707d1008e720802280571d5c3a889ae8053242c395888a804b0fdc01f881c80232abc716888b002100663948019154d008e715874f12c238ac4118c4a803f2fac01140198216)) (q (ReplayFast.packedGroup 4 0x30541af801900d200ca001c00107ee0d2c60a8aa680032aac002800d0076015c005800700122a9c55783ef0402000400184130f7232a41e5815715521fe4565845c801b002c0038009154e015c55783ef0006003410080230b3e01743dc83cb02ae2aa43fc8acb08b90036553840f000e00245538057155e0fbc0018ca907ca2bbc55483cb0ede0172005c0390789002602b834b155d000e0028037155e0d2c0028009006e2abc426800300f62aac005803504022a9c01683ef00b21ca402d8007001e00f401f8b21001a0f343ed8751105a2c1c0388a1e801b00140048037109a000c0288aaf1556016c0058035001e00f4590803f0c72167c00383ef10de00b457485e5002a29e4554893709d60032007c005001221340018aab001601440168ae900ea25e402a400b800a0144001802d00122134574805b00da01e44bc887317c9002602b8009174e2aba004c057155e2a9c2098007000600b400280510012003c005820100be019403b8049019619e41518753130600ba005c0570012003c5538003155e061400889bd001500460218006801f2a9c0418006801700140288003005a2ba41648057000e00245578aa7030a31dc269872901d900265558003005a00140288aa90ff2018400e80250efa009c5558aa90ff2000c03080571c5a) (ReplayFast.packedGroup 0 0x6c555800100062abc04383f7154e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880040000000000840060000000000000200880a40004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880040000000000840060000000000000200880a40004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880040000000000840060000000000000200880a40004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 74, 77, 79, 87, 91, 101, 157, 158, 170, 175, 218, 231, 235, 250] 0x4000880040000000000840060000000000000200880a40004a0000000000000 hsat ?_ (by rfl)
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
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
    exact (j15.mp hpred)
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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

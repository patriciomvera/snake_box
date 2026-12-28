import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1616bb296)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1aa1d42a815) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee35c63857)) (.fork (leaf 0x1ea1d432855) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b6334658c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x18bf102ae)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf617c2d81b) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ce394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1b43282d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15a2944682d) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x172ede2a0)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21a432829) (leaf 0x122814))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1722a453889) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa324628c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ee39c63867)) (.fork (leaf 0x16626c49883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1aa34c62855)) (.fork (leaf 0xf61dc39853) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 50 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 55 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1686c9590)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xee1642b817) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1dc2b837) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19a32c4684d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1161ed)) (.fork (leaf 0x1111a5) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc21742a81d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ca38c52865)) (.fork (leaf 0x15e2444788b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17e2c45782f) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e6f52a6)) (leaf 0x1f22e45b839)) (.fork (leaf 0xc21642a849) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021fc3783f) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x124818))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de3b47586b)) (.fork (leaf 0x13225c4a889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be3646b857)) (.fork (leaf 0xf21d439865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x85)) (.fork (leaf 0x1622bc48831) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 52 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1646c1298)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xbe1642b853) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc39867) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b633c6588b)) (.fork (leaf 0xde1a433847) (leaf 0xc4581300))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2bd)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d639c718a3)) (.fork (leaf 0x13623445883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc3382f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1776e75cc)) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21642b849) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x10817b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be3446788f)) (.fork (leaf 0xf61b43584b) (leaf 0x123816))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1be17c2781f) (leaf 0x11a804))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61ec39833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 51 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(start h 6 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x16c6d129c)) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1ae15c29817) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e43a859) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da3346288d)) (.fork (leaf 0xd219c32829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12223c46889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021c434831) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1857032aa)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xf61742d84b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023846f8dd)) (.fork (leaf 0x2022043c841) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21b43582d) (leaf 0x12589a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1da2b45582d) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1a432845) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee35c69857)) (.fork (leaf 0x1ea1d439865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x6a054)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 53 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1626bd296)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21dc39837) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d63346588b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2b5)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b616c2981b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e6394718c3)) (.fork (leaf 0x15226444809) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e234467851)) (.fork (leaf 0xe21bc35867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1da2f45682d) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1518f2)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xb215c2a849) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61cc3585b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d21a432829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c4768b1)) (.fork (leaf 0x1762bc568ab) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19a31461845)) (.fork (leaf 0xbe15c2781f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61dc39853) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023f4768dd)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 50 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1696cb594)) (leaf 0x17a2d44a835)) (.fork (leaf 0x1ae17c2b853) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e2bc548a7) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2dc5789f)) (.fork (leaf 0xfa1742a81d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3b472865)) (.fork (leaf 0x19e27c4788b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b635469853)) (.fork (leaf 0x108a0f) (leaf 0x128820))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x181efc2a8)) (leaf 0x17e2f45d89b)) (.fork (leaf 0xf21642a819) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x2022043e879) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1e634c59873)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b22644a889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1d439855) (leaf 0x12c828))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x5602c)) (.fork (leaf 0x1622b454831) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x165ec4298)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xbe1642b847) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1c23646a859)) (.fork (leaf 0xee1cc33837) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d636c6588b)) (.fork (leaf 0xd219c23827) (leaf 0xc658523e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822fc5b8af)) (.fork (leaf 0xba16c2a81d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1de1bc35867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17aeee2a4)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b21642b849) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021f43a83d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de33c6584f)) (.fork (leaf 0xf61bc3584b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1d62b45588b) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19e324638c3)) (.fork (leaf 0x1021842e851) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16e27c4b893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2023f478881)) (.fork (leaf 0x1622bc54831) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 51 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x16fed829e)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021e42c839) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3344684d)) (.fork (leaf 0xf21a433849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c631c61883)) (.fork (leaf 0xc217c2b81f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de39c71867)) (.fork (leaf 0x1a22c448889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x112a23)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1887092ac)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xbe16c2984b) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14622c41803) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c2344678cd)) (.fork (leaf 0xfa1b43584d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17a2c45682d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x19e334658c3)) (.fork (leaf 0x1ca1b432825) (leaf 0x11d88a))) (.fork (.fork (leaf 0x103145) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfa1d432855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x2402803004003004)) (.fork (leaf 0x1762d4598a3) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 54 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 61 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x161ebc296)) (leaf 0x1762dc598a3)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf21dc39867) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d636c668cb)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11e80c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1c629c51883) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x18ff1862e)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b616c2984b) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d6394718c3)) (.fork (leaf 0x15224444809) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1a233c64851)) (.fork (leaf 0x1da1b43284d) (leaf 0x12689c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1da2f45688d) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x173ee02a0)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21a432829) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1722c454889) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2644a893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10ea1b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 50 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 55 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x168eca592)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x1ae1642b817) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ee1dc33857) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da344668c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x120810))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xba1542681d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1de2c45782f) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1548f8)) (leaf 0x1722d454839)) (.fork (leaf 0xf21642a849) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2022043f879) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e638c69873)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1a432845) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1b22644b889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21d439835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x87)) (.fork (leaf 0x1822c4568a9) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 52 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1656c3298)) (leaf 0x16a2cc52895)) (.fork (leaf 0xb215c29817) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc39837) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11f80e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca29451825) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x63e)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xba16c2a84d) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e639c718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e234466891)) (.fork (leaf 0xde1ac3384f) (leaf 0x12789e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1528f4)) (leaf 0x1822e45b899)) (.fork (leaf 0x1b21842c857) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1021f43d85d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1021842f851) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16e27c4c897) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023fc78881)) (.fork (leaf 0x1822c4578a9) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 51 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(finish h)⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14f8ee)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xee15c23817) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e434859) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1da3746684d)) (.fork (leaf 0xe21a433849) (leaf 0x121892))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19631461883)) (.fork (leaf 0xc217c2d857) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a224447889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b635c69853)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x15687c)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023846f8d1)) (.fork (leaf 0x20220430841) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xda1ac3284d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2c45688d) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b232462889)) (.fork (leaf 0xda19422825) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf21d432835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2d459893) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14c868)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x15222414809))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21dc33837) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x2b9)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1922a444809) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x176ee65ca)) (leaf 0x1722dc5a899)) (.fork (leaf 0xb215c2a819) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x10317b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de344678c7)) (.fork (leaf 0xde1b43582b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1d62bc568ab) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca31461845)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3544a855)) (.fork (leaf 0xf61cc29833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822c4578ad) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14e8ec)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ae15c29847) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021e43b839) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3446688d)) (.fork (leaf 0xf21a433865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2023045e8b1)) (.fork (leaf 0xfa1742681d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da39452865)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e635469893)) (.fork (leaf 0x1021c436851) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e2bc5388f) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1558fa)) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1b617c2e85b) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043c871) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21b435865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0xea1a432825) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d638c5586b)) (.fork (leaf 0x17627c4d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ae34c63897)) (.fork (leaf 0xea1cc32855) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x5d03a)) (.fork (leaf 0x1e22c456891) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14d86a)) (leaf 0x17a2e45a895)) (.fork (leaf 0xb215c23817) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc33857) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da374668cb)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc758723e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ca2b452825) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfa1742d81d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea39471865)) (.fork (leaf 0x19a2b44888d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2c45788f) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1538f6)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1b21e42c857) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3d85f) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1021842c821) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023c460881)) (.fork (leaf 0x1822c457831) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x150870)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d21a433829) (leaf 0xced96242))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1de39c678af)) (.fork (leaf 0x15229c52889) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13625c49883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61ec3a873) (leaf 0x129822))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15787e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xf617c2d84b) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e639c728e3)) (.fork (leaf 0x14624c41803) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c66891)) (.fork (leaf 0xda1ac2682d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17a2b45288d) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ca1d432845) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1be35c4b857)) (.fork (leaf 0xfa1d42a835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1616bb574)) (leaf 0x1e62d459893)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1ea1d432835) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d6334658c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x18c7112ae)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13224444809) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1e2344678c9)) (.fork (leaf 0xda1942682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1da2b45282d) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1736df2a0)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21a432849) (leaf 0x122894))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023c4778ed)) (.fork (leaf 0x1622a452889) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca324628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ee39c53867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf61dc39833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 50 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 55 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x168eca29a)) (leaf 0x17a2d452895)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1b23544c859)) (.fork (leaf 0xee19c2b837) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba344668c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xc21742681d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3a472865)) (.fork (leaf 0x19e27c4888f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1622bc4782f) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x154878)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21642a819) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de37c6788f)) (.fork (leaf 0xf61ac2582b) (leaf 0x124898))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1e638c698b3)) (.fork (leaf 0x1762bc5582b) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ce33c648c7)) (.fork (leaf 0xea1b434865) (leaf 0xb8569236))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1722644b889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b235c63857)) (.fork (leaf 0xf21d439855) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba15429845) (leaf 0x7)) (.fork (leaf 0x1e22c457831) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 52 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x164ec2298)) (leaf 0x1e62ec59893)) (.fork (leaf 0xb215c29847) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39857) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d633c6588b)) (.fork (leaf 0xde1a433827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2bf)) (leaf 0x1121bd)) (.fork (leaf 0xc21742d81d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e639c718c3)) (.fork (leaf 0x13623c45883) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc35867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x152874)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc21642b819) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021f43d875) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1be3446784f)) (.fork (leaf 0xf61b43582b) (leaf 0x123896))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1762b45588b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842f859) (leaf 0xb4561234))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1d239c64869)) (.fork (leaf 0x16e2644b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622bc56831) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 51 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(start h 7 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x16ced229c)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1ae17c2b847) (leaf 0xda19416825))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e43a839) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3746688d)) (.fork (leaf 0x1d21a433865) (leaf 0x121812))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x18e31461883)) (.fork (leaf 0x10615d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239c718a7)) (.fork (leaf 0x16224447889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c428831) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15e29c4782f) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x185703604)) (leaf 0x1762cc5589b)) (.fork (leaf 0x1b61742d84b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023846f8d9)) (.fork (leaf 0x20220438841) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b435865) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1a432825) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ae34c4b857)) (.fork (leaf 0xea1cc2a835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x79072)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 53 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1626bd578)) (leaf 0x1762dc59833)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc33857) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b633c658c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2b7)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e6394718a3)) (.fork (leaf 0x19226444809) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c48851)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1da2b44682d) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x176ee62a2)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf21642b855) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be344678c7)) (.fork (leaf 0xf61bc3686b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15e2b45588b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa25449815) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61dc39833) (leaf 0x12a824))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023f4768bd)) (.fork (leaf 0x1622bc568a9) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 50 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14e86c)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xae14c23817) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x106a0b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21a433865) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da39462865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c437869) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15587a)) (leaf 0x17a2ec5989b)) (.fork (leaf 0xf617c2e85b) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x2022043e841) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x19e31c61847)) (.fork (leaf 0xea1a432845) (leaf 0xba56d236))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfa1d439835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xea15429815) (leaf 0x5b036)) (.fork (leaf 0x1822c456891) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x165ec4586)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1ae17c2c857) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23646a8c9)) (.fork (leaf 0xee1cc2b837) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xba16c2681d) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da39471865)) (.fork (leaf 0x19a2344580d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622bc5388f) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x153876)) (leaf 0x1722dc54839)) (.fork (leaf 0xf21642b819) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de37c678c7)) (.fork (leaf 0xf61bc3582b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1762bc558a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae324638c3)) (.fork (leaf 0x1021842c851) (leaf 0xb6565234))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12b826))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023e478881)) (.fork (leaf 0x1822c457891) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 51 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1706d929e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21a433829) (leaf 0xce595242))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x10d1a7) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c632c61883)) (.fork (leaf 0xc217c2781f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ce38c53867)) (.fork (leaf 0x12e25449883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61d439853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x188f0a2ac)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b617c2d853) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d639c728e3)) (.fork (leaf 0x18622c41803) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1b43582d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1da2c45688d) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b633c668cb)) (.fork (leaf 0xea19422825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x105145) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1d432835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x640a813024043084)) (.fork (leaf 0x1762d459893) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 54 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x161ebc576)) (leaf 0x1762dc59893)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21dc39857) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b63346588b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11e88c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1c62cc51883) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2b3)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d6394718a3)) (.fork (leaf 0x19224444809) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c234467851)) (.fork (leaf 0xfa1b42682d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17a2b44682d) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x151872)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21642b855) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d21a432849) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023c4768d1)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba35462895)) (.fork (leaf 0xee1cc29833) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023f47a8ed)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 50 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1696cb29a)) (leaf 0x17a2d452835)) (.fork (leaf 0xbe15c29847) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1ee1dc33837) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da374688cd)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x120890))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x15e27c4788b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b635469893)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1816fb2a8)) (leaf 0x1722d44c839)) (.fork (leaf 0x1b21642a849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1be36c6789f)) (.fork (leaf 0x2022043f841) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e638c59873)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1a432825) (leaf 0xb956b236))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1722644a889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1d439865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x4e01c)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 52 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 59 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1656c3584)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x1ae1642b853) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33857) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d636c658c3)) (.fork (leaf 0xee1a433847) (leaf 0x11f88e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfa1742d855) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1a233448851)) (.fork (leaf 0xde1ac3382f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3545a875)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a6ed2a4)) (leaf 0x1822e45b839)) (.fork (leaf 0xf21642b849) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1151dd)) (.fork (leaf 0x1021f43d83d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3446784f)) (.fork (leaf 0x1d61b43582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1762b45582b) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1151c5)) (.fork (leaf 0x1021842e859) (leaf 0xb5563234))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023fc60881)) (.fork (leaf 0x1e22c4578a9) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 51 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 57 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x16f6d729e)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1ae15c23817) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021e434839) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21a433829) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de3ac678af)) (.fork (leaf 0x16e2bc53827) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a224446889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1d439833) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1568fc)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b61742d81b) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023846e8d1)) (.fork (leaf 0x12622c41803) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c668c9)) (.fork (leaf 0xda1ac3282d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1b432845) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be35c63897)) (.fork (leaf 0xf21d42a835) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 54 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14c8e8)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc2b837) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d636c678cb)) (.fork (leaf 0xee1bc34867) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2bb)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d639c718c3)) (.fork (leaf 0x11e23445883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc3384f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1776e72a2)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b21642b855) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba36c6685d)) (.fork (leaf 0x104a07) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1762b4558a3) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1aa334648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2644a815) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea35462855)) (.fork (leaf 0x1e61ec39853) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622bc56891) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(start h 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x16bed029c)) (leaf 0x16e2cc53837)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021e43a869) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3446684d)) (.fork (leaf 0xd219c32849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ba1742681d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea39462865)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c434851) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x184f022aa)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1b61742d853) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x116a2b)) (.fork (leaf 0x2022043c861) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21b43584d) (leaf 0x12581a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1da2f4568ab) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd219422825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b627c4d893) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ae34c63857)) (.fork (leaf 0xea1cc32835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x6604c)) (.fork (leaf 0x1622b448831) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 53 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1686c929a)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ae1642b847) (leaf 0xea1541a815))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc33837) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3346584d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10e1ed)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ba1742d81d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ca38c62865)) (.fork (leaf 0x19a2b44680d) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ae35469893)) (.fork (leaf 0xde1ac2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1de2fc588af) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17def42a6)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21642b819) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021fc3d83f) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1762bc5588b) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19231c61847)) (.fork (leaf 0x10218428821) (leaf 0x11b806))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb215429845) (leaf 0x5)) (.fork (leaf 0x1e22c457891) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 52 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [100, 97, 35] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1508f0)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21a432849) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1622a453889) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19a324628c3)) (.fork (leaf 0xfe17c2d857) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1de39c63867)) (.fork (leaf 0x1a625c49883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61d439853) (leaf 0x1298a2))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1578fe)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ce394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c66851)) (.fork (leaf 0xe21b43282d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19e3346588b)) (.fork (leaf 0x1ca19422825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1be27c4b81f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee35c63897)) (.fork (leaf 0xea1942a835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762d459833) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd365f9821506990d5e11b8af886ab05fc2cb81f086a725ac655896886a3064c18b434f97da1d5443e430186022fc21a6c5ef0bb50cf62918c590a490cee450887886732fac5d6883a866f26ec0ec433596161d3459b833391fa2bca198c90515e50cbe2ec8bf2865b140c28580850a5e076a195cbeb175e20ea194c17f0a390c9e5f98325970a2db2191c7e50fd60bd2190c7310f790c7e0fe870f0ea21c2218ec00916722e945e9431b92da32a44b8431995262a540ec431792fa25dc0f542f594160bd218aca4914862ffa187c3db07ba075a180c1a313b20bd650781ea85e72fac30c80af04d10bc63688be705df040c176c12b025a076a175cb97170a176a174c61b0ba90b962ea82e387ae0f540eb427397d609cc61e826e83472fc44ea81a313b1098e4cc826285c3421484a423d847a3b8216ec23d1dbd0b6e11e8edc85af08f476d42d5847a3b6208cc1191be90b4e08c8df285a304646f842cf823237ba166c1191bd908c61188de6859708c46f242c98462378a163c2311bc10b161188dde846b08d46e442c3846a371a15cc2351b890ac611a8dc2855f08d46e042a584b635aa14ec25b1ad10a6e12d8d66851b096c6b2428b847e3522122c2451a710a261228d36848f091c695425d848e34a211dcd1b04ba08ec686428784ba3422142cbe10e3d060e5f18182850728e46588a3c850302d4264811c84cf26c4131ca5f146d09863e38c7b0f89095e1e881d684871f2c38b8794848307bc36489a70d8508f676a80011dad00c608e8031024508de54b8a9903b108d66de81fd1b7d08c66ed8ddd03031cdc0c08bea845b372c61a8dcc823337a41008dea821304246ca400b801636946ca822d0016096412d8da50232356c6b58d7d0016369c6c28d8e845b35bc6168d70823336546a88c251aa5002e130811904b635b412c8d5f04ae353c1228d3f046a08c411b823d048208b400590932122333a005c00b19b908b61168cea8483090467a423d847a340a11bc2371a2508c61188d22846b090c698411984b6096411f8245048e36046c18d6f1ae235ac6ad8d5d1aa2352c69c8d2b023208ec11a8d0b1a1a341c67d812919f1046668d81191a2909866c28d9284bb097467b81ed19f1097611a8cfa84b735840ff8d6284b308fc12b8d4c847f096412d823f047608d468e8d1f1a2e342c6868d0719f6046c67c425b848e34b212cc2451a75095e12b8247048634ba12bc2451a79091e69280031a4d091669981ef1a69090e118823f1a4108c611b82311a2108de11e82371a0108f6120823d19e5090612082432122423c66642438016336a120c22d19d108fe118823b1a1d08c611b823119fd08de11e823719e108f611e823f211e4234665423f8016336211ec22d19cd08ee118823519f908c611b823119dd08de11b823b211a422c664423b8016335a11bc22d19c908d61188ced046a08dc8449087198908de0058cd2846b08b46704231846208d48459089198d08d60058cd48463338c116cbe319bd002e5ef8cd08013002463a800a84570024639800a84530024638800a84470024637800a842f0024636800a800f0024626800a800b0014607800684030014606800683ff0014605800680070014604800680030004603800283fb0004602800283df0004601800283db0004600800283d72f945f08bfa83b72f8c5ef8bf883b32f845f28bf683af2f7c5f18bf483a3002c5ee80088383002c5ed8008837f002c5ec8008837b002c5eb80088377002c5ea800883732f2c00541b79692002a0d6c8f7000d068e47a8006833323c40034197915e002a0cac8ad0015064e3a2800683231d0c003418f8e7e001a0c6c73d000d062e382800283131bac00341878dd2001a0b6c6e7000d056e372800682b31b8c00341538dc2001a0a8c6bf0005053e35e8002829b1aec001414b8d72001a0a4c6b7000d050e35a8006827b1acc00341378d62001a094c6910005046e3478002822f001c3438004822b001c34280048227001c3418004821f000c3408000821b000c33f80008217000c33e800081f3000c33d800081eb000c33c800081e7000c33b800081df0024339800a81d70024338800a81d3198400440e78cbe0022072c6550011038e31b8008819718d400440c98c5e0022063c62d001103162d580088187136400440c189ae002205fc4d3001102f6193800481770c8c00240b986420012053c31f0009028e18d800481430c64002409d862a001204dc2d3000102661688000812b0b3c0004093858e0022047c199000902360cb8004810f0654002408583260012041c191000902060c7800480ff0634002407b8316001203cc153000101de0a8800080eb052c000407381960012038c0c9000901be063800480db0314002406b81860012034c0c10009019e05f800480cb02f4002404f81760012026c0b90009012e0438000808f01ec002404580f20012021c077000900fe0398004807b01c4002403580de0012019c06d000900c60358004805f01a4002402d806a0002015c033000100a60188000804f00bc0004025805a0002011c02b000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2ec41948bea8487090c5f442bf87fe0afa1eccbf307b20ba229ac58f044614d41ce85b48b9310fc62c844084831bdc12045c780da013421e45c1809e01c421e45b98886308c21e45b79472320c51f419b840214c40ba81f302ca066a2d9cbf30bb631a42ec4397872e0492066c1ff019916c62ed8bf28b5f17545f945ad8bba2fca2d5c84317d5168e41f8bea8b3b21045f54591800e22c22c6c79717d1161e00088bc8b0b088c5a5422b8456196a07fc0ff17cd160e43d8bec8afb21dc5f6457b93b62fc22bcc9d717e10c76532831c830706040c142d980020b622bac9d917e115c64a28bee8adf250c5f7456983fa05522b1c1ef0111040e0818be681f703ec5f340fd81fa2f9a080c10117cd00de0f680368a9b08040cd4549844616d20e6c1cd17d1071e0e38be880fb000c03e41c383862fa20e4c1c917d1072e0e58be88a8f07f4384426d84da2faa137c26f17d509ae1358bea84e309c45f5453f8f262fa229ec79517d114e63c78be88a6724f45f7451f84562f3228bc94117dd14365b88bf2801300245e9450196d62fca27fc87d17d913f65b78bf289f72db45f944f98bae2fca27ac1ef0d8513ce43c8bec89df21d45f644e18012198a15cc5350a722ff214dcbeb10960d82024c04917de1a7c5f442478572091c6d98dab1b5204cc5f3424785362f9c6c28d89048e35bc06a8d7089bf2fb443b8c9510f507160e28be889bb0d041a381d689b72fcc5d6840489b3188c0bf823e89af037406d81d689ab28dc6568a3c89a70adc02e811c89a338ac3e98e2c86ab011c01a8354898f07b447f86ab0d2912fe5f380d3026203f225dcb31096b2bd46578aee8893112468c43c187824162257c3c120ad0a6e14d8d9e884f109c6a2441b88363552256c1a5034e095a255cbeb016a0adc13444a9927e2fba253c24f186e094a252c8d113b9128e73e88511cfd12867cd8a111f39126e48d8343147112663f0820d03d600140ed44979d760ffc75c44959d163a3473e8e7f1ce2312c734448f9e9225fc7a5447d94322ffa23cc0b7016611de41d8bea88d3228443a44678dea21d2232c3110a4d104e18b841303d5118e0be889b17d511865068a0917fd113e5f580b50c4609a2226cb6f133a2fc2225c59f034215aa1ffc8a517d90e061c08bf2853b1cd43de428b82d60f8a12dc7110e2a2fa4151803b038909663b4876b03b108fe2d283fe846b07b434a42318eca1d740ec422d97de23f4581894482332fac396884b107d04264d389a303b1041e0908c23024d037e51d8cb5146d002e116844b023208c41228dd9046a0a74145800b047e096412d8db91b5236ec6b78d85020e35bc6d48d4101be2f9a083cd491aba04246b78da9020e3542084cd6b1ab235a46bf8d8f02123682145c28b1af236146c6429d9b0a0a746c78da3001636ea225c4251c0508b670b8e15089638141168e06889709146ea82cb05a60b0e2128e00848b0b0c225829b1b46091414e8d90889736dc14d8d9d1b2a36d46d58c2f1b510a6e1228d851b19091e11d8d74848b08ec1458d7a84770a6c225844d048a091c224823a889b109c6a3444b8836355a224cd150d5e345a223cec7000e3b2221bcf03000a3c12218cf1112363c4a217cfcd099a3f2a216d02b07c240b21e0c3c120aa17c482943c187822fca214d075045641da152d07d001241fa14ec28b1afe0a9420d82591ab50a2e14e8429084e0a2a214c41b1ab1109e6a08be7013e350a212cdf717da1db46fc44239dee0c4c77a426984d22faa20fc33703b2242c51b441b9aa202dc6a9433997d61cd444d8338882f0c241a082d88827233c4a2441196122bc2207c32103b1052e3e0818f029607aa206cbf1081632dc4ed440b93a62fc20c7c7bd031e1f02204cf9b1f3a28845f84407841a070a202cbf316d632dc5b84257879a095a201caf1192e2bda200cbf317562a345b540a18872028421f43ff862214721feca85150e07621fdc79117d10fe6108821303ad0a9e44682a717d1058e13c816304a50fde0be826887eb084c04443f38aee140a1f8c52f0a62076a1f7cbf111a2291c4d28b8107d50fb603d808f0a450fae4ea8bf087d309ec0ed43e785ea10ec1f2ca1d144607aa1f1c24d183609421f0cb0d17dd0f7e29881650a0d0f7629881650a110f6e183852f0797149c61d85208793296c5328bfe878f0c1c22c843a878b1fb43f58bfe866f26f419b403980722f9a1e1c90103b10f068299055170e2fc21dfcbed113a21ea1dec85d17fd0eee5488a8f03b10ee67188e46876f39f413f8e7e876b299c52043b3918a276a1d8c8cf03d50ebe4ee8bf0875b23bc59e835286cb2e741b243ab86b624fa1d4d03d044640fa1cfc2b7024d0e6e0f588cf13b90e665ce8ba906b50e5e6108120872b3db47c142179fae085c7ec4393966e2be21c4d05f07110e364228bea8717238c0f5436b86d641a21c4c36b20cd0e165d28b9917fd0e0e482893c8703177462385d486ff2fcc30c834c86fb2cdc57943798e92225c3e687c486ef1f343e88bfe86e3088c1b84373a01a14cc80743718ada14ac2c485b486df25cc63d897086db2fbc49e8cab12750dae831822920c90da658588fd0eaa2bca1b3c91d124e25b21b2cba917fd0d8e3a68af886c32fac422435f94ce28ea1aec7bd191e1efa1adc97912f62ffa1acc8e712d1)) (q (ReplayFast.packedGroup 6 0x1cde0b48508830f0ebc0c383ea8e5b0c3428e429b8e520a6a395c8c50b0d1c961a2833f03ad1c8e4b68ca712dd1c867df86811f811c7e77186731dc91ba629686e88e3b1cd4598829d0e2b04f43e24711816e10e2381c8490e051c2e0f58413119e1c2663b856e8dc32fac42586e0845b2fbc468822c8e0f151c0ec4705861a0f2a381c84f17fd1a4e7c98fa68117022c2b14143822e044c0a1814a80c301843494701818a2ff2379c31703d623844b946ef95fe2c245ff46eb990a0fea374c52b17f91b9e0c0851c8dcb396c73846e3961612a234bc6a5166e25ba28bc4a91946145a2c5c6a5166e25b211ac69704690e6e5f58729109616aa0a4c533029215c2180cbf106020bd4366839a889715dc22544ab8b1615aa06ccbeb0c4605fc25540d781ae03640eb46e18e5a16aa36fcb3300110d8628e8439030202dc1b046db8626280421c46d5910a1d2443f46d197d2071c61981cc8d9f2fcc30d83808cf30c5c42c86788d971d8c27746c789de32442c146c38436086433f46c18ebe1d6c0ec46bf834a075a35ec4c101a612420ccc96912da06640a546bb8ea61d3c0ec46b98d3208d21e8c15d02f615a2059c3d101ae02ca35bc761166e2bba35acbeb04f602b413646b397e21b245ca86b287eb135c1fa46b397e2234433746b183d60c5c47189728d53231c2c346a7910a1d5443f441388262fba351c8c50bc51a5653f86948d3f2b2c56681ea8d371d545828af88d2b232c2f14693807603640cf80368d230c3416c468f913a2faa346cbf30c3616bc345c21f043a075a344cbe70546024407d417982f215a2343c1c3187e0712342c1f303ee076a1fac4c1092102ce059809107e91a0e5f98b81150613ea340ca5317e119fe1a4834b03ad19f65238bf08cf72a2454581d88cf30d6c42983168cef2a2447385868ceb293c5f7467391a62fba338cfa91f1e3dc47bd42e785ce19be5f88a4707d519b65f68749110a13fa335cbed0ebe1be427746698a5a182c29346678c4605f428e46659fde400a16dcfe51f860b6a331cf9f1f6119867bb8f908c9f3ddc7c5462b9e9e3d922fecf251e71111e7928f3e8863111c21845f99d063a622fbce831d3d17ce2248e6c8be3395c73644979cae39ca212c4251c8d0abe1578e22886f382c7114423855e387216ace0b1c390b2614684971ea10a3614684371e750a36211828d05920b54775442388463c9a146c5f1051a17f475845f18b5217e474d45a9893217dc7424499889217cc7374449889217c472c4449884a11247244425859a109471942cd855e0b3470f42af858a0abc706442d8fb2081424c442997da1d7c45086f110e90f063ad8a8103fa1cc4389870885f72ee439041b38b5206ca160c62b05f50a1e32782c0830b193c0c2423b84763664143842d1b610b1611d82c50852366a1d4c3a9078117fe2ff83c08cbf402c80d465da016406232dd009203119667f58ffa8caf3fac7fc46559f76106a329cf991f5919367cb8fac8c773e647d546399f2e3eaa31bcf6d1f0918d67a28f5a8c673d1c7ad46319e8a3d72317cf471eb918b616b8f30847b3a9411e46299d4e08f2310ce7b1d1d183e73c8e8e8c1339ec74842d39c9e398a005c00b1c7d0b2e0058e3c84770b2c11d8d76859735cc6c542a5a0da0a92161d06d20e109161228e2685130914712400b848a002c71442478512383a122c60905860b4c1658247048a375a304c2891c2518061448e10854b41bc152436ba0c20daa1e0d04f078112be82584ae875340a41d445ffa04e0ea2213d025084d10be811842688373f2420d42dd9f8e0b7210bcfc5042e10bc7e84217842e3f7224bcf37086f108c79142d79de20b5a168ceef05a10b3e77682ce88633ba4164442385aa10c421b8ee708463be221bc4371e0d10c62188f14847b3adc11e42c79d6a0b1a158ceb30561111e757828c85ab17f416a84471d5a125c75e4447888e3b2a2fece970bf33a042fbce6b0be739542f8ce45089338bc212ce1b059b0abc70442c59b5e0a1a157c42d084a0b341628dcf1b5a0aba212c4251bf510b66cb84299ae6361a12ecd0704b90b86682825c854b0b84152842920f50a96152908285c30b84216842920f110b6152908087530ea481d842d20650ea61d49044884f109c81c842d2061109e1d490428837106c2178fd48837085c7f042dd85ba10bc7e942dd842e3f7a16dc2db085e3f3a16dc2171fb50b5e16b82db08463c0216dc4371e1d0b5e2188f1c85a30b4416b84231dfd0b5e21b8f0c85a310c478d42cf859e0b442118efc85a310dc78542cf88623c62164c2c9059e108c77d42cf886e3c22164c4311e2d08f611e82c9092e3b12164c4471da50b1e16e82c7092e3b0a163c4471da10ac616d82b1092e3b02158c4471d9d0a3616b828d092e3afa146c4471d990a2614482d1048e374c1644289884a37fa143c287059e0b1c1588dd0850f10946fe425d851a106c213828904ba0a1c22445ed80922f9a2f5ca8b0e26151a226c5ef0c061132172cbf30c2e0b922f4cbf30c360b920aac1fd035205e40aa447d9f363e74204847c8bc7000448588e9117917760f786c70d85176e0f786cb0d8502260f78091011117665f688a108cd119630b8464882f000420b45d783fa057c0aa45d583de033c05780888b6b119c5f643f583de0fd22c7cbab175e) (q (ReplayFast.packedGroup 6 0x2f40ed8817111206b2060c55b013e21ba05fcbed0dea2f9c37d8291013e02fc20c807500ee05c42318509017a032c1f8852b0cda0bb45f4881702020a84060441997da1bec37a80bf0832057c5f48bed10d219b220ccbed0ad206945f488690cd90a465f686f903fa1bdc0ec86f517ce1bec5f889a502c2142428180cb07e214ac33982910a6201dc28e855b170a0f8c20c83b317dd0a4606580bd17ce15a441081710a320bb45f68beb08c6060400186f903fa1bdc0ec8be717e2269411b89170b0e06b42a583e30ab62d44148488d90b616aa43dcbed10df21bc43d84ff0e922fa220ecbf11196269420e851c90fb149c20ec313053f242c2c340c181822ff205fcbe7002a05842848503049602f406583f10a6214ac14f82ed17fa02fc06087f5005e0bdc0928121072e0be414382bf083a19560bd851c8833284422a841d08322ff40498852852311dc2d580b702b2216c14881eb17fa236c05f84388ab719bc5f7454b8df62fc44d28b8510b219d41f540078c9218f432185bd0ba2156c2a58bed0df207f437b81d917e226945f78901148e231451f858914ca296c43e845d08aa28845fe8007111a19544a588a50ae122360b0888c90fb21f444743b397e2291c1d948a5962e2c445ff488f82c222362b485130a1121f65f888cb17020eba20fc8ed0b0d099e1338a5f1222107a1d6ca5f075909b65f58271184209b243dc15d10f30a8c125487782c2140a43acbed110a137a439cb310f3b24143ce487196162be2437c2ab049521a61ff889b10d22faa435cbed07fe1b1a19dc7490675217642e8bec90d302d413448678df6217c42c48658e9214f2430c89b0cd5217e0968be690bb226c336485997ce22144448be9008203f242bc6f9066d214e42380310142076a427cf351ea63d542478f210bf921260918397015201641f841ad97da118c3b084fe829315c40a481ad03d5211e09580ab024512ae2b684aa908b38ac7168205041a076a421c4c9038f02d421c4081838a02040e3484183021cd4290483f825e04c45fe483d817a076a36ac8a10da920ee037806904910b163d882c4906b17bc12147ed94ce1bd451b47218cea13342368a3e86771bd419d46a9840207aa32ac67b0d511806390865485b73f8c39082da842f1c8410b45a98fda1802218c71f08610b3e38f82ce84bb1fb412e85a91d3d0b4638f82d08c5b1c7c31642898fda0a22123c7ed048d0abe12e87ed055d09163f68244851b1fb438f825d051917ce3f6825d0be512663f6825d09310b2612e87ed0e3e0b247b2442384ba1fb421147eb84ba1fb42d48e98884b1fb412e8424859b1fb412e82cc858b1fb412e82c484771fb412e823a88931fb412e84491ce50b4e00582d28bff1fac2ff43a98fd60ea2213c7eb084d10be3f5842e8cb33f8c32c46579fc6195a16ec72105b9106e3908fbd083520ce7f18fe690633f8c7f4482f97ce034c24980fe905b19cc5f8461f8c3e164c26282bb0c8e1382413cbe7025a0104081482182fa15a240dc1d704ae2066186843888532fb421488a10ec2076437684ee902f071401f81ca88d311a45f648158aae0f84579481397e2076440688c507d520461db8e8a8203040460880fe8e5723a4395480f8af2328c2ba480d935626b40ec480b81a6048a404c45b014e076a403caed0af9201673e82991cfd116e229845b17f9200e5f58bad0e6a16aa400cbeb0c4605fc13543bf97da0efc44e8c9110e91ffe12e87ed059a13441dc47fd94be29023fdc09f07d51fe648387f7948e28e23facbe701fa306c0804253812e09ec12947f39e7a3c7c79447e586d612bc1c487e885972c0c57b400b8fda0b2c3f98e190fe21f9400547f38512002a3f8c1fb1c091fb66e5816b1b991fae59b903484bb09745f3471f8e3e2fc2390c72117dd1fa683982a48fcb091c12247e3809e013407f47dd8b2a15aa3e9c4d11c0d1f4618885950a391f365f4803b0aee1f260b481c48f8f1ca43ec87c488172fc43668a230815015602a8039006d169e2d3859715e51efe18983110d2f25f434b47b992de171e0c783168b83171c2e081028f6b2eb45468b748f6336ac0998da8863f07641dd8733063d1ebe02f87a68f5b2a0c5ba47ab966e25a23d3c03b006d1e965f98baf09f9014e01c8053006d1e862cb856a8ebf2c0c3af479d96160d8a3cdcaed0a011e665f78b0d09511e5e59b86ad12d11e5618582d88f270fc419e4791811a076a3c7c7cb0e520982385cbef062e1c2a384c7090ae1090e30c85de814b2fa43e58717048631dc2c6408b814a022a3c6c56d17f91e2e3e581ea8f1323042c34785a002404a3c0c1750a620cf23bfce7d10b639fa3bec6e9079508ee6c2823a85c3012407d425d85c2012412e477b83fe0c5a3bccf291e791dde71587e91c591dd657684fa83f738ac0fd8e2c8ee33e6c22f8f9c8da32fa40ed868500821b42313c6270c3213f23b7c52118ae14923b6cff120011d9604b83f085ef2fc43398bdf05ed1d7e58583e10e6e2fa238ac29d0e6a1c523aec6250c2e13f23acce531cb51d5e5f587290f8a064c1c6429b85362faa3a8cbeb0e5216ac0c987c48e9f00ec368474782d2092a3a2c5ef0bbd1d0e2608741824a0284176473f85da049239eca970e551cee73e885f1cfd0f967cd83e51f391ce60ad81530ae906260c4816d0ae9) (ReplayFast.packedGroup 6 0xac47438e9c93671adc5f649af88be17224d6c08110a526865f387f5020619d43fd499782be140a38fc17d0bad0ac638f82b088631c7c21842c78e3e0b1a314c71f0c5108f638f823c851b1c7c14642c98e3e0b224cac31106dd0fae5f88b8507d51aa635481da85ff0bfc16c499381ba017401b499194ce06624c7c2e3065d17ae39785ea80cf110c03384388a1b185c312850c864b2fcc4d28324931b2fcc4d885009317086c1eb80b1011126260b385310a111fa67bd8f950ca6180432d85ff06d61fa41c484af085e4054802886f11d63e9c338898789423e1a3acce8b092a128c3ac4983879e16b24c0c063020d25d63b883e500060fc2209cbef062e104c34e851692e70f8454d850291bf1a9446f48e1922223824b8cbeb11360764397838c8fdf38ac3f78e2c92db3d244c58f4a92d70edc7434963948e23ec51f49618b1a257e63b853c92bb220c4458bfe92b71a943e787c092ab291c5f74005800a07aa4a6c0970209215e03f852684fb05fc42b427784fa09dc5fe48c38152230a4a3c905148e16da4a2c2ab09fd250e5f5827902ee09b24a0c881112e13fa49fcafd164e2be249ec9050fed24ee37b825884c7243c13149398b4a0ca249bc0b5126b130421c471f9d560aac75442458e3e09144998e20848b091471c49339c5638b46218e1892633d847af89a917e124be10888208cfb2fbc33e85709183124424e849317f91ebe5f6889b0ec613ba194c61906511bc60d387ae8ddb1bb437881d8917f07e40fa8bfc80d301a445f88c1019924ae57b8c9315dd24a62608030924f381c21b8be91c6a38dc0fd8e1905a9248e46281090b0d24867d18fa509423e1c327491f966e0d8a48ec9a517e1246673e82951cfd245e59883629063227427745b197e617bc2d846218c2e08fa304c6210c1239f473f8e751cd2312c7334659948e2694520465781aa15f201fc5070396071401f83f08837106c32c42cf8836195a158c2b1059d0a261448e388e3f091471d46599062196216bc8311fed0b46168871f05ae3cca48ac2d11e5d244e1688f2c85bb3ee416e47db97e20f943ef87db08f90aae1558be6921b269420c47af81a21eba395c8f90e551cf6481873c8db7189436d48ff905a2a940b486030a0519de4db867687a306741e848d397e62e0453e8b6c863f043c18f480f80ba234a3a5c6990e951b4e4078bf08d8b1b1436984f48a2f145c5f746c78d8e2fb234ac9a30d2910de2d4843691ef02a409148f59232245c0ec48f3970a13f2478cbaf09f923b64688bee91d73edc16e432797e62a6419348e58d5a1ef2471c2370a011e963d28bf291c31aac0cc47a5933a2e143d246a3933a1a8a46fc7cf0f85236e5c9851e8d4708dc5c286a291131b2444448d98986124218fc10b01ea0c7a06ac0d517cd235e0918c17024923561fe84028c03180432b48d381a2067c3d348cd8076040a464c2cd084a0ee40fd8e189187048c60c812691830134032824e90673e8c10bc8331f66085a24dc8a5093522fe0368073049d01a6034806f049d1e2e3e7878a917b22bc1418a4717e122ee5c7851e854f2fb4153857c9173259479a48b7891e2fba331cf4918be3d2a16dc66305b522d62648063024922ce5f68749113613fa458c3e317cd22be4d48bf08787241c1e145b197e613e463385b0915b1be437b83ba91531da45488aee8b47167464485a284a314c40bb876e820304045f341418dd205040a383f080d7092c0358250914f2fac73384a31ce23a1a162cbe71b0a0b12452ca4717dd223e02081f7039d0fa613c83e8814714740518524911b1f2c39487c48b672fcc30c82150b6522264d986dd09e921f65f681d90dee13ba15cc12f02620ae4176478d8ae61e3224ace8d092a399c73847f7934a1fda3bfc77f0e7607aa3a5c74b098d082e5238bf0840f081c1058bfc8ac702c42b1487b819e03440eb486f90623fd2430c887162e147a42bc5970a39099e2cb8524800f192400382668e731be437b81d88df7027c337455b823a30a408f441d97da1be420e426796ca2fb413386f90dee08da133cbef04ce291c5f84267920a28e2003c00703fa2fb42e285cf04ce215c37c86f703b2156c2ee46a3975e2dd2339c3130b711776485858711ce23ac2dc455b8df207f437b81d917e203022a9c43f18aa10f2133c64904ce2fc40fe83370506291c5f74267800e19242e285cf17e22694133441d81f203cc20e8bec84cf07f428c8beb01e6099c4888a37099a152e05a843e876701641cb40bf97e21ce42ee4007800e2fb42e8854b000e17441d9807500ee02fa2a5cbe9034a152c0ae8be88a9715a4231876109dd027e04f8be68a3321845f644e780b2076a1d9c0070ba217141d9441d910a1aec2be4419970a2dd21d9cbed10d21b1a148cbad16e906b6001845903b502fe2b48bed08c61b1a003cbf1134a07f45f686f90dee07640038319017d05c61768106818323145f740bf8d462fba003c00717da18f432185bd0b8a17442e780bf0aa6030423181710cda15dc5f4417197da1be40fe86f703b22f9c0c0807508c605f41f1887b013e2fac5f889a507c22fbc4808a47118a0ecc3378a2302922d4444640c18a4a139c2b440bf97da1be40fe86f703b22f9c5f889a5017e19ec4658b81083a01d423180c117da232c4d2807500ee05c4231866d10fa)))) (q (q (ReplayFast.packedGroup 6 0x2d454e86af0a2515d63668a230da5144e21c88530626080418b896e855b16042f3849d055a08aa233c6ed1061113e46789770add10a62518e6882f306740bc4239816a0adc2ad4233921e2c72112c90f163904ee41188250ae903a644e8466818b181c1974079948a198c427403f97d22d045f78b4317d6188c5f68b2116aa2d145ad803f018a01e410980e9168212d454b8a99085103a626080b511fa206c40a8029004a27641ef81250a5e0bb45f340c5807e2fa45f78bed16aa2d145a08b5b169205a45a18b2117d6188c4a188fd12e620544ec80c50a2614bc22786b504da076c0748277046608e409d882e807f2d045f78bed16b62fa40b48b4316422fac311803f0422084c26080b5103623f4579897307c208945b081c4807f2d045f78bed16aa2d6c5f48b4502d22d0c5f5862311fa2bcc4b983e113b200fc289823304d92d8601d8be696b71d845f64b599e7a2c4a5aacb5517d22fbc5f98b41120a2d2a5aac76117d92c865a08905167e1bdc37c8b210ec22d2a590cbf3046e2bdc1f08b2096972c7457983e10e012d0e5f68b4316962fbc5a084b515322a5c44d873909dd2d3e39c893c96971d845f64b4982d216042fd8502968f285c1db8e86968b2d04541876109692d0e5f68bef17d22d045f9890502d217bc3b08972967f291c4828a389673115422e8bfc911b2fcc30b888c828b05140a04b2d97ce14c415c876496473a841634839907213f2590cbf3149e13ea207c45f081d206630b81d705c6206258fce3514692c765798cbd15dd2c5628789d8959b0f5c566442d885a38b2589cf5314892c3e04b8248961b0adc1404afb81aa24f257ac6d105da2a82572ca470e720a0a56fc2d507712b7610c821b03ad2b6e03280730aa52b5e2668483147d2ade10c85cd156d2b460248532959f3e6c7ce8a6908ba11541034acd816210e2558c8fd1561093e622826a849b0934618824e95970ee472e4973896a25cc579415d82ba0732564c3b90be12b1e7cd8f9d0ee2103a354c61b0e89103e51186a8846308c42074ac39ea629147bd4a179cba285a560c2b11cba3a7450bce67114e39c450b4abd9f1e20ca55dce9d056120f61dc8e5d1ce1110e2218067107909561f48254957310bc3f244d3816a134a55bc21b1566075a4d9c90f13652ad62fd8bfc95670c2416c42cb94f60b2a06dc0db01620472558ca7b165e0b2a3c7c89b0f1d1d963fa8be700821d940804aaf91a22e040c34aa787fe226c4348beb188a02d41354aa587aa1a42551c6a50f812a8605588d6953f2a344e0c75510e11c9e15a81208e1b1c3439389c082f308740bc44af895e075a3dacb850f692a7605a855a95370ffc2774a898e7228e243bc5ef10ed2a065238905148129e65c98b8d17fd29de1468f1e94eb12741154419951a2eac20c47198e322ac2315c5fd0c55107e462841e94e7283c3694a7197e62e1427d4a6f920a2be2536c8a3001123765f687550af915a60b08568889f144c227478991ba1e22438c8fd10e129ae397854685d30f3c174458b97da1d542be41ad9c3206b20a1c1430b1506b621181ac94d31dc40ed8a5d9f3611647ce48e9960623f457c41ad87721f4c464416f9f363e743b881ad07c9055e0b78156912702ec21d42fb85f6224a465c8cb11d2161a52cc7d90fc207aa497c15d125d295e73e82951cfd29560ae8568911b0f3c1c047c78f8e22340e54a4f82d224c20d1c1a3031207aa513c039144d12be1718416871312bc1c445e18bc2179c5fe49db8c062e5428149c991ce0dba498c6031702140a3f4c9db0fd1232672189c911911ffe72189c90ffd18ae498862a84bb2724721825c8c6f24c431b439592620e52157c9c9055d17ce4e48e430be512664e48e430931108e4e484228fd7272472187ea884b27247218424859b2724166423b939208ea1dcce430771112672189c908910b4e72182d28017390c0058e4f1cc90dae4ed836a8713276c1c44a4592623da251ece431c9928d67218e4a945b24c47b5403f8a0e28b401f4a2f8c0617bc27d4a2d8a261ad2515c76116062a0c47e839294532fcc2f086070b59289e0288036944b2fcc2d68c4909f128860af85688e0305a42f7850285930acc09a88f68193141c38085030192141a146ce4312622724146862b13ba0b223f2c9db07521f9250fc3b71ccd118e231886894372fcc1c0821905c5285e7448e530be128565818bee94272e045f84a0b8c4609f2500cb410b2e2bba4fcca8d097517de2fb82b093ef299c4b149f58d761ae24f9cb0315062bc24f8c96317dd27be0468085039927b646889c282af055c2b449eb97e6269447949df877614724eec6631e69276e82d862520b9125673b8494852b0a6414a81da82f3057c0bc481197d639a473a881093b3142c61b850693af1a045f749d58086076a4e9c61b1389244643790049217242c48881d8862b0c541d749d18ec212ea35fc1a70d7d273e2fc843084a705a412949cd8bde1cda129c2a304a5272e4e48d950f620b320aac16102a920364068bf0858b0b144e4cd6f01aa35c24b5ce5d1ce225aa4e3c9131e811cde2bb87369213240c48481d8938b19241e7874493872fc452383ae8cab0c4432a49c18ed2151a4d7c0ab135d1aa622c8a1d0d5126fe5f480410066070a4dcc0490add071e31181c6936f0c443118842936b) (ReplayFast.packedGroup 6 0xe9c5f9888912360d0c5f789a5148e28fc4a9870882ab018c15b81550ab602bc26e4bd597e62e145d0406987d201a40ed4bd3975610120aac21102a9033604b80cc97a3075c1fc81549113167c2648063105a0c444444bcf856e2faa478cbf311e12f360bf8266878b29445e642f594120bd434e83c491e72fcc4794bcd96fa147a5dfc3ff12890b0606182c105ed0a4e149824895b72b6c0ed488997de291c5e647e58dee22223c2c7e5084e3ff41b9878489d713ac29343a7874e2f3c5df85650b612f3e2cf8bef105a018c2648a4706222f325a5c1ab16952f365f7839111f625fc384c70917dd0a5e5f38727107e030c3fa4293852e0a4c0ed47e78fce11825e5ca47120a28fa5decbeb056e2ef21e8c21907a12f2637c86f70e72042447a8586978f018c15b8ba8896712cc5f74bc5912a13fa1fdc17504cd0f161e283fa89670e4447d897f0ae112c604b8102858312c416084b280d3025c0344147828e01f25e1c6170fa11a3e34785b09783085430d832e977f086410d84dc977b2fac30c817f04d12eee442857c8d1f085434786c6931f186c4c743a7874e2fba5dcc16707c6023c2844bb5835208640bd85688cab185c32a43a7874e291c4d2882d12c623ec4a98b0b0ae1230e09588c2916b262c0eb8007025602ac45a4bb382ea14c43b748e784f2239a5d8c87b07652ea62648a9c969706a40eb43a7874e2fba473c16707c50e9e1e78a47068620b42cf8b0b120a0e9c3aa89051616291c416857112ae239c54c8af8874f12f42b88a7f0f02119418886170886016c1d3839081ef018c261897f0721031e2ef83e3018e1c9c15e812101ee03c4125477f910a1dfa473c8fd133a2d2c07c88e7152e1c325d3ca930e552e8627e8cc309f52e7e09588f6930b034c15b80b512db1304429477f8afa320427f46319e6a18d43188f491e9625b47a0898512261dfc5cece87058d17960cd81da818b1794062496b8d8225aa5b8c91316e12e6e03581da972f22542d54a759f1e3cac53a49cb97ce36144e54b938032005c00d86d0971f3d5c31b4b8997e6185c1974b87891e3c825c1c8d10e0123b6476853296ff28cc277433f867e2aca315cf35091e18aa5bdc73b100a10b25bbc89b055613fa25fc493097d2b3e24986e88fbf0bd43ef8460801329845da88ab00111f2615187c894eb3cf456145fb97d229a456780410385000e3bf800314ad0b0e2fd8a74854b0b0c1524a73920a2bca522c6f514892896055812485230c64148423397d208cc2bb87008cc7198c2ba81ea8e0f0c5c383471f804e00ac1cb46cd843a1c7a2b7c603170a28921cdcbeb11360e6a09bc97d0e4604dc2b744598d9a29ca0a4c18702920eba103c459040d0ed637a83b485bb3e8c16e48d981a62362557c9151e81175610f85d490970aac41347078d4a25ba1cdcbeb0e52212c1cd46f3862e1bcc35287228b331b043834233955e2fbc5f6859904652dae63f838c8b3328ac446423384662fbc47d8bed0b322c0c3b08b3f15f21be437b83fc94fb2e0453e492f834a24ba2a5c61b0a95181e30380a0853b1b040ec86ab11360a72453c0cf16d50b9630b8a1b05c90e6e1c68c7f07351f5e4538aba8fab1f543eb8bfe96e708ec16a4b719e8216be7ab8a3c88ab0f3c22a423396822fb43b0823288ab185c2d7420788be11541034aaf8aba2aba5b7c98b095d02f605e830308752da61e08b688bd71bdc39c86c10bd529f653e829096db297c4b14b6b816204925a3ce531cb6125c5a34b698d2a1ce25b3cf951f4d2d9602b83f096c7130455c4b4b8e722d6a55cc0b511ad082671582091c5916ce2f785b2955f2fbc5f68b4117d224143b08b4a945b1bdc5ad47eb9ca612644e78a1f0fd50bce10f82f292470b2437446df976a1b7a417c12b025e04b4417457b948e270c63e857a85e72fac15b82f2885b10b4715465f8c06270a16bc2d7200a0dcc80a865f15711c36480810f124518a6548870c85a318a4168423d847a0b42316c6290c590dae11e862c85870dac1614637945a18da54fca2d1f0128f65168f7e85130a2451e4245848a28f2163cea3058d28d671b8a348d530854354446788ce2fb24b5c96b17d915d62ba8bf08cc7198c5f840e981d22fb253fcb2f153d232e53f88ca942f2abc5f849d3842a274a36ac6f50da922460d085770f4118fe1558890855b18fc156498b819e262a39ec9ab0e790a160b58284885310a450b45f3808204b40fb805700f910c62f9843096c3150c2a282ec95372a6c08e4b5b948e1ff2393c83f0e4e2ff25aac25912122bca5a4c76112d51a8641f880a876704b41d942358d4208d25a2c0910ba904ce3578133072d2d0e1ff812089f317bc27c42fd85fa0b62590c2ab0af9067e0cf819d03ad1fae3f584309503243c5774a6d976629b2531c179061d25ae44d84ee885310a44b542b182d6092a12ec25d056129165318a808e8f17bc3a345f98772125a2f9c5f3076e17e2276ca47120a28fa271cbe909c613b40e4c1cb18220722493c9271469290e7aa8a4492e70c340eb494387fe13fa467c2ed11ad213e5f9823714e120c615986e8902b1ba440a482f82621784196442988523a1a412c3070b71208e5338796902b178428546ed80e610ea35ac4c91599198e4678a1d1385142e2858c330a09179e5218a5b147d081e10381da8a27)) (q (ReplayFast.packedGroup 6 0x1bec15847cd927a2fba24dc649019a2fba1f9c7310b3109365f785bd07e62e0432489a50002173c2e88bed148e234406688fb15ca0a0c5f38ad71516035415186fb16ea209c3e68a7d09362fac1f483c104991f362e785c5154a0c342ac851d0a4e01fc22143f382d20fca3e4c8fb0cb10efe1df8bf2818b26940628bf287072fbc4688bef16060e0a3ccc3310f0b3304578441397de23ec209475980da013421f404f80e2013c21f47279cb6204473b87588dfb060439a82688d67297c48788ef12d11a3e155857c8d072fa42bb81690d0a06840e4462b8c461112303c4bd0622019a149c5f50525112622183ca88530b142d48e21163e39742248429018117de1868a0a8bdb188c059892f1035178e18681c68b3f17d439b458d97e6269427d40a597d21d240524573813e1b4a2b6c0b3125e19fa0adc15302b61b4a2b4ca530291155e0958aa0839307245f44555812203da2a2c1d70cfe264a2a1cd950f62108a296c3f10e6d145e42a86788a0b3c7c315437797d20ddc3a4850512ba257a282cbe90e920ddc2c644db915e269430b85ac89672fc44d386b2893f127c5f344ab908a13445f444a7816e1bf408e427197d6075c1fc817d04e109ae047807f04d5126e5d6862517d602d4050440197e626c42004499887e10d6266896888571f245f443b997d20a8c3e643a792f62cac4b7413987e21ba402b82b5027204821d1cd8517ce36543d887ea85af3ff416b425d949222ea0aac21517d622ca060c2c50b52388458f82d507722d1c729849904ba287c2fb40bb8c2e0c4435a84dc80ab01541a0834717de0d0c48d80bb0fee2fcc24d89a90aca13e205dc05506861bd45f386f90dee0d1c1d383a3134a229426680bb063205545f584db16de07f439c80c10bc502ee02a83430746269445284cd00c62f9c37c86f717de291c1a3891b074e167c2158311019619a421a8be70dea035445380b110be04ac0978131023a0fc415e80ba886b13740fe8739118a254c38443a380aa2f9c37c8341068e246c1d38bf315ba0e8c21a85b116de15440fe887711961ce221ac055074e0d1c5f38bf30857167c32a8b6e877f186419743a3821207f45b7435787e2038e182852680ab2fbc071835700aa2fcc47d87f6873b059c298850481972fcc5c080ca86af038c5f786f90dee01545f989a512c62594154c237138106a615484a681c72f9c02a8bf301c606a443584c3178e0b0c069884717d626041ab8a8d09b50d5e09680630b3e0c441f887810cd2149c1c882ed0c3a0e7441f433f91f62d6a0d4cbef00aa06a453f8bf280d3239c03441a989b206a2161c5730c820aa416142979f46196c4378217200a3fc480a87848353038c1df8bea81ef05a443c40e381aa1bd40318b0d00aa2fcc5f580e3151a136a071c6f517ce1d5402a84c300c603541d3859f01c61a0c0d4833f01aa01545f980f715322a5c39c40f789862fbc52385730ada0154031859f080a18945d983db06220bb447e866901ee0e440908799057a17b414b433f8ad6276432086470a5614bc298852d05721c9c4a188d709260aac3f181db07420c441c841a98986018c06a81ab0352159c2ab89d90a5614bc298852d05da048415a82bd04ae2302071c055134a2fca065c67b09f5031e5f9831917a503164d489a5178101565f3805481771e344ec405597de02ec2cf833f1616132402a89a9018e018c1d3842b072223ec4bf80c5148e167c0fe8ae5118a12ca062cb6f006e17b428b40bb8992015434785ef018e018c5ef83a70b3e156c1ff82bd0d8e035406580cd18ce0c0c449839080ab2fbc19f868f0bde031c5ef83a7148e1324071864311f6033455980bb016e02ac02a80d510f60a0c06f81fd1346269c4b389f50211015647d8a470b3e2c2c2f78063018a015401b85ed095225fc1c8830303b6059c2aa8502818b2acc5e3863d0c8617bc0318b6f156e22d41ab88770ad20314312856d030220fc5a184768177018c2cf855b07fe1b1c06a80cb0606110405d839086af2acc45a8ab7065d032e2ad88d7056a04c409682ed02ce140c28280cb0f19038e2648a470b3e0cfc58580c70d1e018c5ef83a70eaa12ac2b589050ae6038c2a18ab30746269449e8bcb0dee1be44b283568747018c27c8381145200dc30984350e4e17b41c883a30951150e0688afb156613e2071c5ef0ab60ffc15e84ef01aa235c096883f019614140b382ed0c0e03364cc8b6c8197151407180cb0a860bb406681da867f0e9c0d581a916dd031e34780c7178e21745f540c7879e19242cf89470ad62fbc4828a470ae60f84255868f074e236406389930bda12a418880f6818f0cfc24985ef01a6130c324806316de2b740b080c6928f0e9c0d581a916dd1a3e37a868f0d8e22742f78bef148e251c4d48bd8928f2fac5238bc1134a2f62347cbe10dea1a3c4d2894697c31d5407489d317d5250e031894302410eae5f788fd07552f7e5828bef11a2291c2cf8311096500de0688036928f251c5f7433f879a0cfa53ec9a514f92f761ca863897b70af42704bd98c9224142db44b380c613242594bd78de2075a1e2c88b07892e2e59789c08a7b221438d853c8c2b26645c58a0d13d9133e30a84cf09c1229648d88a5147d14fe3e7853e831b063429f4889970a0c022c6c95d0b190bd650682f489f32b7427c43a7905a) (q (ReplayFast.packedGroup 6 0x1e820d6c2c503591cee3ff88c917d11c4e18885d08e1b0edc39d8bea889b17bc2268bf285130a247158245048e381c7028c411c5906be5f68763035d0ac61588bf085eb0bd45f4424d91fa09321f9c0f507e51c1e5bb8bec8e07267c5164545842a20d2212cb4b0a8909b6212826c89f313e45f94115822a1c1a28bc98f17e504de09b8bee85cb0b945f941bd837a145a378c77f17d90cfe4cc833e8db72f045f9445988b22fc222ac45517e51b3e59d8a6c8d1b2d245f6441f9336107a20cc99d08311a1e4f68bf08b47168c5f5461597d62dac2d5441787aa105a253c3ff094d0f1658d83c4868b18545f84061868a018233dc9ab174d084e1098b44868f0d1c37845b38b662fca32fc0f90e1917ae00d801709551746311843a8b9f20b401f457b8c460f6a2b6c6250c3627aa2afcb39039715ec5f841418a1205040e54387860e1482139c20107ba07ac3018186823b25045f6406f97da04745f7834b0692122c242891b0d1a01bc37c86f7049a2f9c2b68be880df0e1c08e8bed0696122c24283490d1a1d842af847f091a09cc546806e84e72f9c08e8bef166e1e742b68be880df02d43118bed0bb213bc1ff889b10d216f4091827302ee01bc0ed83f1060e149a1c3c11d06960d241fc4367860e05dc176411d97de2fb424584850d9e1d842e7847f090a123448d811d06221c941b381fd16820e1c25a8a970e72174445084ee8ba302d454d43678e4a0d0c3b08bef13f2199a08ec76113e60cd435b8b3717d22a5c54c8a730e7204744d88a5f14820d9c5f386af0d5a2a746108a9a823b0f8439c8b370c461d8449b83130f7e0c1c411811d07fe21f426386ab125a25ba08ec0b50b92188c2de8123023a013c3578bf103b625bc4d2840f07ba249432f45cf81662f9a2dec0b51251158e3438be885f32fb43aa8bba835b06b417c455997422fca2a8cb3710e105162938c3d0a45050640b8790827f05040a2813f07e115264cc8a448a3b1bd453380de89bb2cbc4568a8088bb2fa41518169085630fc0e144298f0a2bca1fdcb0317dd0c16182893887d7005400882e30c3610e21acc4cd098228ea1abcb1f09a2249a196c76317d90be670c8be91c0a134456f42f790ae1472178c5890b2620fa160c75517d10afe18988ef08790a7e09884b90245038e17682b901c50a1e5988a8d0f3900ae1ab81da800f2fc4324800700560a0c5238bee800f2fbc0038be917da1bdc37c88fb049909d60bb885284db10a455d424d846e2c2c48f40f783b60fc41fd408794be0d6203fcfa5042d00ae4d28bf0800f2fc403f85bd0ba203dc03f8087139a15dc38080b9049a16f42e88be71772025c0ed80910d7e093400b800704da01fc04385770e0219244e680b902d209342de85d10c8609d44d28bed123600ac0138bef05ee1fb452382f917ce2b5c42f88b1050e0a8c44781210e3e024c15f427597ce00e40b485770546073c019803684db075c0488be681ef03dc5f3420787fe00c2043c08717dd080e5f687610bb1021e03f85bd0ba22f9c1f7809f01ed01fe2bb807e810705fc15b827480ff2fc403f8a4717dd01fe5f684dd0dee0354196807f105a09342e785d117e226945c283eb075e027c2b18087049a192426e80d517da2fc44d2807f105a0fac04f8b85075e2f9c37b86f90b7a171431e86430076020c22e820707ba2da433d8203107e162429b85250a4e0604189829f0e25080e0538be7020604041508b390b12080c29b85490581081e22f80a717ce00ec176820703b6040402882c100f9020e26e8be70076093419685cf01aa17445f889a500fe20b41f5809f0ac61afc2de85c50b72027404182a305e1021e0eb81fd000e242c56b89ae81072fb45f386f70df20f7433d85dd0e2617ac0c0826d10d2020c043866d0391137632484dd17e2291c5f744dd850626945f843618d5e25a2196c64913622fbc5b68bf0840f1174103429b89ba2f5a0a4c577132d01fe5f6824d0b9e16f42e286490c7a190c196891b0aa215645f889a5170a179c3f68bef148e2db44b187f715ae29943ad86f701aa1be45f88bef170a269448d8be7004e1c044f68b690cf62dd403f86f70df219ec5f88bef11a2291c5c289a5016e02d45f5889b0bd60a6c386814906262c4458b870306c101fe21f81250e821b6c22e883f0e1a14dc03f833c8eb71f8c3ad47cd825628923acc85d17d50cb63248be717da09342e785bd0b8a2fbc47d87cd17e22e144aa8b6d0fee2b5c06a87e30d7e1d6c01d8a270eb223141d789af14560cb23accbed11f62fc43fb86f701aa2db45f387ed0d8228ac196812b0eb2211c5df81028eb72fc45f686490eb6075c0fe8ae48fc7262c5f3475b8c922fb447d8bf10fee1bdc06a86f916da2b5c2e785d1021e231440983af013e26bc2b1875a865b15dc19647cd934a2fc203fc18100fe1c4c285444983e607dc342830708911d6e00381d6849b09345f8471383b219ec3898598863b227c18e449b8e620f0a18ac89711461182158c461062909362e7824d012a126c2e28bed0c9200045f78a47134a1f3441682b107d61bdc39c86f911f62b5c21c80b7016a2fac5f6875b113625c440e84fe856309342e78095093617145f686490ba216f40008bef148e26943e68be70dee1ce437c882d054623ec56b8439016e02d45f5872f113611dc5ae8b510b32) (ReplayFast.packedGroup 6 0x23220a9c15302da16720acc76305d9008e0118bf0829f1c244af402397de291c14386f717de053c0ca825b17de19ec5f480230df22694148831d11f61ce45f38b7d16f21ccc0b485770f420a8c0de895e829f2fa40ca825b00460ce40a787351136250c33d8b3d04be1b043a88a950e2a05640f5869f15a6273214ec1b702810a2e330892084bf2cf414e4195832a2a4c54a8738832b26940ca80230c062dd20cac25b01aa001c10a861b0bbe0f541e783d70dea2f9c0ca87351136008c48686f90dee2cf45f7867b12c61ce43608599099a0c8414586af04be2a720cac19517a1096e01180d517d6186c12d8bf10dea1bdc37c89a517ce0c64486821513160de412d89d317d50de61bc85bf07aa239c1c286f70df20c644d2872b17dd0e1639c81fd07e6075c145827b17de23ec4b184cd00a219e4297875e86f3001c2f785de84d71afc411425b951a2322011c02317cd06e618180a70875008e011873917de19ec5f84173879e2612011c76909ba03545d68beb0dea008c5f48cc316be1da40fe8ba51732001c5f88173079e0b8c0ca8731167a0de448783930bce1bba0b9cbad17d618940b941b78172140a028c1db05da01441cb419589a627c20b9c2150e89008e5628bf101aa18945d68bab16be1bd43b481fd021e042c5f58cc30aee008c06a8bad17d602d410f83d70111008e0118beb02e60f3c17184d313e105ce5f582b7016a06540f9817304d6059413c854c832b0adc05a898510a613344b18bee80470fcc3988b31032a042c661810f07e605ac5d68beb000e07f405a8b5f0b7e0f5417186bf04b614241c98783004614542b54195921e2ab457c83ff09fe09840dc8195036e0e144e985e6955b05ac2bb8beb016a243c57c8aad0f062bac0d383b895d7075c57584cd0982258c5f74aeb87d6214c04a826b0a0d2b163b484dc93e313344f840238cfe075c5f78023004e258c0e28bbf14a50f664d283d894872bac19249f591a22fba4eac6f50f2124261e7895c900722044ea46e391f61bca275c4eb05b117de5f98237064909a61348be680f301e458943bf97de242437140ab97e60f3c32485ac808b17dc4fa4035806a01141cb404f8156013c46b438b97e617bc10a83be82b32cf45f5833910062eb439a871502b21d441c58ac485d3005400782e88bfb2c4c52189dd0bf924e6185893895bf04340858bed0ec21ce44aa4ad997e617bc5c44ad78d86271256ac91b06862fbc358c31706362cf435286b0837b2fac0de8b9706b5058e1518162959f060439a8bc295832fcc1928cc313d5256e0bb85310a41237e4ad8c8911bd2ade06a84ee95132a6454b8aeb15112ace260812290b71304069855684ff216c13f8bea94333e6c50c8f9c91e72fcc4ce88f2954315dc3d0420f841e116a545c5ef0db50fde5f5861907ed2536095894c807f029c01f8bf0946f28dc5f64a2d9c3213445164a7d8e4e2c8a2e2c6250b8a14021c7c6af071e0d4a537c52f0a620bb42608107108e2d92536c5890b262ff2529c4cd14ce156a2f8c597061a14a20d6c1ad0be120fe59f89a7134620fa514cbeb015a10fc137492784b22bba33cc76116622be2319c3090d1518be317863313ba3d021d7c2c5124e0ebc5f68be70f62381c5144309899202d418483ea85ab0b1416a444f905a140a1dec44f17dd06f64bd8979037a0ef433c4a4980c6130c2ad4a45879e24da51bc7610bb128b67108b1e94531d842ec8d951b0a1cea512c10912c5287e7498b22875f08547498ac086770cec5f640fb97e20ebc52580fa8c4310a43104a0f93520f3c2db43ef813e0fba505cb410b2e1d243e04a07893a2b3a4fcc8fb07691a8615986a093eb24bc0eb42e997e6192434582e88cab169432a49f39cea3a2a4f6cad515b22ffa21fc06500e610fa472cb3711c9275644a887e93572c0c53741f180b607dc0f8483f84b220fa464c90f0d6d20fe4828b03085120863b08b3115dd1f9e30185ef0ab114ee58588c886bf23ec1af42fd85be0bf2191c3230fcd0bfe16f82fe89cb1a4427287048a6f243c28e441b82c2208216bc8eb042e106c16b42b9857214dc29d883e8e37180c39b46bb8e361aea4cdc1770a49234e4d288d29037188c40d49978b1214ac0a2499597da1bd4363499381a6035451b498f82c2005456e85ef00d5260e1ed81da92bf26e42b883e10ac50a0645083ff11360a045f5495d8c2e177a4aac89b09dd251e0848ae4928716ac0ac847692831ba4284490b8c0617bc5f889a50ab123b607983c30d71107e547841e91932414464408d811a2752465c6d7141e281a464c755085120365f98645130513d604f880d09e922ee5b0883e8d370ff434d48b5966e256a453ca5f114b26642764893966e21da065cbf3133a032a43cc34b144d21de1fe88e890d708dc5f948558b2e1e0442a485780d614b242ac3db01ee0bb4422c057020d20d61a5880e86ab07dc02b812d00820d5403e48239442075a3ffc1f302ca073a3f5cbf3134a032a041c3e901051f8e5f78a4711d915e6189899481f715e404f80fa84a318641284393921e0e4a134c0d30fe9093e12782688ea72d044b446b98ea61ae23dfc0c517d51aee5f486bb0a711e864168b8287632fc41d7815b07611e4653387c88f0b2fcc324888c8eff035457a476397d205940f981c88ccf0c44333475b8342))))) (q (q (q (ReplayFast.packedGroup 6 0x226c27f84ef055603545f386fb05da061c41381030a5a01244dc87cd077a237a3e8c9d317d51dce308860517f9151e27f887d04c21dcc2a346b989822a720becbf117de00a40d38be917da2fcc3e8832d0bb226945f387550ace263c05a89050d721d542b3898f016a158408581ef021a1bdc5a7842105862a6c0128843151a187c0be83ff0d8d05f631185bd1016211c09f879302fa149a421c7551616241459b8af88d73210c37c86b908421abc54d4843920a2c2c3aa8237166e2be2411c4cd0982258a3e8cbeb03da2fb43d786f7034e2fa41968bf3166e08dc3e844b197ce04ac25847d190e22fba3c4c4a11f0e3e3a39dcbed0dea11a2359c88917e109be1ff889b04dd014606880508cef2fa42bb87628bbb13f42ac862510a9083e59786b2841338ac7168209041e12aa275c76915e112f63578902893f0a8c0b4857708830684447443197ce1ec46c28d951d262fa42688e05074610c442e8e68881b10ec6338440873317bc00389090d860e621fac84b09fd0e664e98007121212f4000815317d2086c2758adc82a72fac5f6889b0c2e0f3c5f788f9000e00043aa878f04320fd44dd849f09fe220c4458bf1118a1c2418b8399030e054c5ab840d14461772275c6bf07722f9a25ecbef01f20434126882517d1122626088ce88b719fc44840a5814a2fa2229c7490f1d029644280a4888f3cac223440785c625721f5c5770e010a2e1458bf087c7231c33b43c397d215dc40b439f858a28b470343419c321cea19cc5af0e66277479e426589860eca129c0af00c60bb4067839e817702d4018407187861e240ec406d8b2a199c0388bf300da0d0c5f78bf1019a02ea036c4c90622245403683f10b2a094c188859500e22fcc3338623016a2fbc1328bf309ae02ac1e784ea84cb099419c83ea84cb21ec5f3425384a600d402c839084a72fb431183e30ec21f440c088a111c901c6188891500da0fc42ca866700e2132402c825306822ec45f34253872200d45f780d50406034c5f3420391f61fdc5f840ad97d215dc203407197da188c1f1876111421f440c088e480db2fb43b085d900da01c40698be680e301b430f820300e212f403780ad0b2a0c443348667132e0b24092845b00be190412b88c117cd080e03684bd17e202b431185950cce0c44389844504ae12241018bed0a922fba101c05f0f9a2f9a036c06d14be2fc4101886117dd080e5f385950cce2fcc4b9812b13ae0b8c1c541a9905a072a036c6230622165433380ad17e2080c264871300e223b45f9807308a601b448a87d117ce06a45f38bed0c460c442ca8667015a2fc410184c90e2601c44768bf300da210c45787d104a62fcc57d8bee84a7211c08082651496094c544832483532fa40d488c315f62fba0d4c3ff04ca208c33681a893af132402f839701a22f9a476c8ed00be0e5c0688be692e72fb43b088a10dea13ba1c9cae915ce2b841c946b7846e1ada0bec17d12e5263e5f982150b6124ce2fa8ab4908b04b442248018aee276206ccbeb016a03646228800858b0b1458f8a3512660b520a3c685028e076a3f4cf7117e23ff43f4498587fe228454e4961939e12ac564495f8bf226d435d8955876e21e2490cb1f0fe2074248ac5950289237e357814a8313104c3858ae111bd056e0c4815b030e23144b848258c92185c56b889088af291c4fc44518d0a2094342845108ae22fa489c6c717d124365f5868b1779240e03187bc8d6b185c18886b48fbf28343ea87de87ef08741fb466197d22c64330453d8a7a2fa2476c2e3136d239e5f98bb511bb0b8c56c46618d3219822b8c8d1148e15c2469c4cd10311b8e52f86e290f3399c56444d597d6226c23b4421899a130426a441597da008c277432f882a10841974861934a13b2411c2bb10611ff63b084ee8f572b742d84783921e1eaa3a8c9a517e617bc06241d183a22c7c51a893316e51cee2708e21146a28b47038b728e6b10dc56584d11c0d166616985988b7f13d42d48609070a16fa157c4e1055d1cce7ac8a3c8e573d6454f46379eb218da38acf57153d18be48a862e8e0724547a146ef922618ba163ce89058d1aee7448aba85130a2472f467b85123982005c289001509161228e5e8b53091473044f5848a002a24bc73b092d10de39d8e5c858b0b1421b423b858a16a20e8c23b086d06fe07984f4837706fc0dd81d117de0d6c47d870887e725545f6410f821e0fca2a6c8fb0e0511e63a48897110621fa0b6c4cb02d9107e0d28a548837084420d438f972221820cec0f511d904564698bf28227044c08a417b833a05ea18ec31d17d90de65a0838e81bb037443c400f801e263a1abc903083d0ce60668bf0847b3a4c16285a9048a365419c87b106ae0de42a6823d164611e439d885d1c0d19e647d87fc8a9b0de42a6466197d2221435d45df898208e22ccc6090b31153611e854d1645175e47e86b68b7f2c8c11e459994fa08f22a6ce61102114561938a970e7114165f58e69076e183a270c23b0b5111e67308e5d09290f8e0bf823e870b2fac73384a313e50de60058e610c110ce66ca87b1055d05ee0bd85d6864314145f7431d910a237218cc96117d10a1e4eb80fe84bf133446b425b8aee1afc2b541bd842a239a009c013001a2b742aa419588f202220b6c2bd0c261914270408f811e0f8a011c023151a) (ReplayFast.packedGroup 6 0x7a63ea87da83cb1d8426e868c81b72fac42e8beb0ec2022412e80e917e6185c1ed8bef11fa2f9c069885b113613fc15580db03d207940f08a6f0a490a2e79a8aaf0ae10976703824717e214dc6ca81d10b520e143b083730112399c5f584a309ea183c8248be71b0a272c3d885ad1ce22e741688bef1e3e097474987d684bb123c7b884a3173a3cd44e385af0dde2e3c5f8890f1f5e4074794828b1e7a3fb4589825d09660b5c1fe86f910050b5e7c38f930c9a3dc45f88faf203a1fa47bd86711fda3e3c16b82251f462ccc592847c8113160c0448a37178e2f9a044c90f01122a344104291857e126213fc0d30911036e13f86d081132fc44d280890eaa1bc45f38583016a02242bd8755110a036c32b84890f022d0418e829115322a5c39c42918eaa2a0206dc08917e22f9c4428b850b061b241488127121e13ec02e831d0dee1be406d8237069d0a4648785e6811302243398bf08113160c15b808901b1036e48780b50dee1be42fb8237121a000459b892681132fc45f485830d3205e448789a5016a2f9c04480cf0e0502265f38583134a243c5f486c909f6017404480db0abe2fba044cbe90d3218c40bc890f134a02d45c285e70d8a1bdc37c8237052220dc04486f70df208dc440888710da0d945928a80811313fc49d800103ae1a2c044470381a2234c4c946c5927a2fba34cc9a5170a20e419289eb064e090454b883704b21a62318c17905c513ee15b88450af602d431180a914a6076c4ad878106261d4a1e9c3cf07a613ea2c1cbef11fa2fac0f3c89b0cd62b7c35b40db81a613042ab8b850eba036c1ed805703cd157e06984c10aae2e1447e86c9134a1d741ed841107e2076c1e5820104fe1d8c3c083130ed20f845a083530e7a2d544b78a310d8a0c5a208c9a517d2034c5c9884505560a841ff82bd0b0613fc37c855e80f33cac79e807883cf079c3c081da869f0d3c14843e391022f121a7c8850eaa10441f1834f112a0d92145cf350c62271c1ca8f2916b20a2a339c6f50f222fba13fc76307c2169c3c041e39cfe09fc73e40db81a62e143ae83db01b6067c3828a6f03c6077439640db8982034c05880db0912078c3c0455f970a1d7437b893b0bee1cf446282ad079e0c4c33983cb0a56157a083c3db020d1b263d486c917dd1b865e38bea8d4f22143aa86af121e185c1ed810714022a6454b87390f6e1a9a364c7b70f7612d454c8a970e7213ba2edc4fd0c4a028a2b8c5af170e0ce2253c57117dd001600284aa8233176c253811886430c8432746b38c4a1492083c755024e1e04176810707fe13fa1c7ca4d071d1a6639c84ee84bb221c580825c8117022c34246538d92267c36946118e720cfa038c10900e117e62fc815a8bfb17f47bd45f19c4224822edcbeb176e1b822d6c4370fe22b2a2a3cbe90f462192225c3430c92112a22bcbf1133a1aca1fecb0307fa2bc2227cbb3005510c630884c517b505b6557816c86733ca419c4425959617e220ac9a50f69103630b85ac86731c0c19c43e3964a2bfc57942d5889e1c2204cc57717e60b5404c8700877b2cbc45443b79292254451d435d97e6185c2d643338a6205dc30c8520824f03542c540a9815204ac09342ff813a029c20641b58ec2224a08fca8b17e500be0178be900822f9a019c8f907c500be17f890f036a205c0218033005e03543b384ef07fe02d408f41b597d206d41f083c3166e2bcc3b08bec85ff073417f81c2805f00bc17781cd03860bfe5f48577166e1d9c01e42ef8066010c1cb403d87c20ccc5f7402f805e00f41cb42e797d2075c35f83b885ab1eac5f9429787e22762148c9a516e900e65f78bf1034e2fa45f6803902fa07b414b821517d61ebc37b8290852f2fb4196817d00720b545f3803902fa2fb40d38be9004a1d4414b80230842261436342d597d6226c20a85670b610a5e2b385b085230eec43941ab8bde01a20b6c7f30e6500e601c8bf082b70edc4da40398ace2fbc0d38be9035600e40be8bed02b62fac148816c85171c543f442178516085a148c5ef09b6291c47d889b159e223451f896512ce0d720b6ce93034e38141238be9035628b42d484d11c320b5456584951646002c30482d102b62fac42e8e5312be18bc5f6889b007241241b98ffd02fa3fb41968f35091e1e3c5578b8f02da054c7958f3d16261cac1488039111a0332148cf87111a3e4c7b88faf0ca619c445a8f7b0c0223ac1f28f8f052d062659b86e282db17bc26d845682b70dfc01c415397d213447498e0508621d641d1403980722fb40d38be90f5e1bdc0f6824d17dd00e619681ed005a00940d581a717d205f45f38bf1007226945f6815317d602d41ff8a5312c62fba0a9c4ef0dee09345f740398fa20f3c30b8bed000e226c2a289c502a62fbc43e80390e5e2d5c2a340398982291c3c28bed134a274c5f585ef13aa23ec1de88fb148e1e145f689a513a62fac3aa815b0f0a2fb430b89c50d8619245f383cf0d7a124c16180d311f627542608a470432086c2f7859702da155c09c8b0b0072274c5f5878517da185c4e286c30eaa2f9c06989a50432086c1e78699009210943828aa505fe17c4011829105ce05d4153814d0bb60bba01cc533105a0e743488add084a29fc01c898282b71e3c44d866b0d8e1bdc0ad8188877b2fa441289cd154214c42978761166e)) (q (ReplayFast.packedGroup 6 0x264c30b81cb118a18443878539044e0e04117846f05c1038e44f86de810f0cfc5f7402b80ba2fc4015854917dd00ae5f78bf100ba297c015890f1332264c0a38556805701745f8899900562fcc3d2832517aa0c9c54b8beb010e0c3c1328b4f17dd021e5f8805d005626641928bf3152e0c9c39c8a5f121e264c5208a4b010e04b442c84de810f2fc402e802b064a2fcc54b8999064e1ce43d2890f14be098c479862517aa2fac0bf83f10a4a0f2c5a0831312d21abc2ef402b805601745f8890f077a2fbc02dc3570c2100ae083805b056e05fc30c80870b4a24e412883050056094c0cf81f0810f01745f8805b14be243c4cc89930471016e5f7890517e201744cc810714be03344c982ad010e16941c980e3056a09f400c801b008217cc1d2805b06f60c8a13ec05d17e226645f7890514be264c18c808681c716941c984c300c60ab45f58a49024202dc096812f0262038c31286050ee6168c45f857f10a214d42f2408780ba2fc45f587e517de0cfc37c805d14be24145f5839b11362cdc37986d7109a25c40438614828f2fc402e8a5f09822292083c147178e2fac5f4810700ba2fc418f827d110a1d542be8b31115a24aa083c1470b4a018c5f48885020d09960698264828f2fa43aa814709ba0cca0a3c05d17e2243c4cc8a5f132608e40a38bea86671d54442857c84730adc2bd884503b60ccc3c0831308662d041b08238828f21745f4405b83b6016c0a343238ee61df218cc5a508ca13242ab83f084ff07443f8827e820f185c08342f597d20bd438b8323063111461b98448886f3fc421b444f9e6a18d45c386ee889321bc32e443790de401a21acf951f5110c67c9864c883f3e4c7d4441589ea1822005c00b0c110b4e16986088827411c2ff4389a08e0e22208d0490bfd0ea682483a8881b41241c443f78ab2176a054c8c301510a462a9829087db28243ef41bf821606fa1d0c65317e10e4e3228430871710345f9403d8aee00f21c2c74d0aa10e0e079866083830f5434841bb838206ea087c10b021d07860f08bec849f093c5f5437f87ee2faa1bec34b092d0d5610c841e833b1be40ce434b858a10da0f2c0d300ba23cc31281e5179902a65cf80a9099a0d82187c05d11e618941574255854605a404b8254847f2c2c442823e81172fa430c8bcd11220d2c1a4852f01150bce4438b0711b5095610a85ef04a905ee448834907a205ea157c5a5089d04665f58bb70231066e1f6819a84ff0abc58f427d8fca23d2071c2b90b4a038c0ba876e84870e5431d41f99c0e0b120bdc30f09f103c607881228117298c045417383420adc1aa40878f66021a0acc6f501aa230a093c03b096103665f5817f05e502c62a3878281470f8406c408397de2c2c06c405d97e2020c058815900ba2f9c0fc817302fe165c31180a30f020bb44d284d9121e09f41898885024e05ec1c98ab90d4e10d20fcc6d502b1022e5f481a102fe1a2c121826b0116138a0f2c2b714dd056602e815903ca2fba0acc15917dd07964ea8bf082b305cc058862301060f6c5f385970f0202d413f8be9034215dc0ac805d17e2218457d81e482e701740b98a7f17dd05ce5f88bef01062f9c5f481a10cee01740fc81728677002c28241f98dea1e420b9c0b117ce23ec02e8ac1134a291c2b6802302e628e2058cbeb10ba02c20f4cf1f17de3cd42478b7082f729c428a831c81632fac19d8bf1010602c45f38bef02f601745c289a510c22bec3ae84cd0aae0f6c34140b197e20174339808317ce01740bd81e9170a1304069855703f22fa44488617079e02c20fcc9a503f107a65f581e9067722743b085b483f32fa40d086770eba1dd42ee898307fe25145c941e997e22fbc041805d134a001c4f58625148e0c940bd8be903422f9c544885b082219dc4c1417b97e2017420a8bea80bb022442e805c81b32fbc523841281331d8428c889280bb2fc45f78a4717d2020c2bb88fd17ce017458188d115a2117202ec05d01062fa40d08be701322242058c3db17d2068433b857701a611fc13f85570162112406c405d97e22fbc0bd808317d206845f986cd17ce192415b80b500ba047c0bd405d87ae22bc02e417b81062fcc5f38be903d205ec2b2880e83d32fc40f48bef01062fa42bb8a4717ce0e0c024845c83d32f9c0418bf317e22fbc0f4833b01aa2fa40d085770c7a190c30b8169039207e40fa8451009e12e42f0894086772fac5f7808317e62fc43248a470506269c4d1896a84bb17bc296417b8b9a05ec171423f94a2236a0f4c64911f614720f2c4cd157102665f483b9013103660e4815f0cfd02265e780d8810702240418be7110a217419d86e0800b1ddc3f78004811302240418be7178e07863b0873a828f0e840a34089811228da06dc409143207a2044cbef01122fac4828821115a1a32044c08301122fcc30b823f03c2020c0448bf30c2e08fc0ba83db09922f9c5f587610e0e1dfc346408397e2079404480db0b66036c0448bf30c360f6c1c58be70a6e097406d82b701122fcc442875506fa15f406a8845016a186c2e6808283cb097444281e486fb036c044837e86cb1d8459b8b1c869f037c37c8a2485af1d841be425d8112036c2d98be917ce036c5f880b5056e2fbc0448bf302f21d444c5805d92c61334529805d103107963aa84dd0b15036e06d81e517d5) (q (ReplayFast.packedGroup 6 0x34c35c84c10c3e1af414f8847156624a424e8bf1025e26642b7818917e2266422c88a3112e0e3c158418986ce06242c48379102a278c0d4407980f2107a1a2c2f10ad509b620e876d04d906264cc8459014a0622158c8d1133223ec52f834513860d6c1588a0907da2cac588858513da1bca0f8c1f103b502f605e803e84db10cc136421d8c3221ec10e8bed01aa21ec23184ee883f3ff41b9841e8a6b282c37344e7958622da213c24316ce1804475865b1222104402e826c882718cc27343a981a625b216dcf8f106610dc228864f05b6104c1d484270549139e5f6889b099202d45f683ff04de21a45d48a2900f6139a136c40d054909565f6802b1c321ec46ca8e9304da17ac12a84aa84a71de41294275816a2fb41ff827510d111565f6889b07fe02d422b84548a53035408044bb97da12ec43a451d8dee0be222bcbed00be0344140443b878e014201fc623060e10ec01f814487270ffc0a5408b9e6a271c7b8877905160e4c300808b11d6094a191cbf10fca291c48287610d46115c37c823482870f943ed8aa281e32cdc1f2832314ca050a057c5d5015e03c228ac201031e1d5c35780b70e811416356899086470c8c644832301b61ca43e086a507c913ee54188e889f3291c4d887390cf113d6095836689d714c44cd44e38d5e1ab43a1408b9ffa0dcc045429f816a0a7a24cc82d030d11561bf81d6886b21cc4568b3e883f1db420e843308a90f8e7c78fed072a10d430083e282b739a45f5849902b505b67d7863502da0e54349841e89bf3ebc1218b67083d13667f6837309133e1c7b88faf02da1de41ca8253083f180424442539f0e3dc420f825289af028456d436787e21e4c1b38144865727f4195433391362b3c4b38332894b0f944ba84a50d4a210445587bc89732fa434e87cf0dd612e214ec57702d20a7439b44b989722fa2182c1071c32108c18244bd94be23ec5238999147d12ee37b86f9046d0c1618287d3107912e634e853e81c7060407141f18f9a07c442344a592ea21041914499868238645f48e0509a22dcc41e444996ce1e2421a42b7856e22ea14dc30b0535109e2068449084d125e7b8849717e110b670c8e07085a2fa21cfcf35155e0e7a216c83300fe3e6c7ce87710c9e288c2168a76892f1a4c20f818d14e9002e144800a885f10bc33d4495884a056c43c86ba874b2984367413587e21ba409a8848873f3cd41cf83a5170e1de2244c65b11d62444208805d08ab1034152444f951a26ca200c4470bf90f8e475840087270e4c4c383e288930dcc809408b922211240454401886e1144208844f054901e655e8f3500f1022e200805d0115113e206837300b9112e33382e28867404c21344319ca60464002442f868213842f843a9a02e0ea2213d017084d107680a83a880bb405402e44139fe21992208d01d0821100680e841287ef2e3c21843e38c6e10c21cac39508610e965c78638873f18dc31c43938c6e18ea1a5c34b09290dee155857c84570aac115411986f604620a7c14f17cd051e0a38be887132ee45f3438387c62fb21bec0f907050dee13f873485a30b442274363964616642274361966a0022199c9650f790ca60bb8aa684ff09fc083432797de044c385432381b611f444c87c4863f2fcc2808cbf09f90c665f88b8109490c3e30e878c860b0d2c738430197d61b5c42685a285eb2a1c27542cd8c061422027c4c1009e019c18684d6858f255c25442b78afe140c28480b90a82076a13ecbeb03b21cbc30a42638afe2502002ce531c0a0b1472d8be906fa0b344da88051ca6257c4da870d0009094e7c788b71585013641d812500ca0134124424f82d2215a11fc809088908e646e8bf2845f0eec25d4227905a2002107c8a3112e11f20f8c3ff097907963b08afd164e29ca0bfc17f17e10636729877114ba25840bfc1e3123205ba0bdcb9d12aa0b1a03cc0791ef505e60bb824e82e72cdc541890f160a0d8a08cc11902e617e43e9837c82e7056c08c41478f9606343e141199cce39c45f589b516f6257a083c23b073d03de33d881081c71cb40eb40d99ee207a2054c4c10aad022e1c482a4810f05d4298852880bb4074217402b80562fc437a805d010d00ae015805d17e2229c5f7402b805602a402e8bf10116100406c8055041e1abc2ef40d997d2112c10786af0bbd02c63148300815302a402e8bf1114e2fba054c08b00ba2fac5db8bf1080200ac4cc80d301522fa42bb844b041e297c47786af119619243ad847f02322b52054c08b00ba2fac5f8831f00b62fba045c08b17e201744538bee811702c45f4802b01b205cc0bf82b70b2e2fc402e899901a602a4324808a81532fcc1928a4311e62e14313858f15ce0fdc07b83130151036606c805d17e2229c5f740d997e201745f587e50f4a02c45f4802b106a192404386f90d4605ea058cbf100ba297c4cc80b112c62fba058c755110a2fc402e8999005602c42bb80d9005620d42bb8bf10eaa221402e87a50fca15f4324875b0df20d2424286a309f103665f5857d083a1bdc42781790c92036433f875a816301740158bf100aa297c442859701c62fac0f28329010e0c4c5f78b0b01621cf42d940b18e721c3c05840e380562fc402e87a50fca192404386f90d462fbc22a805d17e208fc5858755110a00ac52f80e305ea1e943248999121e) (ReplayFast.packedGroup 6 0xd6c4e4402397de2fb4011876103c22fc402d861b016a01c4264805f00e2016c30d83111489017e02f89d1115a2cfc27788af08ae0284209405f97da008c0f0805b00e2132418480b50c362fc45f787610d6a26dc10e871308aa22bc1d982510cda02f417681db024a117c02f81cb0b9e112a038cbed00462fbc5f8890511922cdc038807511522a3c3a88ae480eb01c45f7802317da0cd45f4890505ae0f840f0805b016a186c5f88a470ec202045f78023120a2fb4015836506e63ff474981e10f620cd47038e191b2a10bc5f880711b0a0d2c591848f1e6a08f431a8be91fda016c05a861b0dee1be435b807500f622bc05082551e3e122203dcbed1d2600ac5f7802303c236543d88bf100b63e1c0388d85047a241437b86f90d6e38642478365066a3cd4703842f06962c8c06a8f7100ea0dcc7fe8be91fda2cdc05a8a4705e61d840f28bcb14ca01ec0b682550a5e00fa040c4ef06b222f41ff80cf153a034401d8025164226b203dcbed005611f410780db0286220443187c10266164203ac751104501c65f78023120a2fb402d861b03c22914189869709820f3c069833517d20b5c1f08b3706ca02d45f88a470ec201c41898bef146228cc2bc896912ee249413984e280e313bc1ff80cf07522a74347803b004a020202dcbed17de008c5f889050a9a0cfc06686f90d6e16ca011cbed0ec22fb402d84ef015601d401586f70df201b44568b31099203540f080b50c3619b45f4834717e218cc2bb8023115e268c08483d904621cc408785670d5e1f140b58741040a0722011c07501562fb402d866d17d20d1c1848bef09de1bdc37c889300da18cc59884c900f603540f080b50c36008c2b389b707ae16ec171826b0292055c0c081b903e1008e5f48bed00562fbc03a805b09de1bdc37c857701562fc452383470c6601b445680231662186c17585e903fa06940af8a210e7201c40e48181118a1f140c38a5881572fc43a8805b023a02ac1eb83d50cda2fa435f86cd05cd02ae5f68bef00ea016c2778bf11046291c1798b3701aa078448280b50c3602ac21c80af171a0c4c324855d17960f2449f83a7115a1abc2758740815f15bc055cbef11f62fb427780d500561cec05a861b104610e42a583130aea044c3dc86af016a186c5f788230a961d04100866280f713bc39d80d5076501d65f6876117e226645f78a4700b62fb403a83a5120a0bcc1ab84ef0e7222b449f810f09fe0474230813a80eb01b430c807517e2266402d8bef17da00ac47d8a5f019a1924069861f055a02d441183cf166e15bc27f8459110a066437185050d5e080435c87cd024a0acc09682ed06ce0c1c2c4823f046501e641484fe80eb016c5f68be90e92221427f405b97de2fb401583ff1142325403c805b17e201d45f78bf1148e016c03c8bed005622841ff8ba90d5e02ac20c82f3017602bc2bb80b080eb0c2430d80b50992115c5d4868b0d5e0164434826f0dfa01ec26b88af079e0b8c0fe807700ea2cc421a8b3f01761f0c0ac87390aee076c46281c90606072c3ec87e107cd02c6055805b08ae186c5f8899917de2fb40e5882d118a105c3458869016201d40fe89db0e720e843fc81d88163105c34582e30a2e03dc25740af9332291c4518897192a0c544f489e107da2ca41208a3f09361f0a055c05b08ae132405a861b17e226645f78a4707fe02c403c8bed11420d0c32480d3079e1af4405829f015e04bc20c82f305d202ac25785e1044620b418a81ca81ef1754301857281772fb45f48873115a0be2058c6430b36133a052c6f90e95016e03c805b01622fbc59e80a5007202ec1dc40a5814a0ffc5f6889b016a0dfc171811e814b01e402d80f70aee2fbc5f88a47016a186c47d83ff17da001c01180a50fee0d64529806f148a033c012851b0ad503de03c8b3d17de2fa405dcbed138222b417c40b197de2fc452383ff17da226c05a837f0c362cf447d8c95078229ec2598b6911a22e5434a81d903da08d426386ab05c6033c14884cd08160c6c358869f125a1c6202dcbef11f62fb452f807911de0dbc4bd8979075a1a94451889717e2291c4cc805b14f202c2052c0230cb101e65f6889b07fe062405a837f00f226dc22b82e280f3062430c8bed11420ffc5f78079014a2fc407b803901a200ec14f80bb099a132c41181231352159431e855d144e1e9c35787830626265c334814517fa0fc415085c08247186410f834c8177034414f8577016a048c05d8847025e0d9c2c485930bc209d207bc21f17da226c1ff80b506fe0b8c08f40a583122fb464a8bef166e26ac5438a850e7223ec5f884b3148e21dc1ac81ed019d01e610f818917da00ac70c889b06763a4c4508d95068203dc59182d117de3e1c7fe8c9517d202940ad81a916163fb425c837317e23dc41f2828b073e1a4c167865b056219247d788eb02a601e2158c21f0c320d3203cc91100f1087e0c480b517da22841ff8bef000e28ac1588be90aee2fc44d28823153a033c013800d0022034412d829f0246211c2c48593046604bc2f0821e856323ec58584bb123d09d6417821f87ba0bfc02840cf87fe2fb444d80b506fe186445082e31032087c0678274831301b40c441a996062fb44828c9517d20df429e879f0d3614720c4cbef031203345f84189816a297c5f688a107fe2fbc1e7864900de)))) (q (q (ReplayFast.packedGroup 6 0x2fc40158be702662fac15181a1027601ec0b48577188a09242208bef012e076c3ff80e101da27545b1413397e2017c4d28133027a1e6c074413d97ce034c4d2813300be13f4301831f0aee05a40d082a3111e02a4296413397ce0a8c09989d517dd04ce5f78a47121e04f44d28132827b05a4550814f12fe17cc06980a90bde14b209bc83517cd032e5f988fb14be19642a686f9019503d63438bee80f72f9c01582a3027605a42bb844100d101465f382c3019224740288a4717e101460288be701a60b0c03d40c997ce04b409582f10bea14b203dc765044e01ea028cbe701a623ec2c9858917da04ec2bb8169058619d4239846f08ea124c1da8bf10a8a084c13b80f5105a0f7c4ec8b150192293c288893705660b2447882d900a209c207ac8fb076a0e5c35785970aee1d845f3821317e216545a0892f02d20a8c01c81d70002178c27c854d026e1c8c07a897704e609344df81db03fe0e4c47b403991f62d045f381ed00720ee4585879d055214cc37b8787100d04ee2bb8be705460b0c00d801f17de04ec497852f052e14b45f8882d013a0b7c30185f5148e1d443fd814501ae0bc409e846f042623340eb413d97ce2fbc09d857717e2006c00f8297105a1d44161852f013a051449782df01ae291c03d413b80b62fcc48580ad8aee05a40db873681272fb437b86f9046e1bd432480d517ce00242f782c30a8a2fac099805f16ea2df40498bed0dee1be41268bee81272fa4151873702d215dc1ee805b0a560bb43b2847308da124c4488761015a172c3b9824f1162024c4df8120815b2fb45f5889b09fe00245f480130c921d1410c82e700021ce43978a6b04c216ac0c88197015904ce5c0805f0f59048e6ca87b104fd03665f7848f1e6a3c7c7c389c707ee036208ec1fd0e5e065433f410f951a0fc41c341018a12141c301849881ef092430184fc81e3291c47d8a3e81c71d240f5878b0d4a14d413040db80921f8a068c76b150a251a067c9a5063102f65f9805f0a0102ee393836281632fcc02f89a5063d02be56f823681430aac15180a0815b0a1417d863e805700ac5f340ab85460b041bd40a191662fa204ccb0f00ca1bb2048cbed11360212047c54f0679010e151834900821a243fa867f0d7e010c0ae40858ffa2fb2040c097025603fa03fcbe90aee10aa03dc59317ce01d4596859f05e101d65f38b2d02021c6c3fd405f97da146403a889b00be2eb459b8761121e28dc56f823715f22fbc51582a901022fa41f084ff055613bc06a890f17ce18943018b4d11fe0f7439b852f05da1d94340872100fe2fa40b484ff055613bc06a8be7002e0fd402083c3015a1a0c048817d034a158403d407f87e207fc2ab807f096102062c68bf080ff1f344dc86af0b8d01ee071826080eb2fb448781e680bf2fbc5f6805f01aa226c3b084ee80bf017c5158bec80bf2fc45f68b5d0bae01ec03a8b51175e2d741e98b5f17ce28bc260805e802717bc009407b97d22d741c240799f0e20cc03f818d064101d65a88b5d16be2ebc5f38963099a28bc03a8b5d13660f545ae8b5f17ce0024517898b070a2fa417382a30d7e003c14e40759366017c1c28be880bf0a8c55089c30df626bc413852c80bb0214047405b939a02e41f5402b80562fb2011c91104d900265f78bed0056008c5f5889b0012016c3b081e10d1a13fc06a861700be13241888bf1148e01d402e83cf0c0e2dfc03c843908ea02dc43383f1166e210428a87bd0f8a0e3409e881d103e068a03cc0751119017618884c91f5e3dc45f88bed00562fac42e8e07048e3a4c0fc85bf094607846ca87b11cce361418289b51c3219ec1a58b9d0c5e2fbc482876115be14641fe822f06e63fb47fe81e51f0e01745f6802b166e2fac44d876109fe221c34680d5070607845f78409094a0f2403c851480bb2f74300865b08220a94206805d122223ac34983391e3d01e645784ec80eb2fb45f7802317d6016c56f8519120a1ada02fcbed0056008c5f5885d1c0e091c749805b03f216fc25181e11b2a1ec47338d85060a26d470c867b06962e743178bef120a1d8456f851907fa08bc7fe80091e6a1adc02f8f7117da00ac0118beb10ba381c1238e9300b607e42df84a303c236543d88e671b0a0c144da8e190cf60d2c5ce862f00123e1c14583950ec22fbc4828adf0a320ff41178ffd1e6a123c35b8bf1166e0dcc30b8fed113613fc443868d01aa07941e784c10a2a03c434982cf0cb61044152840d00ba244416e8f8f15861de478f405f89b23c7a02dcbed00be1d842b38b3717da008c5f5802b10ba2fa43838bef11f6016c2bb8bf1148e226c2f78169154210ac14e87c70ef626e2038c77909cd017e5f6802317d6226c3b084ff17e221745f48bef0bde2a8403c882b09b619ba02dc02317d62fbc259809917d900265f6802317d6226c5f7800903ca1d8456f836109fe14641c18bf11332016a004c05f0012008c5f68bef17e222945f58acf13f627f426a405f80462fb45f5889b17de017c004802317da0e6c5f5885d17d22fbc1a185950c920d1c19185770ad60694172405f83ca1d8456f836109fe2dfc28c838300b7221c5f5889b17e211840e588c504fa207440f86d28013008c5f78bed17d6226c3b08b37070613fc27788870df21bdc52f88fb07362fac371800906021b5c4268ba312e2) (q (ReplayFast.packedGroup 6 0x28144f5404597e22f9c069803308ea01145f78a47006a190432380430132032c025813b05d901160218bf1013201bc0228b8101ea279418f404582d200d413c8be7054615dc021809900de0f7c1ee882d0c062fbc37d89c313ca03da018c03500661904241864700de02dc5f381a7006201142f6813b00a204b409582ed019101465f88be717de291c01980450c82191c23a80d30132012e3b2822700e9011601981a7006a120c0218bf100de02dc5f385ed01962fba018c03500862fc40188b81002900c65f88035013200cc5f78a470c82120c323806f008a1be44838a410dfe05a45f380d3013201bc05b866b0fce0ffc39b803110162e7c15b404581322fc4019803502762f9c02582130d7e2fbc0008169065a190424186470aee010c069806f016e17643f38503012a01140858a95018e171449b404590fa07641ff814d0062202c5cf8114806b2fac04c804300be140428c80ae806715dc025804317e2026403780b700660114028803500862fc404c8bd5002a284c30180e080a32fac44d805f0a0202c427e8aed0c061cdc028889b0d96146437b823680a31f742b58ae70a22143c49a86d70dba297c4708236806b13040198045166e1d8430f804b17ce034c04c806f016e124433a849d17de27e40468051140e04b401a803105de04941ff83710d5e23043de860d03021484292831306f228c4277405180d22f9c0698033009612445f788fb013219d44fc8493093a011459b87610c3e01bc05b808101c60ffc02881ff0256049435787b9031e0c4c37181c680a301a40198577166e012c5f380d3092219d424e8bef0c3e124c04c89f9010223ec0218bf100de03ac05986af072e2fc402180cb17ce01441b340eb816e071c2e48313060e044c0ed840f0402059418c82cd0761038e47d809913f215dc025804317e22f9c069806f016e202c2ad8b9f0d5e038c30680b30752144c0b28a170201038e17883668167032c52f835313fe03e2046c0ef01d61a82040c92307e101a62bb80330c3e012c5f88be701a6130c4db88d90b2a1f7424e849317de06942a4826504260a6c0a288310269012e0218bf100962e144f5805f002a2faa025cbe7006602640698bf1008611bc24382c3009605a42bb82a308f602cc09d84ad079a0054301873700d208441fc80e30076020404681ce81c72f9c069849104ae00ec1344069871201a4176804101f902ce0218bf117020052025c1690aee2fac02f80b109fa180c49887370136012c12d85931659012e025855480870f3c5f88043113602643b0809309dd02660378151013226945f8409997e62fc44d186c116fe226c021406f80de2fcc04c80b317d6226c02f811909f902ce0378099002a2fc2056c623065100565f989a50ab22fcc5f380b3002a1afc15184c101a600cc0228623125e075c01d87a7144e038c5f780ad13ea04ec028857709d615ac4ec82ed08ea1d92056cbf3134a2f9c01982a30166005435f892f03ae00ec06987a7144e2fbc31180b5098202b409d80f501960f1a071c82d01c60c1c05640e3905a188c5f989a5016a1304069811108de253407d80e313ce13f2071c3c70ba2076c5118a1d040205dc553852101c627ba088c82d016a071c3158a1101f502b63118bf3134a02d406984fd00be12c44d081db022205e200acbe7016a13040198bf1079a005400880b317e6269427e881b0d22279c41689c317dd02665f3806f17e602645098bf1170a05a409d82a30c0602b41f48249012e14b208ac11505d903b63c3853281c302b45f38169054604ec1f48249012e14b2056cbe705860a8c0698041025a2fbc4ea873701fa16f424982b305761ba204cc06f17e62fac44d805f0132046418f409980de2fcc5f5805f023a180c076806f17e62d4c3018beb00f61cbc2bb83dd00be02643978bf300be226c4c687610a322a5c43e4099913613045f380d300662bb45f889eb149e0a8c0b480ad0e6e20b41768a9701c21ce42b5887f15c6143c28880990a5a0a74020878701fa19d41b6411d880a2fc208cc9bb137a28cc36084ee81db1904323847517ce034c07641158aee059408a8603056e142208ac57707be20b433740c98572032407c81770d6503860378bf3017a226c3d7866b0dee08da038ce1916e60464038406f80de226c070872f0f0a19ac1cc876110f9038603780e113a601ea070c9d3079e192426a8625070101ee02f84d480df2fac10a861b1389010e5f5861b042a2712019c785006612342398be700de2fac44d805f08ee0604397804306aa262c33f404380be146419b84fd063e180c39b80ad0a620bb43b2403380661bdc0378beb0ec20fca019c34317de1234239891b008a2f9c0378beb11361e1402f807b14be1b5c501836f062e1ca422985ab00860a8c040819304c21b0401980f880f701bc5f58be70f0a017c44d848d090a01ec36080e109de1ce4361811c81c31e145f78a2b00f61b040378beb11362dfc2bb804500f61b040378beb0f0a017c44d80b717de0d0c246848b08e6121423f891b017a13f430184ef09fe038411583130872187407640f9889a14b2076cb2d0e6d03865f5889b14621ce41b7818b0b56250c1a8826080f701bc5f5878501f226ec1cc8237017901163c28be7026e04cc5f580b3008a242c5f8813317d604dc03d8be7016601144e9811480f7) (ReplayFast.packedGroup 6 0x394c6ca84e1048a2f9c3d88d8504fe3a4c05d8f710e4e2c8c0ac828b072a180432d8bf10bde02c42248f8f11d6008c4198f9b14ba04cc39f40b19b2a2f9c3d88e931b0a02440ac848f1e6a2b0c3bc8f1e815b2fbc3a884348157042c079810d128e2fba04fcbe90546003408f83d505cd02667f6837302a102460048bf117da01bc0b1408f913609f2042c7670eaa0732037c0b9013e1ce400a403f8bde2cdc19a806f0ebe2bca010c215035500765f78b0b01d900565f78bf1121e032400e8be9002a061c0578823020202440a18be917ce0a8c5f58169005e034c05a808507fe02b4559884705da0fc401f401d8eaa11a408e874b031203e45f3833501562c2c06780310166040c00e80b3066a2f9c06782c3006204743a5818901f202c40708b0b0c0617d427e8bf100be291c5f5809905e205ca00ec0b3003a008419a8be7019e0b0c018811d0e9603e40f7813b01560384585890f025a04bc095813105da0fc45f8830701f6291c07b808f14b6299414b8509105a0b7c0b58161037614cc33f81d706ee0b840be822908ea0d12059c01d00420cd406780310e9603e4058842102762f9c070890f012e082c0898a4117e202dc52d8a6501ee043c096812f02620bb41f88307011e0a5c41686fb0166180c284816b03760dda047c54f0cd20c3c293402182ee02445f5401d866a2f9c06782c30e9603e40588421166e1e7409d80e1003a025c08980b7021e04b40978131017e0fc43c98167011e16242c989330a11007619a831d17ce033c1618031023a1d2c0c480f9166e1e7409d80ab161603844878147058602c41008019003a00840b385310f260a4c04782f1052e14244168bf10c0615a407f4147817e040a087cbe710160ffc3634103850e026205fcbe7025a04bc176812b02621e4c087860b14d9026648780b11482299423c8be701561d5405f809917e102fe5f88b370206012425483ab12a2252c4a980b3028e02fc19340cf819e2fc208ecbe701a604720c4c18915be02220c4c74b01f1061e5f7833f17e1060613d824882f31d541518be882eb3dc45f88f1f1e6a394c24a84970ef223ac56180231f1e011201ac03517cd05ce09684f4821f007c00d810f17e5009e5f38649004d01ee03d8be680a300ac028417189b602ba0b6c05f0a01059630980071019058e004832482bf0ab45f3415d866a2fba0adc959058d056670c84230861026604c8bf28047001c011405f80be2fca0abc00705b505460038426829b001c20f414b800e0f8a0a4c0070911051600384d88287113c5f9413d800e08e209dc17317e504de003835c826b001c1c5411f800e047a099c007065d049600388e6823b080c5f94119800e2b6208ac9d517e5044e0df8bf28223001c3c241018f222fca07dc7c917e503e61268bf281ef0f145f940f5800e1b6a077c007171103ae00385b281c7001c44640e194fe2fca06ec0071435033e49e8bf28197001c2d840c98fee2fca063c007070102e654b8bf281672de45f940b1937a2fca057c9a517e5027e54c8bf281332df4584888b0a3d024e30b886b0a1902365f5889d0db21672040c2ad01a6119c46b84c5096e098c5fe407b97d20f2c2858095013a067c368407997d20a8c298839d03e60f2c04a8051033e1d3a03ac61707b501be5f480b90e0101a67c7883302fe10b201ccaf71429001e5f8800717da00e437b86f9121e1ada025cbe90082117201cc03917d6024201cc04b001217bc5f381bd0c322fbc49e833f01a600e41ff808480a3004c1e881d680972fb43b086f508d100d639682f703ba077c0b8402780562ed4009845a802300ac0ba805d04cd001e0038bec801b17bc0078050800f009c5f5804b17ce02845f889a50bde2fbc44d80090cd6291c01a800703fa08640b0800f0496027c02887490d8e21f437b8901118a204c51f870916ae252c32f4007804e2fac44d80350bde001c008800d0436101a008c5ef000e01a400884070ba62fc45f78a47004e2fac44d866b134a185c000830d120a1d8451f887d099a1cbc03d832b0e2101a60138beb113619ac5f78be705ce1b1c37b824c80a32fa40d28042806b00d4018891280972fbc5158bec808b20cc250807880872f9c5f482a3053900260048be68073130405a83cf10a5009e10a8619000e1d141e78bed0086085430c8bf1134a243c5f789630fee291c37b86f9004e07f4497846303b22fa446287490e1225444a7894b12ee052c2c38b57030d009e5f3804517e2269448787ed17de1fdc37c86f701aa208c4c580b51032009c2bb8bf1121e2fbc3fb86f90dee09345f440278072009c38f87cd025a012c12e8bf1148e002410a861907de033c0b1843a809709345f4403997e22fbc02580070ec22fbc52387a1034e15ac59b84fb0071012e1268be8808b2fbc0668bf08087001c02183d50d51010e5f88043008a2fb45f389a5121e2d2c3f6841b17a221ec5f7882309a501164c58be6808702240188bed006a2fa444d86c6806b00d40218bea806b00d4312805f17e619241e783808087010c01889d317da1be45f48bf3049a2fba021c6f717d900d63c28a3317da1bdc37c8033079e28cc0498bf08067238c5f9403197da00563c28031006a00cc241847500862fc45f380d300de02dc02282a30bda005401d80dd0c06284c4a6852c808b01140218bf100de))) (q (ReplayFast.packedGroup 6 0x940e18281072e01345f583f1008e08341c88b4104c21f043978967069d002e5f7803d160617bc1f0898917ce1d7c2978617004e2fa45f682ed006a007c00b831100722cdc5538f71096a002c10c80dd156e19ac0d7876513be06cc07285a10ca2192a005cf1f0012394c00f8e1900163a4c1b58289004e381c5f681070e4e2c8c37785ef17de24145f88a47006e36545b9803d16060f844c48be70ebe14bc176801709922fa40b482a31f5e032c08c806b115e0fc42558b3f00b2010424a80d5005622b41d18339024203947fe84470bfa039c2fd8098801f071440b814117da00ec0108097001e132401a8beb04920b8c0eb84430a320a640008032807b2fbc48282d717d900e603b801f027a06bc10a81b1030a060a01bcbf10b6e03a43df40278ec22fb200fc0170bde2f9c5f6801f0eaa009a00fcbed002e018c5f88bef148e241400b85ef17ce00dc5f88bef002e291c48285ef17ce007c4578a3f004e25941b4401f97e22fbc00b83110992169400f84bd17ce17bc30b80e9010e019c0138bf117de291c4828be716160da429d862102b625941ed82af009228ec17680d500fa074c4c0403797d603d45078bc6803f007c1ba8016803f2fc45f7801709920c4430b85a5010e291c4828be70a6e12f44bf8acd045a007c3848b0b0a7620b431084a90caa0f6c0e0804903ae21ec176803703ba260201acbf10dee269c59f4033811e2faa00bcbef002e0cd4703401797de00cc5f68bef121e2fc400b8b03094e0bd41a7894f044a034401c401797de2fc40668035066a005a01acbed17de0cd42478f351e3e00247298bf10a6e3654270824505a60744393862d0c6a2f9c3d880cd1f0e3ebc7b88035042a287c7498e6703d236140388069029500d600485ef166e2fb43b0803d121e2fbc01f8bf10a6e365470c8b7302d22f9c151848f1e6a394c270824505a60744393862d0c6a1ec4066811900d622f425584dd1b0a10940bd8ffd01820512019c33517d100ae06a87f4804f2fa400f8bef07f600ac0d0807f004e2fc2015cbed003e2fa40158bef002616941e882a3006a010c030872518d20144185879505fa13dc278804b156200ca021cbef003e2fc44688be902d20fec2d282a3120a0bd406d856309d2119453d82cb107e2afc5e4403597de007c5f883fb01c624140b88b3f0dee1be446a4033805605a41e5819b0b862e6a013c90501b5007e0198bef0bde007c029800717d2009c5f6890505ad007e5f4802b17ce0a8c0b480330bde025c124806500e6005c00383d117e22fb430b83cf026a007c06b8481061a111200fcbe717de15240544017805600cc2f7800717d22f9c15181690c2e0f3c09a8017012e20ec124807300ca10fc21e848108d60c34082803b00a1005e5f3802b17d2001c00b80330c2e004c1e785ef00f201d40b2813502be0a8c36881db00f6067c0258041027e034c27284710fe9005e003803317d22f9c1e885ef17da2fbc01a8007005600cc0758beb17d2009c2f78bf117da2f9c5f782a302d22edc1ab8043002e007c04b883b04920a4c14a828f00ca034c47e83bd009e096404680a8809f02045f3404397d2001c5f780330bde2fb402988fd004e1d8421440358c2e0f3c01a805311fa009c3b08428806b00ac1518169012e013c303824900e6019421f88fd057e13343cb403381122fb45f8805f00de1012003cbf1000e02bc5f6806f02da0222003cbe700562fbc5f482a302d217bc1e88013120a001c04b883b00d609240398065006622bc5f8899902e217242e184cd087a037c18680d5024e075a019c035148e2fc2003cbef0bde2414029804308062f9c0158bef17d2004c2f7890517da010c5f88a47006628fc2668a390b6e014c1518169115a001c06a85ef17ce2fbc0298be9120a2fb4151804b172601043b0885f00ae17cc2bf85810b4e03f409080c3057a0ad40ee877302721492003c3f10a1620b433e8ad10a66001c042894f14e500d62db8a39147e035412f403397ce00ac5f785ef00862fc4523805317d2004c4828bed1e3e394c7038247048a1054749836b05460dcc7f688af13321d444d189a717d609643cc861702320cc42d38ffd00ea01e41d786d101d2067c6ca830d03a200d439380d5143e28ec37788b90291001e5f481f317ce0a8c2db8a39115a01ec5f881f70092035415184b107e21a1437b81290126180c2858f71014e3e6c749804901aa0a8c258868503ee0fc4301850b013a001c2d281d50a45001e024802b1e3e394c11d82451c0e0b142cc872716461bbc0fd89cb092a0ce445b83731ffa3fb422e857717de3cd43bc8ac3000e0124151862503ea11742c0857f025212fc3b98bf3196e1bdc01940079f5e033426f80070115014e5f383e10ebe012c1f8404397d206840214023893e2f9a008cbf117da0044056802311362faa011cbed165e270445686c6802302447298bf1023222bc0788a671b2a13841228be70f6222f45f68d8504fe1c9c25e8f87099a03547b88373091e17bc7f68faf1ffa0cd474980bb1646008c08c83d507ae032c30b85ef17ce04945a5855700ea00440ed856500a5008e70c815909a21d242a1828b072a180432d802301220dcc2f78be71fda06f47338174804702c405984491f1e1abc4758023166e20cc7cd816f14d204cc103818e81670dcc7f68faf0122) (q (ReplayFast.packedGroup 5 0x26c2f78136800b0094003800397da2fbc5f880250bde007c00180c5002210d40364003804a2fc429b80351f0e3dc45f78003091e001478f8f350ef22b0c7c78d85047600940048e53048a105400f8e9306d618d47338bf1148e2f9c7f68faf02461c9c59181e901b2094c30088eb003a00945f788fb1d2636145f88a471ee200a45f380091f5e20cc02289cb0a86381470c816900462a840a7897d158d007621b8451029a2cbc055802d13820eec548819d02360edc1df4011804a085400840039cce2fac01a8f871b0a08ec01280091ca6091420a8f1f003e3a4c1b5800517e22fbc7b88be71fda3ebc02a8e19020e13443a4872716461bbc19c800f0c02000c702801d17d6226c4ca401d9b2a054c3d8840100563e3c4758033002e10dc228814d00420fca00bc0250012394c7d78217106605fc146400397d6005c00f800900b62fc402a8d851cce2fac749800517de291c78f8f7117ce394c6ca87b1035a007420089cf03c61c3400188fb022e1c2a00ecbf1004a007c02a80091ca63fb47d7823b048a105478f8e9306d6041c3938b230dde3dc40028339001e18045f5889b006a3e1c0158f8f11d600744198f9b1f3a288c2298082803b007c5f78bf115421d245238fed086e2414228814d004200742794035804a2fbc0668bf0800b00145f78bf1004a17bc01a80c513ed00d65f5800517da22744ca401797da22744ca400580162f9c3d88d95005200242f78e93006a36140ac800500b627342bb81690882005a01ace9317ce002472982151cce00d44da86e51b0a048a01acbef11f62fc452385ef1cfa078c386822101460c5c16a4033920a2fba014cbe7054600a45f482ab02a900b64568b8a805711245f8402980522f9c01282a317de00445f4402997ce17bc5f88029018a02845f5402997e22f9c01282a317d22fb400f80550e922fbc4b1833317d601b45f38bed05462fa40bc8b2f138222b41534027851a055a012cbed0222007a010cb0b115a245a00fc00b00de232200dc097030100661518aa915561fec3a3401780ba2e6a007c395130e090a005c00b120a2fba005c00902ba2fa40b48be7054617bc0058bf117de005c04b883b0492185c0078529067e0f3c0718483087d005e00b8be702ba2fa4151800b0032006c020861701a60bb400780fc802f2fbc2f78bed07e21d7c16b400f88ea11bc063400b97de002c585890505ae2fb2005cbef0c2e005c18880090bde2f9c5f482a302d2004c01e8b0307c21d7c4c4852f001e00242f78bef007a1d7c2978b0307c226245f4816917ce0a8c013801f17e2291c482801706222fb4264803705da002c016803b0052) (ReplayFast.packedGroup 4 0xbed17ce2fc4001801f000200c45f78a4705061be437b800712c61334004809102d20a8c006800f000a28bc5f5801b005e14b2000c0010dee1be45f4800b17dd003e00683848003000400a400d800201ba005c00101f100260008114800f00043f54005800202f2001c0af00032fb401280030bde2fbc00080f5117a1be437b81b480032fbc0018beb00021d2405283f30dee06d2000cbeb0002226c335400197e22fbc5f3801f131623ec00188d1148e00140128bef000600044a3810b036900165f4800300120b9c35f81fd043201fc084801915a1000e0128bf117da2fbc52380031b2a1bd41af400380222fb400187610bb1000e0128bf117de12f400385c3001618f4321800317d22f9c00480130052003417383eb013e2fac1d787b1012a026c5f6805b1f0e16e4104801d1fda00947d7800917ce000c5f480130052002c0068bf11c0e091c7298245082a3a4c78f836b03a21c9c59186ef1ee20ce40078601013e2fac5f680051136386473382e70002016c0b486f71b0a0e8c360840100563e3c4758017086e159c228814d07861c7452b8ac7004d00763b083f28023002c0048be700062fa40098029001a0b9c1f5809b0bde03ba003c00917ce000c5f480130052002c00682e707d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080080000004800010000000000000a4009010000420000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080080000004800010000000000000a4009010000420000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080080000004800010000000000000a4009010000420000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 58, 76, 84, 87, 98, 101, 103, 156, 175, 178, 207, 219, 235, 250] 0x4000800080080000004800010000000000000a4009010000420000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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

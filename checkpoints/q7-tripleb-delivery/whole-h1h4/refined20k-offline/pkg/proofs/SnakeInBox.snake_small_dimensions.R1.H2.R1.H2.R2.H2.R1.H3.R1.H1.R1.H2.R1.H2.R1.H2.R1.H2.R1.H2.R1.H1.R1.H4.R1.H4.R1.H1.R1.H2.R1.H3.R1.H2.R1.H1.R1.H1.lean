import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c668cb)) (.fork (leaf 0xee1bc33847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c22844f89d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23646a899)) (.fork (leaf 0x15e27c4888f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17e2dc53897) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d439855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2c45782f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b22e44c889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb6565234)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac3382f) (leaf 0x12781e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16a2744c895) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1722dc5a8b3)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b235c69897)) (.fork (leaf 0x20220430841) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1322240c809)) (.fork (leaf 0x1762d459893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2844e81d) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc6d8623e)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3446684d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1a228448889) (leaf 0x10e615266))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822e45b899) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x6604c)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xbf57723a)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1a233c668c9)) (.fork (leaf 0xea1cc31853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d22a452889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19623445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xce12423843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2cc52895) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1be2844f89b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xce595242)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 4 3 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21a433849) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1822844e899) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be36c6585b)) (.fork (leaf 0x12223c46889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xee1cc33863)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e635469893)) (.fork (leaf 0xf21dc39867) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023c470881)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1762744d88b) (leaf 0x125643484))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xba56d236)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de33c4784f)) (.fork (leaf 0x10416f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x115195) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1be35c678c7)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ae34c63897)) (.fork (leaf 0x15224444809) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239c64869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xca58d240)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1da1b43584d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1a625c49883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722d44c839) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3b83f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x640a813024043084)) (.fork (leaf 0x1e22c457891) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ce38c63867)) (.fork (leaf 0x17a2744d81d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xc357f23c)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c234467891)) (.fork (leaf 0x1e61cc31833) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622bc558a7) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x202384688a1)) (.fork (leaf 0x1422644b889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb255d2b8)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2444688b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba14426845) (leaf 0xda1ac1682b)) (.fork (leaf 0x17a2d452835) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd1d9c336)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 0 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0x124898))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227c4c821) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19e27c4788b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xba16c2a853)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b6354698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0x12b826))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023fc60881)) (.fork (leaf 0x15e2ac4782f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xb8569236)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be33c6588f)) (.fork (leaf 0xde1ac2782f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1aa2744a815) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b235c63897)) (.fork (leaf 0x14624c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xba1340e80d)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2744a81d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc8589310)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1da3344684d)) (.fork (leaf 0xe21b43582d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c629c51883) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c23746d89d)) (.fork (leaf 0x13625449883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722dc4c839) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235462855)) (.fork (leaf 0x104a07) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x79072)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de39c718c7)) (.fork (leaf 0x1422744d895) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc157b2f4)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233c66851)) (.fork (leaf 0xee1cc31853) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee3cc738e3)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19626c45883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb212423809) (leaf 0x14227c1081f)) (.fork (leaf 0x1722d452895) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x122894)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 4 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba344668c5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f63cc59873)) (.fork (leaf 0x1c22844e891) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f636c6985b)) (.fork (leaf 0x14224446889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc5a899) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635c69853)) (.fork (leaf 0xee1cc33837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x87)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17627c4d893) (leaf 0x13b846))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbd5732e4)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c437831) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722a453889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1be36c678cb)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1922a444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x103145) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x121812)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21bc3584f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x10f1a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2022043f87d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x12620c09803)) (.fork (leaf 0x16e2d4598a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744a81d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc4d82302)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1de2c4578a7) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ce394718a3)) (.fork (leaf 0x1722644a889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb4561234)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2744680d) (leaf 0x107607262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722dc53897) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023c4768b1)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x123896)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844f899) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xba15426845)) (.fork (leaf 0x16e29c4b837) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d439855) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023fc78881)) (.fork (leaf 0x1de2bc558a7) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x13e2744d893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x11b806)) (leaf 0x10f1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x114621440))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x14622c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x19222424809)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17a2744a88d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc758730c)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3446684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x134838))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc54839) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021e43b839) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x72064)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc05792f0)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e2344678cd)) (.fork (leaf 0xea1cc29833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1d22c454889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1d239c728e3)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15623c45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ea2d459835) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xcf597242)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 4 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3346588d)) (.fork (leaf 0xde1b435863) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63cc71873)) (.fork (leaf 0x1422744c821) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be36c4d85b)) (.fork (leaf 0x16224447889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45b8b5) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1dc39867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x85)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1da394628a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x126645274))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c43786d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15229c52889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c237c6789f)) (.fork (leaf 0x16e2644b893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ee39c6b8c7)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee35c63897)) (.fork (leaf 0x15226444809) (leaf 0x130830))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d239454869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x10aa13) (leaf 0xcb58f240)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1da1b42682d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13a2644a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1101b9) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021fc3783f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e22c457831) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1422744a88d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc3d802fe)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234467891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17e2c4578a7) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22644b889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb355f2bc)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2344580d) (leaf 0x106605262))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ea2d452835) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023c4778b1)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xd2d9e33a)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 5 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 9 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da344668cb)) (.fork (leaf 0xe21a433849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1c22844f891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x20238440861)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b635469893)) (.fork (leaf 0xf21d42a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023e470881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1762744d893) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xb956b236)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x115623444))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da394668c5)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be35c698c7)) (.fork (leaf 0x18628c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xda1341680d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17a2744681d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x120890)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43582d) (leaf 0x12689c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13625c49883) (leaf 0x110619430))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822e45a899) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b23544a855)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c457891) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c718a7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x11e88c)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762bc5588b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023846f8a1)) (.fork (leaf 0x110197) (leaf 0x138840))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb155b2b4)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b235c6a859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722d44a835) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd159b244)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da374688cd)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844e821) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a224446889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722dc5a839) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e635c69893)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x4f01e)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17627c4d88b) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11d80a)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xee1d439863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622a452889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1ba36c6a8d3)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13623445883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x10c145) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722d459895) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xcd593242)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be344678c7)) (.fork (leaf 0xfe1bc35867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1171a5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2744a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ee39c5b8a7)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be3646b8d3)) (.fork (leaf 0x2022043f861) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x18620c21803)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422744681d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11f88e)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2c45788f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1722844c889) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb5563234)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x15e2444788b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2dc59837) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4688b1)) (.fork (leaf 0x14227c4e891) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xd4da2246)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 10 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e3346588b)) (.fork (leaf 0xee1bc33827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1f63d4798d3)) (.fork (leaf 0x14227c4e821) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19e27c4888f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xde14427847) (leaf 0x20230440841)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d439835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc7e881)) (.fork (leaf 0x15e2ac5388f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e639c718a3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12263d272))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb6d66234)) (leaf 0x3783f0600bd1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3446788f)) (.fork (leaf 0x1de1bc35867) (leaf 0x12789e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3546689d)) (.fork (leaf 0x1aa2744c895) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17a2ec5a8b3)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be3646b8c7)) (.fork (leaf 0x12622c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x15222414809)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc758723e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 1 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3446688d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16629451883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a22c448889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e636c69893)) (.fork (leaf 0x1021e43b859) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x6a054)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xbfd782ee)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61d439863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722c454889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1f63cc6d8d3)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x13623c45883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16a2cc52835) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23bc738af)) (.fork (leaf 0x17e2844f88f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xced96242)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 4 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 8 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da374668cb)) (.fork (leaf 0xf21a433829) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1c22844e899) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14224447889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023c440871)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x5)) (.fork (leaf 0x1de2fc5788f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b62744d88b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xbbd702de)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x10a16f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e2644b893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1de39c678c7)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ee35c69897)) (.fork (leaf 0x19224444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xba1540e815)) (.fork (leaf 0x1e62dc59893) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c54869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x10915f) (leaf 0xcad8e240)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1b42682d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021fc3785f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc48831) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xc357f2fc)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c234467851)) (.fork (leaf 0x1e61cc29833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e2c4578ab) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722644b889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb2d5e2ba)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2744688b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xde1ac1782b)) (.fork (leaf 0x16a2944a835) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd259d338)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 5 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 0 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822844f891) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f63746d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ea1d439835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023f460881)) (.fork (leaf 0x17e2bc5388f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xb8d6a236)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be33c6584f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba354668c5)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee3646b897)) (.fork (leaf 0x18624c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762dc59893) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2744a81d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x120810)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1b43584d) (leaf 0x12681c))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c62cc51883) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16625449883) (leaf 0x110619268))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822e45a8a9) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3646a895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2102202402803004)) (.fork (leaf 0x1622bc54831) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de39c71867)) (.fork (leaf 0x17a2744d895) (leaf 0x12be50278))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11e80c)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61dc39863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc558a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x116a2b)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb0d5a2b2)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1962ac45883) (leaf 0x131832))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7a0d416825)) (.fork (leaf 0x1722d452835) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de39c678af)) (.fork (leaf 0x1be27c4b81f) (leaf 0x140850))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd0d9a244)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 0 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a23346288d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e638c69873)) (.fork (leaf 0x14227448821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x16224446889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x4e01c)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b627c4d893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbdd742e6)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1b235c6a8d3)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x11e23445883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x109145) (leaf 0x13e25c0f817)) (.fork (leaf 0x10f1b3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3946686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x121892)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1161a5) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16a2744a893) (leaf 0x13583a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2f45d83b) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2022043f879) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x14620c11803)) (.fork (leaf 0x16e2d459893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11f80e)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12a824))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1622bc5382f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ce39471863)) (.fork (leaf 0x1b22644a889) (leaf 0x139842))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb4d62234)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f23646b859)) (.fork (leaf 0x13e2444788b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023c4748d1)) (.fork (leaf 0x14227c4e899) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xd45a1246)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b63346588b)) (.fork (leaf 0xde19c23827) (leaf 0x124818))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c22844f899) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f63746d8cb)) (.fork (leaf 0x15e27c4788b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1d439835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023fc70881)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da394718c5)) (.fork (leaf 0x13e2744d88b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xb7d68236)) (leaf 0x1161bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be3646b897)) (.fork (leaf 0x18622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62d459893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239c728c9)) (.fork (leaf 0x13a2544681d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc7d8830e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 2 2 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a23344684d)) (.fork (leaf 0xe21b43584d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16629c51883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x12e25449883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f22e45b899) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b235462895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7506a)) (.fork (leaf 0x1822c4578a9) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c53867)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13c848))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc0d7a2f2)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61d439853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1d22e454889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ea3cc728e3)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19623c45883) (leaf 0x103e00260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1422741081d)) (.fork (leaf 0x17a2e45a895) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e25c4781f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x122814)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da3346584d)) (.fork (leaf 0xde1ac3182b) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822844e891) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b634c6585b)) (.fork (leaf 0x1a224447889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1dc39837) (leaf 0x12c828))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea394628a5)) (.fork (leaf 0x1762744d81b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbcd722e2)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021c437851) (leaf 0x128820))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1a233c668cb)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19226444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xea1541a815)) (.fork (leaf 0x1e62ec59893) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f84e))) (.fork (.fork (leaf 0x10c15f) (leaf 0xcbd9031e)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de344678cb)) (.fork (leaf 0xe21bc35867) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16a2644a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x11620c05803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2844e895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc4581300)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e234467851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x110a1f)) (.fork (leaf 0x1622bc5388f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1422644a889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11a804)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2744888d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x720dc1a833)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023c4768d1)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x123816)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 5 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21a433829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c48821) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be36c6985b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x133836))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xde1ac33863)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1d42a835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023e460881)) (.fork (leaf 0x15e29c4782f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1b62744d893) (leaf 0x125643274))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb9d6c236)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x19e32c4784f)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x10f195) (leaf 0x13683c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3946a8c5)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ee35c698c7)) (.fork (leaf 0x13224444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762dc59833) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc9d8c240)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1ac2682d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16625c49883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe214427811) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722d454839) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b85f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c457831) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee39c71867)) (.fork (leaf 0x13a26c4681d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc2d7e23c)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61cc31853) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762bc5582b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023846c8a1)) (.fork (leaf 0x13225c4a889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb1d5c2b6)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13a2444688b) (leaf 0x105603262))) (.fork (.fork (leaf 0xb214424809) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2d452895) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1de39c5786f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd1d9c244)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3446688d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844e821) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16228448889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1dc33837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x5b036)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11d88a)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1722a452889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3cc6a8d3)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15623445883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2d4598a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1181ed)) (.fork (leaf 0x14227c4d897) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xcdd94242)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 4 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1ac3384f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17e2ec578ab)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x2022043f841) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x12222408809)) (.fork (leaf 0x1762d4598a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xc658523e)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622bc4782f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b22844c889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb5d64234)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c23646a899)) (.fork (leaf 0x19e2444788b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2cc53837) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844f89d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xd55a3246)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x152c55143558882110c34c435391ae06c446e434b953e295c38343498c9e08921a3c64d0d310d1646f8b5511b90d0e529888311ad0d0642b8b5310b50cfe4c0898304490cf6433886104650cee2eb8a9a86730f9c19bc49908e90cd624e8a63153d0cae473832a866724b44928ab4865f0d341a7821c837706ec45a832b91d608ca193c5db15350c9632689830c590c8e3518b3b0d390c8624c849b0e19045e08b8119045d0c7e3e589c713390c764408885044906ee55188b1037622d218dcf2b1e750a6614c8d8686330a646c243158532360a188c2991b010c2e14c8d7e84df09bc651430984de3282183c26f193d0c161378c9c860309bc64d427784ee325217fc27719250bf613b8c9085f709dc64742f984ee3232140c28118f10bde1408c7685eb0a0463a42f3850231ca178c28118e10bbe0058c6885db0ae460842eb8572303a174c2b918190b9e15c8c0a85bb0a345f7429b85362f7a16cc29b17b90a861508bd0857b0a845e7428597820af41428bb285af0af45d742d3952a18da168ca990ad50b3e54a854c809b2a5c02642cd8fa22a92165ca530fca26d2163c6a316421a82162c44b0c8e1a82160c60b0c1a2ad215dc7c9138e1ff2158c24d0a7e223429942999af600046be429597ce2fa4144c54915450a06636825118dd09de6448653191509be64b8257193103e662c8c5718562b9c61640e9988203a4621400b8016314c6208c4304d6002c15a82b918a603e46008c111846002c15c828d18a603e462a8c39187630ac6168c1f181e0b045ff426b982a2b9460b40f9988631045fb8adb17f1002e16280f90572304c15a8c0505622fd414d8be504ee09bc1408289052a09ac0058f391e6e2dd2005c00b170509ae1358b90852b0a545cd428985122ea2140c281177109be1378bc884ef0a645eb40f985720ad4146829b0542309c6148c15182e30446008c0317ee2fe45f88bdf17a203e4142827717622ecc5d68ba101322e7a07ccbc117762ef407c82ba858b0ae415a828d187a30fc6158c2d057e308c6088c0305832fbc5f38ad517d10afe6168c2b182a2b8460b42bd857a2e7411d8b9e857b09dc5d042bb8bca2a7215ccc0704a6302215ac28d05622fca146c2b505720a34142827717862f145de8bb117662eb45d08097173d0ae61508bd2856b0a6c5f042b185620a8414c8bd485630a6c5f142a19796000c5e6429b97b209345ed429984de0a345e3426f850209bc5db428185120a045d34289852a0a245cc4295852a0a6479b8f3516e50a660058b80852b09ac5c7428d84de0a145da426f850209bc5d2428185120a045cb428985120a3479a8f3316e10a360058b7e851309ac5c6428584de09dc5d1426f850209bc5ca428185020a147998f3116dd0a160058b7c850309ac5c5427784de2e4c13b82811e5e3cb45b5428180162de213bc26b170d09be13782771e623cbc5b6427780162dea137cb8904d72a5c5c2400b95262dda004c0091632002a134c009162e002a130c009162a002a12ec0091626002a12cc009161a002a003c0091606002a002c005158a001a12bc0051586001a129c0051582001a001c005157e001a000c001157a000a128c0011576000a126c0011572000a11dc001156e000a119ca99152a2ac2117ca9715262aba112ca9515322ab210eca93152e2aaa108c00b151e0022107c00b151a0022106c00b15160022105c00b15120022103c00b150e0022101c00b150a00220f9c00b150600220f7c9fd001507b64fb800a839b27d400541c98ff6001a0e2c7f9000d07063fb8006837b1fd400341bb8fe6001a0d9c7ef000d06c63f68006835f1fac00341a38fd2001a0d0c7b7000506763da800283331ecc00141978f42002a0cac667000d064e33280068323198c003418f8cc2001a0b7c65f000d05b632e800682d7196c00341698cb2001a0b3c657000d059632a800682c718ac00141618c52000a0afc62700050576311800282ab188400141538b02001a0a7c57f000d05162be8006828315ec003413f8af2001a09ec577000d04ee2ba8006825f15cc003412d8ae2001a092c56f000d04562988002820f14bc00141038a5a000a080c52b000503fe294800281fb149c00140fb8a46001a07bc521000d03b628f800681cf147400340d78a36001a06ac519000d033628b80068193145400340c78a26001a062c511000d03062738002816f138c00140b389c2000a053c4df0005026626e8002812f136c0014095800e13640024093800e135c0024091800e1354002408f800e134c002408d800e1344002408b800e133c00240838006133400040818006132c000407f80061324000407d8006131c00040798006131400040778006130c0004075896a0022038c4b1001101be256800880d71294004406988b20022032c4550011018e1ef800880c30b14000405f857a002202ec2b90011016e0b5800480b305a4002405782ca001202ac1610009014e09f800080a304ec000403f8132001201dc095000900de0498004806b023c0024033811a0012017c08b000900b60308000804b017c000402380a60012010c0510009007e0028023000d00760028021000d006e002801f000d0066002801d000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0x2a7a2bbc423154d15d64cf8aa48ae72684552457190562a822b7c9a3154915ae4168aa08ad309a453e456790622a822a9ca25155115360048a808a972884554454993322a9229dca2b155114de5138aa8821b043454e447788ee2aa229ac5f3153914761268532896f17dc54e44118bda2a72206c5f515390bd62f78a9c85d317c454e42a1801212da135c40d08222aca052c2f5014a31846318c5918ae03e413580a518c203e462b8c5918c6180c6218c4718620a8460a8597182d09ae54d811f1882311c61882a1182a02c460b40a58a3a0ba46218c4104d60ba462085350a3a02941508c3318320b9c26a829505b20af427182d717562b2c5d6453585d2310428e8a9b185a30c405282a084d730ac618826b0541029660a80a5182d14c60f1852f854e09d2296c76b167e1dba258caa914aa1b34258452b817202d410e4529876224ac1c943438fca0d0a293ca75071d0d7e1af8aa48a472574400885a8223044454e44ed8476200c28584ec8a4323fc4808ab489c7138c5df42e985d2312a245c48b1dfd147e2458efc8a3b0ba46264295852a2faa26ac4d517f5146e55187cd128a22c228cc82f1541145e55183b115421f3445c45159a4a1c7469345139c7a23b471f4511810e256c54e44f5906613e401c8a9a89d71acc0ed8233000a08ba274cd610f2e357a273cd331a6a34946938d1915fe3442272cdeb10d237b2264c707153d0ea61c78adf07310cde2d0876886630cf4264823285df02ec13a42eb82b61e3454f42dd91d2239455a42bf9106221c15cc33715510ad6224817708490a362b285ec85030ea455442778ca21a62137c14d051e069206acaa101aa03dc41540e9847613b2072c88d11120892061cdeb066237b2005c4e509ce09bc13b829b190e0a0417582dd00160a3415a82b918d2315c6358c15057e039460b8c1518b2315c5f38be9018616a454d40e597de300c0748c17182a316462b8bf717f203942ef8a9c81d330445ff8c0f184a30e40748c4e85bb0b7460f82ef01f230d2175c2ef01f20bac61c8c51001631aa273c181196113966598cc085ef0604657429b85ee13941748c5105360bac61d44e598ce0ba46258c411886319462c8ae918ad0ba614d8c37186a0afc150c28518350a6e14282dd18410a1617484e509ce0a6c15084e30509139e14a8bec89cb13545fe44e39776143c5de44e19ada001c6b744df9b4e00146d443cf89be2a7473683cf1cdd137e73689671cdd13765508aa51da2276c767448b954a3bec2458ef889b73c6c1348f1c85db3c8c0048f2485d70b7461282ed09aa0ad460042dd85d6136c14a82dc89b713545ff429597ce0a5454d807b17d106066528ca703022a9a26ccd990fce366a11ac235153d135e54f86510f1a1c3a26acbf701122fe2269cc5718b2186c30a823289a337946fc8dfb1bd637b46ef8b071bad133e5508807126a13cc41644cd926a0dea265c7cb117113263e38834898f250449d8ab4898b12bc500847c89871c6438b833c89832a943e589a30366071442a44bf8ca602243828234828b2a7c54e85590bde051438644bd8d3a059c25dc0fb046512e654e813b029e17ba25ac8af154507760ee8ab282cf1a640b3869c89671e6c325869889632aa45108b5f145108fe11f8a9e895f122c552447988f22aa2256ca9d0b4212a63c985ec894f05940b6869a891728dc2458aa8894b2a742f8812d094717f4119449b946625d4515448f81760e4a246c7e511c112262ec8a9a890b09140a5821a8903079c033446d81462a72232c3f307e2087222fc429085a2aca22dcaa30f9a24ac4458a3308ad116655188b5169e22da096ca9d0be204b42f6445791622a8a22ac99b1549114e123822e88a327ac34c444f8c2e186455a444d939227144e189c7046618443098ab488973acc4e58eb488871ab455a4435842a2b4410c443388362a9a12acd2504aa349a218c6cb0d9210be40282248857193411244278d422c7434f441f8e4e2ad220cc5b70bf1104e66d8cf0881f34941258d2688131efc45b440791c22cac46d411382262a72200caa707ce10fc1ef43ff91722a8a1fec7e513d60d821fbcaa707ce0fd622083de87c7238459688de87c326e45a989bc87a721ec1e942c588920b121efc419154d0f76771825d1dc90f6e092813d0bf10f663f189b487a718044b943cb84661f1c45c43c192b60d12087ca9d15b2043a1dfca25169228aa044c0890ace2a721dece0f1c490eee73c82591cf50ece78283b287731f3455243b78e222a7a1dac895113e0e3a1bcc3791e1d0ece1bc8f0c875b27144e18ab48757293c5248ab4875311f457c8474874b0e942f943a7954206f40e2882a874b2c742fa43a394e2293c3cc8a80873f26dc5b489ba86fb294c1be437186e22a7a1cec5850a650e5e3ec88de87131afc316436f94ba0dba1c0c9f308310dfe42e8b2110b50df63f288d686f72a844168b5710550de678482611e150db61b68a9c86ef2a74286836a86eb204c40e885686e71b5c36a822486e329541b7c6510e0d0da644e836886db17b459785ee86d72a743c985890bd90da644d822486cf218c4328ab486cb053c11943638fbe214a127cd25049e349a1b0c85516ae214a1afc7cd1466266a0ddc1bb15450d7619f82ca86b709842534089811215a454f435984660cf43ec885a86af) (ReplayFast.packedGroup 6 0x197a1fac17707e9195e4f6843f10a504e619e87230cad04de09c813715651afe5198aa9095e07a423c46b98ab217ec2fc46a589e603a234ac66d0cd60892349c66f08351a460bc821c8d1b1e2c3cc83ac81ef04b417480f70ce11a2e15282748d13214c42b81af097905c60a481710afd1a1e551853f148e19fa342c5a115361dec2fd8541126a0cea340caa5148e1f342d3467f95461f342f5467d84660cf43ed885c8cf72a942b785730f9218d4119467992ee25e411246778f8216a2198c331154119a64bb86688cbf02bc32f467384fe02bc0f182748ce3271c4e482328ba31f042e8428985122a6a334c7c30ba1199e20d8af30aed1996019822e8cc700ac0568175004d19863c78a9e87db07fc0fe821c83970fbc1f6821c838f06b40e381cb045d197e152828302e609d232ec5990a39196e4a28aa28cb325f44bf82248caf0d9c38f833c8cab25f42f6c7df0b5106864988aa2833306640d089b48bd72a8c49584568bcb19b42d287688bc73a5475445e19d2a3a92188ce891cca0c422efce411ca50b6616c8e328bbb386471645db9be2381a2eccdc71bb513866e38de089bf138426f45d79a5634fa2b6cd2b1a8915461e98d1489d733fc68a44e999fe346a180c30119e1136665b8ccc83030604663430b996e331a17dc2d90bda38ba16cc2d90bd6386a16cc2d90bca382216cc2d90bc637ca16cc2d909d2377216cc4d905b20bec1858d9089b313646e442d989ba0b642f08d5689bb136c2ef8d4089b7122c2ee8d2c89170f4c2ed8d1687a70f4c2ec8d0087a70c042eb8cf286030be41808cdc85f3060417c8cc883030bc40c08cb884b324fc12c83d287a3258c1e843d58d56074c27543898cd625e4128864d0c660e22184c96b0aa10ade53b856c809f0adc02742db87aa0b6a142c28506110af61428c47057a137462f42f1850a0bc426d8c4887bb0f7424545f387ba17ca2f7c5ef0be519067588ec08c7b3ac475f46379d5e3afa316ce8f1d4118ae7478e9e8c53397418c46279c72393a312ce3b1c99188e71c8e4c8c43383c713461f9c22389230ecde71bf9186e6f48dfc8c3337a46ff4617860e374a14ccd4b053118566a682988c27348c69b46119a4234da306cd231a71182e67c8d0a8017002c67445f78016339a184cc4705e10a16184828518390c2660c8c3285db3c4c17642ff9e220bb217bcf111e2d02960528cd085af0294667400b814a002c669429b85ae32ea052c5f705ee0c2417f80a5053632122fbc2d7197d17d616b8cbc85db3c5417643799e0e0de2245cef7091517ce77a848a8a3f3bcc28f45f19de2147a1eececd07b917be76583dc89c73b2427144d59d8e138a1e7cec509a90c667358318862b39a418a43bb9cce0eec1e78e7287770eec73f45ed9c2e17ae70285e59bde178e6ec84e989b23712183cd97060d0c166ca830485fb364c17e44df9b1e0bea26cc30b09d2137c6c684d91b39137e26f8daa89d336d46db42999aba0a62179cd5b05e50b9e6ac82e689c3355416c430b8bc20c2c2708d5309d2358a270c4e11ae1178669e85df9a52177668985db99fa176667785d799b20c0666282f9830232d2178cc5d0579060626e818106020be463f8c5b05e106060c08ca889bb311426dcc19185d0a565d6829486372eac14a42ed86360bb426d8f2085db0bb4794431b8636137426d8f1e89bb0bb479343dd87ba3b8426e8ed687bb0f7477544e389c63b7c26e8ed489c70f7477444d589aa3b7426e8ed289ab0f74773431986320f3c73b431987763a0a18ac315079e39d218ac3bb1d010c4618883cf1ce10c461dd8e7c860f0c1c18884d91b490c4626f8db2860f36d46df4305860a0c1c26c8da2860f137c6d843059b6a36f217ec2fd060a13646d0430589be36ba17ecdb51b750bee17d82fd09b2367a17ec4df1b590bee6da8db885330a6417d84e91ad50bee2708d7885e70c6417984e91ad10bce2708d7685cf0c5417384e91acd0b9e2708d7485b30c4416c84e91ac90b662708d7285af0b5c18380a519060bf216bc18119590af615e830505f60bcc64042bd830232aa14ac2e709aa0a5416c82bd05ae138a2eac97b1549174e76c89ed1db5110e47488e508860caa24ec49d0919050e128818302ae050a2e8c00110121f843dc4533954628cc28b449b849a14e42994067849a01b403343378f260cda04ec24d013a021c033448194ea0cda228c0450a1e1142227c24d0901113624d8aa88747270c4e2844f08990e76126839c801300241d142bb800a0aea192c25106490ce619c8aa88b7f1aac0e98c5918ae182430184eb02622a6a158c5a30d820ac20d3c1a715d606a223dc47b1551043e08781128137094c04d45bb88f62aa223ac475155111f623e8aa88b6f1c3c54f45b38e1a2a7a2d7c709153d16ae00387a88b5300043dc425d84ba27fa2d3c99d154909861308a6a895700143fe426984d212aa06ec0dd1535167e2ea8a9a8b07094c2c1458f916e2a8a2c5c8b315450b4604482d0859300041644587916a2a8a292c0030a49161641a8aa08b0320cc550457f84a2050a1f2c25907c915f612b86688af7093403340e181c22a6a06cc0d91535036e06d8a9a81bf037c54d40278476009a210c421154d106e20d8aa6883b1074553457984a218b211cc239153d08de11b8a9e8587001c161423d847a))) (q (ReplayFast.packedGroup 6 0xd6a0eac1d503b22aca496c8bd1d351df63be89d90ad124a62a18232924f16942d18224924b01ec2f549218112235a488c14d0a9124264ab88d6920f1b34482ca571459240e4f6843f14a626fa47fc78f09910a264df8b3b1371010e021810e80f701ec14448fd8d8628e451648fb8d9a29545164409954624ac20448f98fc616a247bca35145923d64ab83fc847b2a7c11e8ad9047123ce0a4828f042523c64028676852f0a5c10948d593d60b2a246c957091920ce55282250cb220ca425c8050b5120862b186948bcb1e342f247eb92ea294c51641c18b0a039c0e082328b37196c42889431545128e2cd870083b729542a541d399aa335c0e981db045d06962fd84a282a31434174411b823604745594147828e05442bf417b82f606923d1c80115411cd607c82f1106a3102303c9eb068e181c1b045d3954620842c5431b954a174c756864110e21cd2180c31b19862a6c3f58c2d19660c02314c5d30e6917d63d186288623212c3d18310879f174c1e743bb8f460eea26fc31b0be9136e3bb84de85fb1ddc17e429586360a5426d8d44860b1ddc18246178eee185a14dc31b0535029618d80a48aa30c6c14a855089170c6c14a848a85f70a543bb831b05f5060614a831b0301137618d829509b9234e14a831b09b634fa462c31b052a0c0217cc31b052a0be2178c31b052a0bc207cc31b052a03e21e9c31b052a0f4c68d460b8016182a16cc31b0eee0a5416c45ef8ba617ba1eec5d307b917ce2e985f289c7174c27144d58ba61352316c84b0c5918ae425862a862b1e8c18a43198f46397c18c48bf90963a2a45ec84b1d1922e62c685910449127e54d80a3074203721e6c49f087a0f3415982a0916f056c2bf418b8312062c10e48b5881e34ca459ca9d011e14042524199846619c43ed89ba81831b24365878d0ca206641128695018209da458c9ed07bd037e06f8ac701b922be3f087aa8b0f162c5a585868ffb28cc3fe48ad953a028c08848a9954e11240c383de914714344f58852914334941318d2691332aa43668a570a9521de2ae88da90eb2a7c52a86510b6d180e62c860318ad21ce338897507c121c62258eba90db106c587841c90d7202c434c9571245216e03d845690a32a6c06d8ad101bd213e039824704351db63b687710b3a0dca426cddf1b82372a2d7c5af168213222fbc3e10fca0eb44f389b485af1ffc401822480170c6c2fb800b039e330a005c2d70015212e74285d51d0d0c6e63d814d18f90a5655082950fd62a6c27c831a8f471e8c5504847901e2a6a176cf1905d91c1e3838aa28abf166c2af851c908710fc212483d8056036241dc17b105501060208029004d20d662c811f18ad06ce0d989bc90671f0422a483181fe0264112482f808e20aa416ca5714c611f2415c02b004d20a606480ed05e9209e29a80c7082119ee5528aa1046619ec3e481c50b091c2654d85fd09ee1c24591859e904b17fc3008ab48e131c2454d4821964a0ffa40cca9d0466140c25248178882109240ac7e5138120464ed8aa4901f2524551436d953a15941b646078fc208920b4c1690d3506ce0d989b48c0b181c3028ab48ffb25d42a947fb94a61f4a3fcc5650e250ca6194822e8fef126423f47f5895e019c0368221042d1fce46b874f11c204ec11947f194ae1fbe2b288d68fdb04f409282f4857b34943928d26850b38c472240f9850a03e415e47eb863600e414a47e9867a159a3ebcdcb1bbd008e06e802301b1073e66a81cf19ad054e0a98a9e8fa70cac20383450fba156c11947d18c8e26f40c986a08f9f23ac2ad88dc8f8b3a5c75347bb85ee0bfa3cfc2770ca21e7a3dcccd50d66335a3dbccfb1a051ed654f86450d4206441db47b3953e19142db81910d411ca669287291a4d1ec62d9816909911ebe54f8645076e064434d47ad87fe050422b47ab8f7e16a23d4c08501351e9e42b8b5110b11e9666a86ab19ad1e8e730865b1cc5054e2ae88dd02a616ca3d0c8e10276235a3cfc0c90d411e462868a9c86af18d44e48548826b0d5c2a380d88263316462b8131026a08ba3c2c57904491dfe71a8e488eef36241668d8a8eeb093410e476b81120bd23a9c43f0aed0126024866285cb0b94164474f8fb223840e0885c8e7b1cf43a6c32b11b91d1e19e82330fb2217239ecb2d0aba1c6a39dce9b0e733aac75d473787920ea239ac5ef09aa0de42f882f707660bfa135c26b045d1cce18983a88e331c6411947319a063462333c667154d1cbe55088670a0a215c553817d0701159e28c8b4b0acd1c9e29f851c8df72a9c22086fa8e4714341fe4365953a159446e835306ca14d238fc54511751c763ec82328e2b2a744b087148e370cac11987d911c11c5654e85650a1a1042388c455031e15ba074c4f101d11c3e54f86450e2e16da0cac19502d616da386c4b716560ba2385c7cd01cf15ac073858487972a8c0dd832b0a8a0f2a384c4f70bfa1222383c32b04661f1c2c74705953a17ec2ad85348e072a8c3e68a4708ad1c062b0851c8df72a9c0c283de8df3140434e80ed05d11bd65518233065615142c746e7953e19442b28a5d09911b9655185450cfd150654d85fb0a820cea370caa50ce219ea36fcaa3148e146a36ec0a9015a0872368c9ed08390b361668aa28d8f089434a80e88d8b2a7c2db85b30c8a156419e465f83f6) (q (ReplayFast.packedGroup 6 0x9d20e4c1b103920a22547c7dd051207242034a8d87922a2e0518392951329fc54e8c43106a0be2543ca0308392a1611289390b512a0e20382d111b52a061a8838e8e6b29fc54e8c410c060be2178ca7f05e21cd253fcc150162305a0decd051a3228520d1c1a3037a0a2253ec50d12c2217a53dc8bf1bc529e655189430a8e12d2425c893109529de08d810e94d72a8c25a8b5d0b150bc617880f90c06310a534caa307260e3c4a2889f07fd299e551892b07fd04de08d813705d1299603d858a94c726ec5aa89bc94c3053422a4a518306061c1974a4f87860e841c949a982fe05e419746e7953e1e6c37346d395520f9c369417b805605ea352c0390b01164e28585930d490bce1738d2f1a850b9e3bb82e685331ddc3068d1f053234cc30b8d470c3a0bcc1de88bf0c46378c4a78df90c6e38344d4862889b71ddc26d4a4d8eee0bca30ac7770c29292e3bb8298949328bc412416b82d61a6a522cea307763aac18d86411d2e18a4749844b1d75011605c8045004d28fe05d80b10e29241633583368863201c21848a7912a2412345c27d0d15187e5548a391106154a12acdcb1bca134430c8e0d0c3e38843118e35129e392431b898904aa18a22a5caa914ea22542a547b79a66139c28a87b6914b050445388a5038128de28389f294570cd424c89b6945329742b1809a944f191c35386a0941722ac5b28a0a944b2a7c3da8b2d0f6525f6405897c94472a7c3c68949044a192c1db4a218fb2239c1f14a1f9a06341467d85470601286e286879302cd21e66f588791bd928562078d2e8e2b1c543cd8a9c9427121c13448ab9156229c2a44a0f9016142c4294a0b9156229c22a4a0390222a82500c9b516ca26da4ffc015001e0cba194c7771d4613a46978d4305ce372c6ef8df51c1638747188e4500760eec755864109d6175c26d85d90bb617741888e991d4e0ca22f0c79b0ca21c4a194cebd09aa0f741bc87bb0766147c1e78eb71d72112c74985e0818737ac6f680c3065127f651987ea8ea72a9c3a98af1080120e604780930e0d1c6e3e7871a897b20e425e41bb83762a8a4fdc32b11c215741a249f98ac21042494ca7506e61faa0ddc9290375268655188e7134123ee53a88fa93ef09241218ab28aaf155c24d47779aa20a4c6a740a58eee02944fa8cca814b029467149f599aa335c57a8cc293e7164435249f18a922d9422a49e584fa02ec0be85308c131824307823293bf27b41ef49dd83ca0fac45b41ad80720a3c0d649db93da10fc4de46618f2e09d40f1866093ab159441349d387360ebc1d08ab293a31e34337876885c30b8416442e38fce0b8c42949cf900e03a23a9c3e70ea527360bf882e8ae72a942d38b4d0ae526b62cc859d0449236629e851c8137235c5ad88d8806f258c4ab8398806b258c4b0838f01762a72017c035006e00bc04d49a99c423aec71a8eab1c92262449649a79966136466f8ce1039e330c185499f8a1a267a345c1e30d15268e4b1839293431f2c2e948e1865608cc3ee88e0933f1e6c13b499d87d20fac4b8499b953a25841b649999a4a097c69346138f1e1da2306c6130c1a34946938d1d1a222bfc6874991954a28d422a48bd9256222c491468d84fe18b60f882748c5712bc51986d281ef2a7434680f68beb17d43164319863218b217ec3190c550b9e17382fc8eef0294672462d917a18b21ddc8bd1d390c1e1dd8e411cad0c161828777060e37524b9c3051ba122fe1828dce87770eec45f43159cb60c524b8c0bd12e5128653184a1153d10265508aa312561efc40281c1081122ce046897088a70074229418584fe02bc0c2868a915f250c4c84889811a22ca417c09f105d20ee3ff88ae87eb0fd4553465591361952360c6c10a7e19722e8c9770ba1108e4f68422863f0c7c55244f589ea2a820bac04502e9128e44b84a28b0f161c55140ab815620ea2b3c567154119a64448668859f01ec16742d5859a2a4c16a44d989be1362042ca9d010a04422d7c5af153d14ee529853a8a6f28e429b499794ae14da4cacaa908ca11da4c8c54713210f5e27b8580809f013c1eb49918f9a291c45d498f8f9a2a823fecaa91106294c3fe498d847608924c4ce59062925c64b88aa4930f1e34344497d8a161a224bdc88314ae23724b9c0bf043925c633886350b4d25be4e387dd137125b60d98232873b14f41ce46a381da031c351496b83e2259e13f821692ab0f241cd4951817a15ea2cbca9b015e037a058c0b10b2e2a6a4a7c5f50c5525366e18dca82eb027c0ba882a929700ac07048c585f2231420981cf198500ce2898aa2805f00bc0198216807f391401dc8bf1caa0eea01bc037007e085a01ac0350076085a4a4c6cb0d920892091c01d0036316462b813102462a6c3018a9c90e306942fc42ed954a3a4474b8ead0c8217bc1bc82ed076617c443884d4928f139455045df9bd62c1c6f643118bbe0c42217c807085d215e4ae850d10ad24fe54e895d082124f63b48b310ee1037e06f8a9a92772a7c68785150f5334646974735953630b439a473b89aa095645e873a849f09541278ab288a7045c3d44245848a114a369caa9093207a423d436f86de2a7a1a5ca9f0ac61b4c1a549399126225c11244e79a6a139c6878d18926f25d4498c67113790e961d28a9c889b294c226435b857a1ca411941d991da) (ReplayFast.packedGroup 6 0xdba0decd110d9e06f408ccd471a86293457b4043953a0464021430d8f12289a12bca9d0792028c55481ff03fa2bec197821d08fa14a416484af07960c3416f825716192e3628082e889fb193c47f40e989fa03a25b7c06d01392d8e19585868263316462b8b6f0261096e132825b02362d8a5c5c4af0a362a9247fca9f0aca23fa5c4c9c90c86298a131ca9b074619c42a18262970313fc3d347278ac61c9a50fcb810075234e7778a1e8d1705cc34544db91a6136a585ca5916152e1e4fb8214970b34bc2b64085810a2a7250fce371c92262418c8a1f170700ec5c0ce451c5238c2563c32b0ce22b1c1194adb86e627f2173ca9d011e2b6a14ac29505cd2dfe2ae88e295b32a740d28ad909492df64338b7b8a0a217a58dcb1b10712de63118e35129e39244c48b779d462a94748844b0c511e763ce8964915f1c6419588ae96eb23ac2c74b73882613a21e0c09107810f3e283869887673adc26a83cf07652b1e3ee87cb09550a1654f8a5d0aca1e6c32885ae83570a1418a41a983562b1c0d449a7934e2b4256acdf715a9184e19e8856896f140425b412798b2049c62b45bf882616fc66b455598b2315c2aa8130825726b4309412998ae04a40954b7191b208922dfccb30b7d175e2eb84da96df00143044b6d98562a6c6598a9d1882180c3bb4b6b938e1f6c4df4b55855e043250aca15153d21e61dd8eaa84f309e413a45d79682175a19dcc2b19662d542098005067521be6f58ded10f221ba5b4cddf169d2d8e24f8ab2927724ec2078d2e8b7f104c3bb85bf19a92d8608d885096bf351c52649cb9d66272c75a4b5d8d6e1dec3b74b599dde09525abccdf15a10d6e3dc835a96ab30ac54d8cb308261ddc3d284d296a70f5466b455f8a7e157a5a7cdf515a9155612b86088937155424d4b4b858219c25a3c1f503ee08725a2cd4315ef22fc173825495d700e42b542218442086a2afc6bb0abd06464a18190846f2bdc11b4215842a2bac10b4b43882634125a0c41309d50cc63d98330967b24ec69784131142074a59ccdf515aa3872032c06500d206aa572ca3315c92cbe3cf87389653097c002835a84a7335466b81d304a62b7a49dcd0512752af61738d051a8624ee687893b1a322af2592ce31007d284e6a182e692db104c6828d18825704ac55942918522284a26ec4dd09b51ce63e8896c8c5318dc49687390c510bbe13e81f105dd064619e819096470cac3a38233067a2d443e384aa96431f3451987ac8a6305d419740a1814209fc29849cf89fa273a58fc0a3079220bc197838e963b0894360c5610d812c6e59383ca9633124c58bc4830b752c562ec85da8f7f1efc47c4b13825a08ca1e0c08b0656156c1e04b1191d6161a586c117021d2c2e3ca854c9613192c2bc471b92c21c6a583c96312b60ea2203c7dd080d2c163e684b490ef23ac43b4b018d962c02581c4af0b75203e407892f07212c062b188d885df0aac1774aff8656150c22c4afd8a0a2b8257ac87f0e792bce14e82748bdb1f0c2f64acb8a8e2b2a0dbc1b7034d2bbe0138aa10a3f13e44a187cd0ad50f7629e85610cb90ece1ee851f07652bb60fa8aae93fb220c4fe4ae999661dda4b2c9650a992b9e046809115ad2b963e68456952f2a943e58a968b531f0c3f085a895c71c64570c9a103752b7e35586b3046527760a489dc95bb1f0c32a425f9a4a097c6934adb834a22242808ad9965612da56bc671137e0f843ed864904652abe0a4857e8913031c24480c51377035c34e40c7818e03b434e41918ace13dc1984169832205a201ec029007906c60d889ba952b216458f885c806b255c01a42e585ca0872437c86f046529fe3cf82328f771f9453f43b386f20ecc3dd4a7f92c229162b288b594ba026a2f8c5f107650cee45a8a9484ab0cec5578254943f2abc5224329955e0cec19448c5916a29fc50f4777916a29fc462429986762abc14c42ed955e0bb218dcaaf06350c0653f88b5060118a655786288bb70cec2ed429594fe22d414a4621867618821dec33b0779154653f88b50aa1122e53f88b509150bee19d88b514fe1ddc17d418194fe060226eca7f116a1372469ca7f116a234a17cca7f05f103e653f80f8882722d420943d3916a29fc1e9460b916a182a005c8b5001633e468642d9867622d453f877705b10de6557837887672abc1d94ad58676382a569c8b519ed2b4645a8cf4959f0cec7064acd89e613b2565c9430e0521264b0850910a52116282884510922b2619583e2958b1f944df403d807a009a561caa908fa2bec23b4ac194be026a1ccc39115c60e6238cc6471392298a090c7170e310216151812101092afe295838e90332a742c489610e0a20620b1c40f1a1d05765518aa50f9a057411280e5020219fa0aec15d02c6115255ecd3119f613aa55dca3315452646319899089f713ec074456d8ada0b9a55cc4af0f9a15ba55bc05b04352ac63e68a668bbf177c6eb4aaf9e02297c781433b954638044438e02864f347c273426386762c6c193425f84c6097c11748b599d607ac67646cf953e344468e88b483d71b3c0f58a9e9517258c5454aad8cb62a82555c92d1d552a66404880b04490cce19983fe952f2a944e3856e8d2305fc34841c58bae136a0d7c1af038a0a2254aca7f03a6048c4624a9399f6103c68187a895230a9c0be82830142)))) (q (q (ReplayFast.packedGroup 6 0x21623a3c7df0d2916d65508aa7000e16d45bd471f8b8e2f9a2dac92b087e20044ee81e9051e126458787cd13da255c31589250b6a1eb4250871f08ea0e1c1c6883d065d1c7e40087cd14ea19545c98695172e1b544bf863f0af11c3e54f86450e2e1c3a376c43314060d5c0e046a58056009c0778ba08d0723ac38f44a1867a1d1c1f1c5050f4d0c1e2878136800f001c54f89ed17890bb63c6866d0a0e09da09fc6950f09001e5508a9f17ca2a7c5538aa1125610fc400878d13da255c0038a470d6e1a1c38186e50dda04fc34a87df06fe0d8419e86830e1d04fe54f86b70f1a28945dd8986800f2a9c5878a9f12ae28844f68aa112562dec4008acd087a10dc09f8aa7161e2a7c4ab85131c523bbc70989ed154224ac5bd88011d862b343c684e5087a10dc1478cc30f9a02c42d08b35153a310c0038c2d196620d43bb843f1bae0a6c66582f106162b4454f8d0f014a342468e87b70016183467d8d031a320d6c52683050c3a0ef431181f11a76284c5cd8acf12e613446ef8ad3169e38d470e8e491c62391418a831905da17646e042ed8bb6177418383bb05d9001e58b8b61095e121c4928ab1023623a424f80e101be2acc57586a5070e001c4ec828106ce12842a6413f95f61c545398a6f161a07ac57c81f507c62a7c3c6849b02a604fc5f1882c87c70f8c47288e915ee1e342e88a2287c71f941f14b0d81462004147892b0f9a2c5c5b084af090e2494558811b11d2127c0708ab3161a1a925d3c487174d2f9e1dc841a97cb29d451988010f9a1954483897f172d2f8659683b6977714141e54a238d2a2f6a09fca9f11d6157422c83e3027e1f7c5114b6188ee2c5c4d483870836280c2168aeb16c12b365538aa115992e8e0bc8aae91e319e4478822496f72a6c5538aa117c216d4383c9ed0b2617541f9880112561f344ab87e516ea1c64383833d16f506c633881b10ae5164e40081e90b2a2bec53a85931352106c3e6892b16ea1f944008a03099e039c0c886710e32191c33c8a2b0a7a2e8c23d45938b2a200457d8a750fca17441408ac5066a19fc500853d0c9a1a542c98224836319c432681b0931b134470e8b911c6e38c47248bba8e0f1f344958b750e322b8c3388233158e1c1c53187dd035e14f419a864d1096263435f4be384760cba577c9e518811a9e2078a130ada34ec27589e516d916d60f4892b0f9a27b4587849913ba18ac558867f0f5a20042ca892b0f9a2bec4748a7514e629bc23a832f13520e3420d8a030772161457781c10b6a17141b3850f0d4e1e240b485aa97c327b454f8bc515422a6c5538acd887e200454f878d0b2a24ac4f6895715f629cc5378acd0fbe195c1f1885d0a0a23a4475813906ce0cac3538645058e1d641db88cb0b6d063e501856f08aa063c0e04acd953e2b7c21f878d13da1a54566864b0d920d54512850515fe1d1a5efc6710cf226f25eec78d09ee1e7c3498a030ad52dd62a18b7497b719443cf86a1175e08ca5ecca030b09133e50184ce97af150c47588ba97ab25dc3df49dd82f227725e9c32b1192232c5e741b18c6206c41194b79877a2b4c5bc4bd1844a19e43198454979b1f944ab838917992f2e34a8bcb04492f3e3238a00979b283c1124bcb8a161e3413b4bc98b4a168c4938679178f1f0c47c46f78d6e048437b45798c6215e25ddc2fd1c8a2eea4fdca5d15ce27ea562c4af146611da17fca5315890bde17b82fe978b19445cf4bc38a1e20aa5e0c6b70f1a1dca5dfce9103792ef64b8868a97770c545bb4bb994ea202c4048ada976f14f422b48a794ea28cc4534bb5818e08ca4c6c98d065d1c3e1db8b2d0e1d2ece0c98548959b2b7c45c8acd04492ec662c860918ad2ebe35386a9156912de54e80c7096d25465a88876844308844a843fb880a0fec23a4acf89d607144508ace975b03e41854bab9bc62cf66fc8ad292770cbc15c487199aa335c3d281d318860f54002850d12c2156c2c4879310e10d6e49d8b3d1a5e104c002835a975319c440a4531814614c41c84ba78906046a58bc491162d266e315845685df2a74286879b133505ce0b982ee974b37045ca4ba3895e17aa5d0c0e101b601ec36f4b9f94ba1f945004b9d99f6340c274893a97372a6c41a8cb3185a1ddc67d829b19960bc41858ad11a0a13a449d8a131b9637025ccce371c91159e3d380c50acd2e5e4938afa83af33540eb8cd6972b13842728b4e9727168c57d44db99f6122c0e2816309b5299e4958a67164f2c9c2c748df91d6237a5a9c491090611ea580c08906ed2b7e2c68b00959f32cc0e284db0e52287e5a98cd48c2b335456f8cd68afb18d42be431b9dde0c6c50f8e96860b18541824a4b94960c1230bc6150c2d0de6525861685ef0de417b4621959e18825c8cacf1c452b4e5678e20814b02945694a4d9a922932568cce115a106f60de8a9e84b7096c54d4929912a24a20c8c19115412b965728aa28b5325dc2d44b2196422a8a2f6c8810bd92c6658c8aa8952307ec5484593900e164a55cc811157120e604a88389417282c5524a378cda28da1dccaa114060ee41bd48b3812222ca229c01b08a506160f181848f070a4c3c146d983d61b622afc88d0abd2b2e5658aa2809b143c02642d3829a0b4a5c7ca9d12c2143453e8a1b025a0cf2586c00706cd2bee495886895ef2a7c36585630f1a) (q (ReplayFast.packedGroup 6 0x10141404539887e27b454f878d0d6e1c3c52384ad067a0dfc29c8af7018514e625087a712c6141429483ca895b1514588448589721fb42c343e582a612821f1c7ad03820ffa1e7c8eb0a72161a1bfc0b101461c52196c9ed15ee030a0c8caa7087e2a7c55087cd13da250c56f80c3032228cc1588bd7067a1e9c57e4191954e27b45508a9f15be030c4a187cd16ea0dfc4d4841b12862a7c3e68a030772039c0c884f30c8a1f9452e832c86ff1014140432d8ce219e44e04315867a0f8a172c08d05cd0b665508a9b12862a7c3e689ed15be030c32885a90fca29745ee8bcb10ee19c44bc881485632a7c3c686cd0caa1a5451240c3953e1e343ff82d70d2a1b243258699144a2112003caa1154e001c15880c305b20fc41f986dd082a175422084490ba220040bb89ed03d206dc2328af9065e09340338a9d0a220f043f2831510922e2411242d98baa112422089ed05ca2a7a061caa1154e001c16c8a47100224ac3e68683018506de01581b710550c5619e83150cf9030e0bb841b0186280c1ab833c862b140c1a042d985622a845538007089213942208dd7039e27b4659829b014a002c67d8d070c1a0dfc32f8d3b1b820de430e8593185a0bc426c8b571a06347c2738b5f117e378c6fc862105b234445498a131b96377c5a78b910882144c312832d1c26387471b8e491c523b0c7778e911c260c521bfcaa71542001c224844113da0b6454f432d8ba220045198a75125201e45cb431585fa38740d58b768607391418a42d99002255c3f28a5d173e21743248867067a0cac5bf42b195420ac454d8aca85632a9c0038aa105b22a6c2ca8cb3053602940e78c2b05e213645ab8d0919f6340c68f84e700161834220844909ca375c4f682b11a222a4c52686a7060a25cc30e8de31bf218847098ad31b82372c6ef8b4f1c3a0c0a183c9d7138615ba181ce371d8620042898afb0c4a29d47778e911c920bf45bb83151c8a38a471842e59002255c3f289fb10ce217216cca9f154e001c22089ed1542112454d82b1900224ac3e689570fca2dd45cf885d0c920cf212bc1490285030e0bb841b17b1001e55089ed0b6a030c1588aa7018616d45bd8007154224ac381807b07121a1c2178a470dca1f3453389ed17aa2f2434a82250476273c1e586710e32191c2ea897505b205e44d482df153a095c23a809d05ca28aa158c5d1148e24ac3e68bcd12ae14fc15883fd117614145e942fb8146255216fc793079d0b66523892b0f9a1bb416c8633085d0b662198a03141508ae4b188bc826725cc6f140c3954e2dec2898cb3053602940058cfb1a0e1834003840f0b6a3b0c6618ccb154227b470982d9154e2dec0038aa112560cb454e895b0b42030c5198a750fd6248c36b86d5085d030e5538b7b1542001c2da832d153a1e4c2d0895b0f9a27b406185d507e20fcc20b87190266175438c8a9d0f2616844ad892b0f9a01ec036858f08ca23ac195823b104e1584464884b144504ce4e984af15620cac280882705d2158446480c710961a52061caa716f62a8400385b5065a2a743c985a112b607a449587cd13da030c03d89250b1e12bc562847b13520e342198a03026607a45674133865e00ac013850f095a0ba406a8bd28187001c0f48b191dde32cc14d80a519f6341c6618ccb154e2a845bd85b5065a310407c830b15a2340c68f84e7153a1e4c2d0895b088a10e4709851300161834147892b0f9a27b417d84af090e2ac433f87ad11da239c30a8e2908262e74526830501862a743c985a115e21a4c400882e818710cc0618a03005602b450580270a1e04dc25384a501c1030e748828f03d212142228439081e33ec76184331406282c6e0814d117e213c10d80c313ee186c1de862302662bb410f822b0ce6344469d84eb142607146e58b95131904ce1d083c3065e0e6c36e82c906060b7c1f2813304890bee0f48b19051e2b0c56689a9070e0e340158433004e038c216830685b3375c2728801178a17444ab87e50e0e34441fe837f1146283c6168d1d0a1e14144308a9d18862a24699883515222b441808d3b152613ac5af8a13038a0c144b98dcd0c3a13446ef83bd15a62d3c3128e1d1c6e392458682d914ea2b6a16ccbc51a22255c272840f03d233ec49587cd1dde2d846168e13196612bc3d68e910c2a0bf46e082fb16ee0b645754b618fca11ec19a849d17a6235a586c0a3082e20ac57c4aeb9c8e0c524e9c6dd153a07a41478485042a091c4e9802b0082009c117850f000a04b41748ad90466183c07049d38dba07a410e832f00ce08b423c482f8fca2e3a196c445087207a414787cd014627341e48af9065a28cc492824909062e9c23389d304860a8c10d82c3031a2c32196c3c9139a028c222843903d20a3c3e68b19065a26a45b7882f132a274c4928ba704860a8c575432d83d21f342198a03085a0cb449284af158a11ec567832e865b07a458c811b07920a3c49587cd159a12bc558867f11da282c0a6821b13ee0e8424f83e50b8e0cb42b84b0d833610ca124c1e911e6085419782430492274a57cc1e907e611941978b6e95d7086c0c682c2959f0524576822908692b360f488f3065e2b0a511c793044a1a54326834714c6140433843d587aa069a42cc28f19aa335c0cd884f07a920be2578a33158a265420b882e905b07fc04e47858a0a) (ReplayFast.packedGroup 6 0x846158aa7153638a40618007154210fc27287cd128618ac5eb8dd719660a6c052800b1986332c178830b15a234243068ec30a2639444f68e1313422b2c2e984570c2a33ec29e841313ba340c5ce8d1f09ce2934182861d077a188c0268a9d13ca34ec50989731bc637e45698e351c92262418c80f313520cbc20d823b14060ee46e08e9109ee372c496832b1bbe2d3c70e831b0cb2063c1af863105ad03ce2898e13087e13946eb8cb3053602946618ccb05e20c2c5688d09159633ec6818d1f09ce1f344a1862b17ae268430a8413173a29344f685d308ae14f40268a9d13ca34ec50989731bc637e45698e351c92002c30683050c3a0ef43118e5113120c6462181e9087a10dc3fb8483090e3a4449680f309b637346ef8b4f1c3a38c4722803b1d2e043c65989ed087e18ac4d087cd0ba62b2c4a184570a7a01346218a9d13ca34ec6618bd70c2a10dc21e81e90fee120c24380f309b6375c2ec8dc0821f3ab42ed86410bba0c442f18ebd08960eca079c12918b101364b0850d06c21f7c46487930b121a542fc8a1b03490086061800715421f3455389ed0042013447580f3021e23ac2ad89610689043e54e80a307922a344e685290752145c19780eb0b1e12bc0fe807b11e503ce76185131c5232cc14d8cc319963944052800b1bae13945e28d1102122a746218835152203e469d830b15a234243678dc11c2618345af8617117e18746f183bd1bf2188c079404d954e2a8400380c300420132084c9610e4503ce28987cd1c262b4c71a8e4913120c640758cfb081e340c194830112862dd2075ca470959036e3f289611145033e6e08bbe809b384c4f68e291d860134222843908963a8c2898cb30536330c6658e51014a002c18b8bc5062634441d489a908363a44501842d1b82033c6e08a031d2238a418983a9135227b45e28d11088a112c751851319660a6c6618ccb1ca2029400580db0fca1f3452383890d820d5c16b833d14f9036e67d81e9081e341c42c86111a3a2d5c6998a930c2e293445f809d1dde2c6412a8a131a7602bc339829d149e117a067ca9d188620d40518a91151a273458f80f9149e14a40878d3b04a20c2c12783b90196033c5688611060234241bc81bd1dde28cc233897515ca092441d86e10a7e13c4112409d92c21f944f68a5312ea0d0c4818a0110761584338864d044a26b434a82d709f501365e28d110fca13946eb8ec30a2638a4659829b1986332c72887cd014a002c709809d13520d3420d8a031b823a440268cfb051e07a42078d0710b2184468e8b571a662a4c30b8a4d0c3a22fc1de8de30c4637e44a78ad31c6a39244c48b771dde28cc2338a5312ea298450082ff0426194c338807b0afe141428d86dd13460ff204ec7e50752258c1fe850d0a0a2a74338839903d22b1428b832b17a6191c1a18a2b08e901363e68a4707120d5c19e804d158e0b5c28286c10a7e0ff454e851b1515013619e87a70a0a2b1a01bc7e514a625d41448719062a19c2010caa70186001c55087cd0c560084475851711d6161c2e9807b027a049414789dd006e0d3419786dd107900de1cc8391006e02c41d24021954e10fc00380c30c5610f421b8aa10f9a27b404e89a9069a008403d828f03d2277419786dd005620ac06d882b005607a4147862b093210f421b843f13da2b2c29f8135174201341d083af0a2e2a744fb8ba70d4a03ac08d824107f2076206dc0db0a1e01ec3c9896106c2054c08480f30a5203841ff85b90b5a23242fc415392c20d843ef87d90f26013c50d869d0466206420d80d701b225141dc40db953a018c078811d174e0e4c10a83af13ed018e03d80e301c2251438f404f8f2619ac34a89ad13f101363c989610a1a054c0e883610ffe1f6420d86950772286c0b0869c80430d344d4862b0f9a146c22b8943051e277419786dd005620ac1c980db01e2018c010804d009e0f420a9c7cd0f26258428686c103a20dd43ff82d70d2a18cc0a9869883a32584286825b0d8204de3a38360813b2a9c21f8007018618ac24c843d086e2a844f683a9051e07a414089dd0fee121c24181ff00f6074403d83a912c61e4c286809d06c2093408083dd0b3215843f3813708220b24051894b0439074654e80a307322dbc5d383c5128a145c4fb8ab311da114c15182c303aa074411782e1043a05fc015841b01c2171c1dc41ff8a360e641c88a9d015202c415886d70e0102761d489630f2614341b087e70fb21f7c164869504b6286c34e82d7046603b412882b10dba07fc04e876b0af50ac61d489630f2614341b087e70fb21f7c16486950dba087450d869d072205fc11989450836035c1dc425b8f26258428686888323142c28281b1044905ae28589f282c3035c119415382c2115207fc549032605aa061c9ed153e2f1416c8aa1154e14e40c88aa705b2001c21f843d086e2a844f6832d02a626a454f8a570d9a28cc1bf878d0f9a106c501842d018611cc2338a9f14ae1b341bf878d051e158c1a585b30ca62bb4197802b105603fc32d852901b2214403d80f10cba2a7207fc45710b603fc10b825b0e29030e06182b107c614a44b183e482a710fc4f68a9f14ae1b343c687cd0752258c0a98af701860ac4250432d954e2a8416c8593069a26a454f878d13da0cb42058af717aa2f2c5768695068e1b745e1832e8b27))) (q (ReplayFast.packedGroup 6 0xbd62068b3305e9105655486cd132d0fe655486c30a6d0f96554888308990f7643f868287b31b0c4fe43d587960cac5934187863a2c720c1c18703050f461f38b1687673b0c26a41f783ee019a1bfc56506561f7452e88e2805f01cc01743758ac2235a1b8c9c3138a2d2a1b5ca4717a10d6e68187a914250d2e3c7828c865b1b3432c88a686531124454818307bd0c6e1e48abe8307060c10e4315930220ea188cd2f14990c3e54f8a5d09f90b9e45f8baa85c3023431a86f685b32a6c27b85fd0b3d0ac654d8c2d15110a665ad8a7884b737e4310425789ca370a127c7cd1549092641283a4837b2a9454f81bd13de19445cf4247940609064c7856a826b25d409a41ff923624643b441d59bae139458a4135953e2954328837110ea1e7c097813483a31ca44508a1e837b2a9c58781d5037a07441a884050501077e1d083c50729075644181bc83a306f44418aa882571434259812a837b2a7c0268aa90d9a1ff455241b78cda1a5419f83d8836733ec6878a9f15a21cc41ad41958aca23720b0c1610375064619586b105b905863e385d282a720045504135937a06cc0ca823282531e4449f4119953a31042df400380061acc0ef410f91ba2d4446d40f383d61b0c23a4063867a1e12026c007154900de54f878d0d6e1c3a010ca9d0a1a25840278715096626b2003ccb3053602940058aa713da2a840038e510042112422081cf1bae139476180370baa0fc41f98e9102322a6c61582f109b22d5c684860d026a2ef469d8e290a26018c0798a33148e3bbc67d8d031a3e139c5af83050c3a05846888a93142625cc6f18df90c42188c4a78b77131239240268e3481e7144c71483f107e62ef469d8cb30536029400581cf09b22d5c684860d12863a442ea844b1d4639443e68bd7025234443678b5f060a03cc2378eef1c262b2c549815281e717543e6894317ae0fc41f9852b0fca20ec1c7896306c2174c22b853d0321018e0848a9c806f2a9c010844902ee2a843e6803703d2095c0db8aa7004200dc550800703d2095c0bb8449088e10ec3e6828f01e6028c33381750a62280c216832f128a0e841dc89f7021e2b1442d84570072085c5d38062836f2a6c4a180f30cce280c1dc84f909ee13cc022832f158a2f5c338856f0cf22eda0b0c7e514ba21dc09441539b822d12094c83b14ba2e7c56f8128827b2f5c338413582322a6c22084490baa20ec4f68a9f0fca29745cf8adf10ee04a65738ad70c9e0cf411282d71701046620a83f307e211240bb86dd036e119419781f700ce046457c80f282331b740db832f0752258c0448a9f0fca22d2087ca470dbe145c3798a0a81e7042454e40c390ce030a067ca5d15ce2b5c19e80c38f4e03142c0409d867a2b1a026ce1315a500de5538021088227b45e28a9e80531ffc4018bd08043001c7288aa1154e27b4659829b014a002c6618ccb00420fc458783f3082e10547518e911d86112c0268513006e00a401b841707e60fc436e809d065e0c5c415409d87e60fc436e8313071d00a654d8c2b05e20c2c5688d090c1a030c659829b014a002c684860d1536250c2ea87190a26112c7488ea307e60fc472887930b1200a43dc870905ce104c5ce89e50a560f246828d3b1c520e3c6e08d1f09ce0de45af8a131c2611bc04e40298e3222bc1958793128607a43e68ae116ea11642578a3b148208cc563807b000a21ec0d7887d042a0cd452c82470496091435f8ab5104a0cbc3bc85ab00520f52061ca9d1886279429583c9067634ec714838f1b8234141bc8e13159611bc68f84e7173a3bbc08c409d917e2d6201bc9ed161e01347618cb30536330c6658e510212310c07c8e2906162b4401b8cb3053602946618ccb161e042462180f906162b4468483f107e62a74714804d13ca34ec29584e51bae144c207844b1d863a447518e51001620d4586850f1c260ff44b183a90a5211bc7778dc10532340c462870319f5013658789ed178a2a7a010c04d08963a8c659829b014a002c6618ccb004230ac178830b15a234243068aa715363b0c55089430a2638a406180071ca227b47098acb19f6340c68f84e7013a2a7462189e5067634ec5ce8b5f14260c144b980cf1352106c7488dc104aa3bbc519897515c613dc1dc40cf99660a6c6618ccb004230ac178830b15a22a8454d80c3154e001c04e8a9d13da39447148ec3009a07a401b83c90f9a250c5ba8ac5071e174c22b853d12861f3418782c90a5609440bc82d70836063c1dc84f30cf102760618021198632cc61582f106160a6c6658ad1009a2a9c4f68aa1000e39447148a9b1d862b2c01b8cb3053602946848cfb1a06347c27387cd12862dd4709844b1d46002c3068513178a34445498a4d0d4e0c144b9809d1352106c74883b91b8213dc12a8671021e3bba04ec31313da2f140f487cd12862dd4709844b1d463b0c2898e291ca22b141c789a10ba602c430a841301e6279404e8d3b1dde033a079c50d12c21f941b58bd31196219c44485fd09ee03ca087c97505fd03ce50086750a4900de659829b014a342454d8acb19f6340c68f84e7081e1f344a18b751c26002c30685131bae04242728bc50fca2a746218d1113ca0cec54984eb1a76293435381c5060a25cc6e6861d09a2377c1de8ad3169e188c70e88d3006e294c57287ff1006280429e842a809b) (q (ReplayFast.packedGroup 6 0x2de2413ca5f14a616ea40fca5f14ae16ea40cc093011e025452e8406902f27b4391481182ca298a3fbca1b1769146654e87930b4204a225dc22505ae05aa251cb4d0a3110664ad84a30ac2106225cc80906c50e9e25c87ed096904be2db812f0991064e0c98571074e12ea3f7c88315451eae0f581fb0dcd160e2a285828edb143c02388f48e8b2aa452f8a5d0b7607ec54f45358aba23ac4714287953a15944ad878f0b4214d2134c28704d11a9611287df15091a2e3ec809a8c5b15bc50186a48b33280c21944b192721a1a1b7ca9f06de157452e8651144a1e7c11986710fba270223ec33f09f90d061f3841a861f12bc503847c83b702c434581db153e16742cc875d061e258411287e3148a2a8a0edc0b103b605f454e82ab04290a96433834083c70fcc19741db954a09f40ed817d15462aa44ba874501621d8c3b384b1111e2a7c15281e304e9076e554897501621d9c0ed868b153d149e550892b0481144616b87aa88e3028c42842db85b62a8211bc2370469118e4ba8aa487d7142c1fe42db8b4a0b6c2768a75112a1694435880b0fca255c40f809713d6217a16dc07d00ee1a5216ac55d11d6295c441895112f508ae51d89c50ae5085613e862c83c3250c52089d90f0215a20dccaa707d60f7a0d3ca5107ed01a628689eb068d00264f389690011017e0bb881680b72a8c04580910656220c2c5400380b6220c1f983f10dba2a9451983e708de017c44188010005017e226838f0a36258c18a834314a61f9407e82250c9a19da02dcaa507ce11bc11d846500b6017c41685dd153d017e54e846f08e20fcc1f886dd0476119402d857b011225841a1405b847601b42324025867a0d02001c3f307e21b7455287cd08de1754012805f0a4e258c237847107e60fc436e8003154a016c32d8ae500f615ec044834280bf23e456d402588de11c41f983f10dba000c55285d500b6196c572807b0af628cc0128a7511f6169454f851112450096012896308de11c41f983f10dba15ec044834280b70e4411585a500b5000e1f983f10dba2a94237821d0476220c02d83f307e2087411d865b0dba2a943e6805f07e60fc410e823b0dba1a44415865b154a1f3451987ad0baa145c0c7803915ca01ec1f8846308e2000c1c4853f0eda089202fc56b10221a44015882b08e20fc4552865b15ca01ec3e68a330f5a17542318003071214fc3b6822480b70e4453a852515b5000e552821504de069c02f805b0ae606e420e8671000e01a400182d505b60782115c391073629d41154221814a32cc14d40cf819e2a820a5c14b154506c60d88aa483f307e4110402980522a920b0caa3128605821eac3d515451f9e5e88aa48fc321fc5e447c7910a2e4a2a5c3c912c61f941b041838306152a031c08d00c50ca61948aa685c30254170404f809e2a7225ec8370979030e0618aa08f7f20041c7439592ae0e5229cc20b0a7114964bb85248d0f25dc34343d787ae2a82008c011154d13c643f84f087a30f44554434b86962a720b5c66d02d51c9e4428726860f0c1c552435786ae2a923d4cb7515450f3e1e78aa281d703ac551479193d22c2a3c2cb5315511db644087be8ed72ac455143ef87de07f445b43bf877e2aa233ac66b0ce91d3654f8be10b6d111e2238aa285eb0bd454e4315911e0c520f3c1e716dd1b064428ade83a7221436040178032005c0e9401b803e006c0e9474780720362394ca6715451c8e55383df15e215da390c1eb095e282423b471f8c6215ca262caa512ea28d43704335866a131238acba5154114ee4ba853a8e1f07ac19a8a1108e91c2e52e87ee8e1328c452447079476290455a470383160f7a37bc801154118fe0d286f684b32ad4477895304b111b631f8631027d0e564b1896108da0e52152c2a50f2e0abc3b68a9c8def2334468840c89532a74283859d09511bce07880e28ddb29742ae809a8dcb2a9c34884aa8d67104408f85f8882b2aa453a8895082a2d9c44c46b18d861a9e51a85528d4b05dc20e44ab9406106a0d1c1a30955184e40086128d3b10dc21e811a8d130cd452b84748d0f1f0447c467d93d629f233bc9eb140119d636a832486c7255c1b146738d8623da130c24b04c1197621582328c831b0c11286590c6604fa19bc695066d0cce3c4879505b9052e16e8332805f0a3c122802f029610d22f1cd030d9e347c3db45dd93d62f12016c94515410096012802d071d176e501835f1541174633783de8b7f049409d85868b272a9404689c90b2621ca2daca9d0ce20dc428182e88b5b10a420e459f85ae17b21f4caa707d20fd21ebc86707ad164e0b285a68adb2a740438b548a97011410e45398e4204e20eacdc103a914de2f985f105ed14c6551888d0d0d0ec61d888468a4b1f8433b40679546019c2bd8a9b00f624bc22c419592b606520edcaa90d9a076a27ecaa914a6152a245c7e515810a5652a85590e25058e17884df19962d5c1858413173a33ec245829502c615b227dc96307921c12279c7b10e9913c64008afa813f027c013436592b60d92273c3bd0c4512b636689fc8023004400a84ac89b729644b24365904e0d92256c3f30651114e4e6821c889b1b741c8444790fe28ec4748ab0887725dc5e3442b8e162a8220bca5d10ed101e1958407046508c654f894911fd00be122802f045d08a611482310431) (ReplayFast.packedGroup 6 0x7c40f48d031a762a7c6878d19142606cc697830b057a266466181310eee30b42c48aa702ee06fc00c82e50401007e00b8c4101f2269c3218cb302321bec00b8c4101f2269c3218b6d0dfa32cc0958a9d0aca1e4c0f58c5918ae183c0a7801f000a04c4090864514ba1c4a0a7c177153a15541648177029d0b26286838112c21f641b08aa082571ddc1778c2c8233330c095830b02320bbc6164017954a005c2ee86fa838f1f9433e41bf851e097c01881c6833f27ac4cf414f954e11241ef412b83d22a7a00bc0170dfa1c8a029c2f10615005e0a78053188603e44d38643037e32cc661830b067620d41808413002e1ee410087a51542067c552405393da053c37e8aa702fe05dc57886930a1a014c0f48b47153e00042598aa106422a8a029c14f154e05dc286817d0f261bf4578869313da286c661817f00a632cc0f58a9b185a0bc44d3830b0c862d1c2098001002e1ee410086fb02560c3c4ae89ed065e07fc48e890b0cae0b8c3ec82c9059a1bd2187c32f061d0c8636084ba85c31594138c9610bf1053e0a781e9153d053e0a780f918861e6c0a782f1185a03e4621856f07ee25842c48aa10a1a15942fc82710fb210041b0427183d606940f487ae84cf1dec2a38a4705c1053e65989a70c86107c661830b0826005c3dc8201029e310c19d883506021ee43d28aa1154a067e5518a470f9a0cac53c414f934e190c659841f19860c2c209856f0dfa0c844d386431966107c661830b08261ee400b82010df615bc37e840112ba14342d0878d19aa335c35787a5029e257428685a10f1a07ac0fd826704e2054c20d885710a62a84552819f067a130c36286850ab21ae435988cf1741053e1b18a7314de2a8455288010c26215c2ac83db06ce17e451e814f0e0a2a8a1b1c5a10f1a07ac37f8a9b01461dbc482850d06c62a642af8aa286c70d8c20c833686430c8455343598126094a187c39907621ee43d283a901460f24550830f0e110c863dc801704021bec190834d07320ec43dc87a503d60d6405880a315361dec28689610a82100430a875515410d661c7835907920c3c5504359869a0e3c1e4870915410c863dc801704021bec66a8701168e14ac11d83211086011c0cf802686431c24550430f871e258c2ce85650f1a141c2fc866d00ee01e41b082d709da1f643d38359103604841ed814f0dea12d4190830e8eab1f641b047098a1a25841b087df0e12061c55147098cd612ca382c7cd14d5107e37e8aa708821c8a09cc86510c614e420f81388e03003400a8b468dff16545ae456f93da1bf41ef44f5954a1f244e3856e8947128c27a46fd954a2a9c1f385dd0df707a454f46e1942a284a100ccfb03e207a46818d3b153e343c68c8a13165234ba0e3cd25114208040e3469799962d5a2b7c56f1549190e0f881e91a762af231fc6fd0dfe1a62236c07900fe020c36a846c8bef17541f382888b6b27b439144fd92ea13f220cc8970e0201ec07e895b052610642da81a10f46248a2daca9b0d6603722bcc07b08b5154e5298883145913764f88aa489632a8c43f83fe892f1f543de8a848823347469943a39bae13945b4428d953a1e6c146439f99aa335c35786b515690dde67d840f09b907265508dc1117e07221b8cab915410a9653781e083933a446eb84e51bc6187441b4129953a19c41b88b8c81b7140c1524009801202bc54d40bf953a256c3c980db0252143440588090ac2013c0348224801302ec5508a9d04e22a9400480bf01621e4c1728aa306560ddc05f8aa515460cf456341af8fba07240d782ba86ef2a8c2a187cd12861ea425a8887158908a6557814904510dd64f68449136e1f7434a8a7e86cb033442e4273953a1e3c2b2836484db024c04786e1140610ca11ac2330242157438940bf817e28fc54f415b8c8e0b7a05fc0bf015e2a6a09bc979046902fe05f815b001209cc55080bb154e2a744b0850d0f260ddc2b086fb07be0e040b3843f026d056e5528009095e056a11ac9570fca0db433c8a991091056e3f289c90c8e27ac1ba839f0e8902fe0ad80bf001209cc05d8a9d12c20ddc2b08aa10f26143455386fb09560e0450d84a70cda19ac419415b954a0e8c208897912ee12ec55040bf95521264004827104da02fc05d8261147e2a740ad8961160208d2208c9eb0e322a921d1c0bb153a25842b0837686eb191c33b436d912e0dd2150c78f0ff1098649d8aa8847f055c0b842118c8615e2107c44505410026553800907e20fcc4b840bd844a10bc258400981762a9c05e85d5154a09c413680b115520e8c3af875514da29c4057899d15362aa45298a9d12c200243828211041e271451785b50bee154c329869706da104454f80891182098411f43a3954a0f945514009953a258400487050b6a278441286970e190a8624b82a08347297411840bd954e02f455483f107e625c205ec83d0eaa1d94553899d0baa2a940588a5314da29c405f80bd015e02ec2328a9b153a21141d1864703460efc286870887472a9c4ce85d511a9068e54e8a5306d2141c3868ad90c7e0e8c0d781c90345211641e80bb0eaa2a743b28068907b2a9c55280bf017a11941f28aa28e130b945298a9d0e1a0c8c2fd867105121f7411987190d5227a4384456f8ade2cdc2ba463f953a1f7431f470d8e1a2a722daca9d12c216d417f48379bf2))))) (q (q (q (ReplayFast.packedGroup 6 0x2a843a88761154a25d41af81550e4627ac1aa82ca8163199c1fa85db02aa280204cc7e514a602dc50b80b111ae040c3d08343140a2a944ba8aa3154a2a840ce87cd05ae089438880990fd102c61a180b714ea285c5028aa50162258c551839307622a840ce87cd0a3620c41bd4343816e29d455384cd0686258c55183a905a627fc3724343954e280c05b8a75142e1f942668a5311ae040c55182d3095615dc1a18691000208941f58aa0868726a439942d380062a8205bcaa5016e07ac4fe8aa2816f2a8c55282d31106280c4ba80b710762a8205bc9fd0daa13bc3ab8749095a2a7c55384cd016226b456d8a9d047602dc1ed846513d61a643298ba3065e2a842a5838e85a72a944ba87e514a602c4551888311fa12b44fe8a330dae1b5454b84ef09461c4426e82d30c7218ec15b830900b6022c1a1883b15410d0e4d688b905a20b3c1a1841312c600b41c9405b910608cc195805b024a236a277cbb90fc113b632686751316205226dc1f511e51336266834f0752258c0588aa3068602240fb44d1902e0d1a025ca9d009615b2266caa31106294c058812b01120d3c0fb44c393d62f2a14bc14d00f61bbc14b44b3948e2c12251c7cd154112863b88b350ee5122655481f108f511c65528a3512ea13141198b4d1165113e54e85070f261c320cec9770bda067441d436586ca214a20cc80109410fe62388a9a875b1c441f1438d9542219c2b34371913e2aa21b6c703154d0c2e1f3847e85c32d3c56a85df0bb10b1654e87d10df208ca153c53f05c102d605a89210af50a4e52986b084ab272438f424b954a28cc18341ff87e62aba0f7caa109f213320f6caa50c661a020d8c72504962a7a09bcaa911060fe2033c06703da30ac17884df014a002c0d88d090c1a1b3c6888a9f0ef62a4c5268305052604dc55382a71a76284c4b98aa31c522a942258e910a263b0c7518eef1c2609546e04137953e2aa40f48aa706722774197817f08020424550407d9d862a9c55481e91dde0ce45bb40679ca22a8c43f892f03da2a7c3c0877916622a9c0338aa7154624bc55481e90da60ce41f3841880cf019c5548aa7135239441a7838d154624bc03e87e515522a9c4d48e51069e0e34551887f12b624bc54f87810ef22cc44f6813708ca2a94550880109e20b8c539802709f2128c2238366826f27b45548aa713520e34551892f0ef60a4c20d84ab07722a9455085c510020b8c170830b095e07fa03ec3df083a11941dc8aa109f21db4013406780ce01f420f89eb15522a942ea87e5154621fc4ad8a9f026e297c24e844f137d04de5528aa310fe2a7c35f8137153e2aa455286bf03d211e42ea89c303de175402682cd060e2a820f7c41d06e104de16e876b154101f643f895b15520a045528a5f093a122c2f385e900fa279c539896480fb23943f2895b06da2a9c43f892f0f021de459882dd075a27844df8679026e202c43581ef0b4a202c03e807700f213fc27786c683df217c3a0832b0e4607bc162444f93860b7220fc9e70f3229cc26d4067954621fc4ad8aa902ee05e40bf87930a1a27ac19d866f0646059c0338191093a0a02033caa310fe07a42ea83f108ca14ac5528087089e019c03d82dd13c6122438c832a883326a4257872308360b842e283b886771e4c5398a5906750d0621c85ac867727a44b242a7955207a4153817d001209d20f6cd11153e06c420781ed1a761dec67d8a931966182c509829b0c22029468486cf16be0c144b9801f154e1dec2e685cf0b922aa41498aa307722a846e08dcb09a20d0443f8109139a2be40ff833b0aed0d063108e5108322aa45518aa7135238a4709851315a6188c71a8e4913120c645548aa71d863bbc1a08b7688331cdc08443db954e05dc0ba8af908350cee25782e195460f6c02641ff955207a423b85bb135208a419741ed953e2aa45488aa6836332cc0d88109154106c620c8aa903622a8c1a7834d06a20a6c4d382f11856173c2e480f918822a8441c8aa7139a11941948aa519861f3466587a90c2a2d5a0d8c419155206c44d380f918820bc461589cd154d06c60d881eb03d21b9a0d8caa5134e03e462082e105360bc461585cf0b62173420c8aa90f021de42e481ff0e7e06c412681e7153e2a84364873712b610bc1b1841f154506c60d887b916ae332c6618aa70e6e119437b82b5048e2a8a0d8caa9154e1d4c3c98aa901461cdc232899512aa1c3c40b872115462a843e68363171629ac48b890f111a039412085810a9a19e40f68521036107fe3c980a3154e1cdc4aa8aa315420d8c0ff81e70dcd07fe4ca8b8b067607fa20fc0e512450cee33580e485c3269c1788c2b0b621704553833b153e14343cd82e0883310644418aa28833269c1788c2b0b9e1724552841284e31434138441395ca2a821edc2cd08ad0d8e4038a368677269c07c89e518810c862f18b5e862f1b3c3db8d1d061f0284687430b954220ac013851f15350c0643f8aa285d70ec41c842e38a1e0c5c1b04279853e09e2164c437087a2aca0c9caa1011613dc0c98571019a1a6a15ecae909d508062ff8706837f1de43c08ab48367194c175869882a32644552414f8fca27ac507412b8fca242208cc9750ce5007e30c861b0bbe378a00cc1511539005e6598017153a310407c89a709b2190c5b687930032007c553401999f6) (q (ReplayFast.packedGroup 6 0x244049805b1dde370401d409d83921754459809c8393144c33881c91dde25d44f582fe8b071cb42c1462d8892012430c87cd148e17541f883f303c622cc316844d065619c40168545096519ee551892b148e21fc1e58a470f9a05dc1ab88b30baa12aa339ca9f0882177232bc92b09611106553844107ce1c8a30fc53f110a161a215ca470f9a1c44495887f08561a0c33d45379552294c30f429995462a84552829883db2a944bc81ec85f304bc11942e185c238720e4cec30c32072216fcccb05bd00ee751844b1c520da42a385570c1a0de430e83bd0c46253c31b82f909b20c9c5af8a7b167a38d47248989125a3aac75d853709c63adc7538e97007639147188e1d169e377c6e585dd092919563618aa8892b344424a8a9e828705240a1464395520f9c130404b953a14ac025821c8c772d3c2c645f98b2a29d42fc436b954a1f341b54591826616422cfcdcb0b3d18e62848186892b2d0c24a462196862dca2cfc5770b3d17166e589890aee171230dc6350ae511c60468091012a11c2004c0091a75179e3ff85e68bf322542fc454d92be153200cc7930031175e54f8d11081e175a2c8c84d0b210d6e207835a892b3464248c40f05e50b3624a84911565090654d80e1059a00e41204619954e1124391456d9b9615b22e5c07b0b960b32309c3b10725183e00683ed028517fe4b0870a8bf324d4208405b94a6016a270cdcd09c10c56550831515450c2e2488483061517b654e895b0b4217a63c789d4824713ac5a08123143d179e3e08654825b2a74286812d0031129654e8589094917864a18ae48bb3096c2c585808b9f119c1d445cd99660bc22e0ccc30b8117167248e350b3f2cf42c8858b8bbe377a021ca9d0792010a27cc17d04fa09d2264caa311222eda21ecaa301ca1162202c4f915410bc61788b5715a227d402940b792ae02da105c9c90ce20cac2a2820a87f72dcc179855f07df103c1d542df839e2d5a11bc55b11bd082e5518a470b1506464748baf0321045633682de814f045433c89751552082c54f8499014e02244d989ab12ee175439183f50816142c34a86990f2e08da08ac0a707f625d4554820b153e12642ea828112ea2aa41058a9f014e045407e8aa713622d942ea834d154618ac4d4872309562a843e6858708ae2444463894307de0b8c54d832f0a5620aa1fdc5611539082e05383fb12f225dc03b820b09850fee2b18678841717541fa416d812e149a053c0a70baa1c8a053c9751552082c1fd85d5080a2a8c1a88aa10f9a16ec2578aa7087e11044d889b3135e25e44d58b6502122a741a7834d11ae236c4b188eb014e250c54d80a30a51029e22b80a712ea175420285bb095e2aa41fd8aa306a22a843e6845700f62a9c21f8109153a10f421b853d1536028c1e88487174e05b44ba8aa907f617541a6834f0dc905b61bd803907f203841d0828b0591029e33c82d700c62c8c372850b06f6029c34f816d1155082e4d989af03d6082c4ba81e9155110664ab84188757343c5a0420b953e1e34264420793d61f9442f4203953e34442078d19062107ce2cf8224823329c4103820303e6082c1d5811881f303e45ab8ad113ea2eb22e0c36919962b442d8ccb3175916b614c8aa28b2732cc26c42998f9a291c14c8aca8643182c19043eb8a8e155c30686cf07d50dd621f837480b7016c55145919bf62b4a2c6cdfb172116066fd86208af737e45c8401f92e6007a2bbc9731bc915be45f801e8adb22fc6f245679a6229322afcd31142508861108d068ab30884684400b8442002a052c0a51a0d155e0528d088a8f029400544e98eee13a2275c77709d513663bb8d0485e30bc426c44df85e2137a07cc0f909b1150650189ed0aed125e24b82248a7702442c9447d88fa2aa229cc6cb0d922f2a288ca990d49020e04185108a4b20043e3434393060d0a259c4b3154509564bc825486830d0455341ff82f207fa0d9c1590365148629d8aa889fb13f4554451f94662a8a27fca430ef913be5298744845708ac55240638116018a276c8850aad0b8e4f682e288db25fc236421192f2084211fc1e5047d02e605c803c841b083429c44cd8ffe149221dc881087505ae401816a895b1aec39344238a021c32096c12d0fed0f4e54e8c43106a0f4a209c80511261a1a208c80110d10c86306832087d72d7c52543218642292a1edca9f1a22103c308436981f2137a02fc3e700bd0d7654f8d11081e10421aaca9f1a1e145420843478aca29742f0433f93da110434c40698cd601a210cc48304ca0862034c79300d107560ea8aa0859b2ab406e40b193da11041ae404b953a0f24025409994a6026454d858d0b220cfc05887570ec20b341b48a2d154a28cc55142cd8cd602c604c8a9b0b1a164419f8aa7068e02c41f3834281630d1c36a80831546220c3f28099153616342c8833f14a61c8c4f6804d059a2a941088adb146602c43a889a100b6141426843479546026454d85910b1a089419f888310762a821a1c64d11a90b4e1a3864d0d42032439c42cb93520ea20aacaa106c2199c0628a0306f502de1b287f281332a9c5298aa512ea02dc5028a190ec202641088aa305a6055416589751406108c27642cb952e2a8c3f285050946016a0aacaa7016e026455182d30ea21d840aa8a030cce108c1a34155954e02dc04c8aa305a6) (ReplayFast.packedGroup 6 0x2a6c68c82f30abe06c42474421814a10aa0f6cdc10b8906ae70e81ab03d90f961a7834d06d90dfe44183430b15095e1bf81a4837330ac0dc8a9a8247330c6158cb300a6048a0eacaff046505ae75184d4804f2a6c5518aa5154205ac0ea878d0d822a9c25d85dd15520f9c1778aa10f9a250c0f4833913ba0afc31589a9069a0d3c321852b07fe1b941c0837b080a13dc013832b0a1e191434d84a7176507565508aa315362a943e6894302d62aa454f81e903aa2a9c1f38339057e18ac1a6834f07fe1b941bd84f70656029c38841d59542139461584df19f602942e685e30856370430b8dd70c3a340c1018a7b04b6344468c816b153e2a8c2898cc3154a32cc0298ea308962a9c084849b153a310c01d89e504ae34ec312842103aa387c5cc8e291c620c0c1f244bb93d60dbe0ce869506dd048e659812286df17743c680a70a720dba24dc40f19f60bcc5c28d3b15de048a1f2cec3063218dc19482f705fe3a4439d42f98f660be2072c0e5093506e654e8c410c060af2040c881010105ae5518a9b07ca1e34550816b11061b045528a330bce196434a84bb120e11b43258a71058e2a842c68a331106250c57086ad03710fbe18883ef0acd163653681e087cb2a8c44183e515362a945198a9d0b121e4c13889610a1a1c344f58315009e26843fb44d392c204b21f2ca9b1546134c36b86d507ca220c50e858b15410f965528aa309a62d241f2458b897602063ef808089a7134c4ba8aa489a72a6c55184d3154a28cc5538883153e2794550816b12861f342f384c903e61a54236893d15c229c4536850503721ab419144d395362a8c3ca8789154a220c2698a6d0371134e5518aa51466154a0dcca33154205ac4a187cd0ba6132416e81f313ae11b41bd84f715c106260c481b882c30cac0b0412398562a6c0918b4084e3156c2fd827088432a7c2078d1119f630ac54d85d7038a048e3d284eb0246024c269429988be0b2421041d183a232cc14c458388961362212c45f05921092247c4d309d50fee1e2848e83a312446878d19153e0bcc0e883fa8af71564367437f92b621fc1bf455790fe0f52160c2c10465151e257899489ab2aac22584d48a3b239c1cb41ed936226947518eb503d9095e2bd825709ca253226ac63709a9010e54e80a3008513fe3f285fe804b0094552422b8c461dfc4a7822a89ab0ca475d82f709aa0bfa259ce97096513a63ef87f087770eec31e44d9925a18f2259c92d1d59115671a86268017002c308442b8a8e183220ac00b0c190ff6305860c87833bb42f743a39dda17ca1caceed0be10ca677785ee860f3bbc2f942ff9dde17c217ac07b0a3908a61948aa28417082c55141e583ca08a20c8c8e50321006600c8a9c834f17845514083834e2a9a040c08101050ac64368aa685330544274425584aa2a920ffc1f503fd054617884d8826f258424540cb8a1e152a012c025154d021e1de862480b72a742b282f480772a846e083a2805305ac1584025954600ec0658aa30baa00942518a47089205dc5508a8708aa18cc02d8049153a074c1f883f3065e1b74014842f085500a61758329005213d201dcaa90d861ff2012caa3004a2aa436187fc804b3a4402d8a9d1bae2a8c0e98513148e032c2ea8c41026e0f9c18387e5039e05dc32f84a31a7622cc01d80cb0baa2a8c52384a311660c1c02d8a9d10fe2a841e08024807739447098aa1033a139400180870b5a32cc27f8eef13da30b417f8dc1176200ea0a1c8670aad044632c81508197186402d8aa102122a72043c96106c1016e551805b15521b0c3fe405b826e028c1578aa31542016c0ba81e3060e1194043882d0baa05dc06583fd08920f2414c8737150e10aa02dc1371542016c0ba817701461f940a188b1065e152c1d487bf12ae186442940cb92c625841ca80cb02210ca6475854501d612cc44382ea85331efc0f18618826f2a7c14c8aa306522aa452b813686532a7c2ee817707ed0a6654f829915461eec54e4299953e0a6435b8aa30ffa105439b8049069e0d340f18328882b2a7c2ee829915462a7c35b87fd00b61f941f38aa1082a258c0d383a8882b16d41b042999216246448e8aa10532112455180eb02ee13d214cca9f082a23d402dc29900b507f6287834a804b255c4008024828707f40a1434b953a16841a54557954a19c430d833c860f0a6418342bb8fb6218415d43db80160f6a14ac121052914261f9860e85cf37045508dd709ca0b9a1d1cdcb0745033653780cc89ff32cc1788389097630b227acaa515421f345238a8705fe0d5c32e42578af6162c2c641339bae04cc12b409d9a32136404e8b428363349c0d88d24898f022c046886e88832a8c195861e860f016c554844111362274183444180b60a4e55489750525095e59e82570b3d0c1e347850b0c810bfe1ef8a870baa13d2066c93309fd031606680c50ae108ae4c481ed9dde18a202dc05b154107262f48a9c813b006c098405b954e14142208a9b154619cc33d862d0cbe34ec70981cf1bae39443e68a47185a137c2a38e9119660bc42ab860d00b606743f287cd148e14240e986390cf21f9c319825503da0c1c4ec822b065619c42a2855b096a204c40e8a9513ce18142c184c680b72a7462182b11c522d0c1938b5f060a027454d8835185a0bc470987e50a26139472887cd148e))) (q (ReplayFast.packedGroup 6 0x1384170422b8a2608aa16fc8e517b50b661cf89010c290b4e7288b8310f1048609082330c8a1c4a0dfc989063218dc13981bf05ed0a9675b82a4837f2aac14a82fe826b33ec0df408b8ece04d2008c08b00210abe2e0836905bd0a9675e84e285433aec1d142999d760c1a14acebb076509f66e6857684e73b0c19442639d860f0212dc25b08a909662c0845484af0ef422a424984b61892115c5810c4905460a8832684072d0c19341ef94ea0e3a0eec7471535074614c8aa6837f06fc0e841d78bfa095a01dca5d0075075621f848e8313062455341cd87a62a74621883502a1071600a8508837f17342c941bb90fe2a020dcc9a10c2906ae4f687228347075455141958a0a21520c9c31d030722e45b84173895e28cc2dd416b99aa335c0eb81dc82cb2aa435e86a682c3202456e413d8c5e19d2004caa100122a6c55285ac826b2a743c987650589049e4f684490269009e54f8a5d025e27b4224879f144a19c41ba4009954a002409381e9153e17740938aa707ce1d4c1fa8026824f2a940588aa280132a940048aa301632aa452989751466220c1df406782a23462025c33d038d004604986bd002100ee35b87170c920a82004caa1154a2a6c00485ac802319443cd829480130024553875307ce0fd40134009954200ec0848dc11856137c67d8421014a2a8c553800919660bc42f186171a063a4430c83f1002202c47618aa508963a8c2898e2900962a7c6888203081e2ef468c856f1a760bcc6e585770bb2049c55185131c52370461584df19f610840528aa7001232cc17885e30c2e340c02582030ade344468c8a9f081e18641f88011177a34ec1798dcb0aee17643118e9102ee112420e8a870baa073c0588a9b1542250c55287cd0076162476182a51c26167c3bf82fd02d60c0c7188e1d172a175c39a80670fca0cec16c82630bee2ae452f8479069e07bc0c141279ca208ac2cf8e1280972a8c3dd803a8013384c6e08c2b09be33ec21080a50b9a178c30b8d0301622a8c7618aa7154a112c7518513009639447488127081e04f468882031a3215bc1de8e290456167c1798b851a7600240dc827d02fa14ba09ec5dd1549049e55285dd153d012e55185131c26370461584df19f6108405285cd0bc6185c681803b198602c454d8aa112862a943e685890c063b0c55382a5088e21fc025836306761ea420781270baa3a44714813d1c523a4454d8aa51542012c20785131b8230ac26f8cfb084202942e685e30c2e340c66189430b12279469d8b5f0ade0ef431181610676104c1b1887f054a1e4c32886c114ba25240ca80bd0d2a084416382d3039a110a0b0cd1100ce346416c82f31966372c2cf80530efe0bf40b583031c6238745ca85d70f4a185419582ba827b310409e841310fe1b0452e894904e602f434a8210827b34441018d19037215bc5c283bd1b96167c311877f19660bf40b583031c6238745ca837719aa335c30a86b50d5e0962093c03b15422a6c1b18aa5154621fc3c980b11286162440b816115362a94550803b009602c455388170e460d8c551887f1286162476189e51a76049c52f8a5d08f6019c25782d90279049e2898e291c26370461584df19f6108405285cd0bc6185c5af856f077a188c54d8aa51542012c20787cd128621fc3d4895b06c6340c3c98cc30b12049c68880671a320b6417987d31b96167c3d2848f0c8e1dfc5008cfb18563a4465980530bae0bf438a81aa82c30b940b08a5f08f612bc09e416190fe1e4c4ad858905ca1f4c32387e5140104f657082550cfe14f405e41278d8219e40c940b195422a8c01d879311062a6c4a18aa50f9a28cc1ff858d12ea16245538a53035e23a409383630161049e09383f307e211bc125831b05ca06ec09e87190bee27a446488c30491049e4418a9b12862a943e68a3307fe23a44728a5312ea16243918817091e058416c824b037e048e538879c8163104c494404b953e19441b181a2808b2a8c44181a680772a6c5508aa312862a943e68e13153a3b0c5538dc11856137c67d8421014a048c0b981771a760de474881c5055e012c6eb84e50c3a32cc1de82f10bc62d7c173804507e60fc42958e290a2611543bf82fd007617545508aa312861f345538883146611bc23584c914a617e459089a10a760e3c119896309ee0f5c1be837b100612fc0588a86807705ac1818e311c3a00ec09385dd1a21011655381771d222a8c4a187cd1d86112c7518667116212ac11f83b9080a13dc022832f158a137471485130fca059455187cd12ea220c1bf416588ea08ac52f8e5114021bdc43f8165016d0dfe388816080972a7455381770c32004422483f100962a1c022840506f5071654f85dd1549064e3288aa112861f344ed8b2f126219bc2cc819282470dfc54e8aa3154a384c6218ec3154e144c25d840f13ca34ec7148e910246177468841239b8230ac26f8cfb084202942e685e30c2e2d7c2b783bd0c46340c5508aa51a320bcc6e5859f0efe0bf40b583031c6238745ca8123038912ee5518aa1154a2a7c57b84ba86ff2a9454d8aa11546250c3e68a33099225d41bf41a3953e104c0d144e9939e08ca26ac7a9080d126e5308212891f27b438c425f82c22a8a0d8c961113613a2093ccfb188603e46818d19153a30ac0d882f30abe001412f812709d506c607c8d031856) (q (ReplayFast.packedGroup 6 0x30b46e08e1300a61734194837f06f2080c30e8b5f09ce253c10382f3002e073415f84fe80173a44551801100c6144c0908515106a38a455084e51bae03347288d3b00162a8c5238aa10f9a033409980eb04ea0d4432d839882672a8c550833d158e03347288e911c522a8c28980a30242004401280630bba384c55084e51bae330c2d68c2d06fe34ec6e083790c3a139c4a783290b9a12641f387b91966014c1018b5f040e005c15c82bf08f60a3c4ee8b191352121c13083df00561a745d0400b9a1e002c70985ad185a3704194837906aa18745af84e7129e081c179828500cd048601280630f1a1adc52b831515460b5409e808d012a04842b18132827b2a8c5508011004a0c540318a3911061e3435b89eb013212b42618695064a1e7c5e086ef16c504ce09e84c280c72a8c2898d11106a38a455084e51bae03347288011004a34ec5528e9100c62a8c5528e910a26344441a8e29154213946eb80cd1ca2004469d8e130b5a30b426f85cd0af60fac5af861d09ce253c0998aa515422a8c52383e70146220c075838913d6029c238826d0286152c0a887a682673704103810900ce1b82031cea30212112c6598c43053617042bd83eb16be18740318e130b5a139c616894f00ce18dc370827302660a0a031c7e513d62a941c48aa1148e1f3405188830006294c2388975137e09b4105854b02a2018a103ce91154a375c099877f13121f5c59c8e31007e12cc2c1827307ae0bda0a8c2d70e4614a415340e993d6286c10340cd954a2a8429880cd0cda19ac05e40cd95462a8443f87cd0e5223940758531088e03344958303004a0a741c48413062210bc49380e902a219c43238baf0d4215f44f1872b1569083e159820e86230e2405e430386062a92187c5910bbe2cf2149c2fd05250c0e551887f154224ac3ca8789167e0e2420980cd088e14c43e68a47124e02f421784b1029603a419589c313ae18d42a442079002255c19e8206854b29d404c88bc83f70a643e281fa818f2a7428080c70e1907ee15281fa8373330c2e68697037230b2141c77f050509ee2cf87d70efe2ce44c48e31007e09ea154c2fd1c620a4e31b830305250a76539831a84f70c6443c83bb04f50a4e555827b84e609ea141c989155609ee14a81fb85fe0bda04ec011004a330c6598c41175a170469d809c837f15bc5af85dd0af50596336897c813b344404e4117829e19e4288411195460cac1198587000a045c2e540f39256022e44a8927082100ee13d8af28023022c5538a5d00221c5c35b84d700762a745488aa108e22aa2008c08b14ba38a40128651154e044428a80af19860044554816507922a8c7098513037605f43a98a910f1a3a8c5528e911a1e0a142d7844b148e128c0058c430aba1704157831719662eb45508dc10a5216b430b83bd07fe30b40fd88c901e60c4450081bf13da394454383c082cb0044554808b154e044454e82850f560e8c2ee8aa4802300440458aa70222118c3f78aa502ca1d4c548840480232a74141808b004a00443cd87ef0d7a29743288aa5146a25d43f58a8f02ca08cc28080990eca1a8c3864283811604443f78aa5014e1d4c0b2423592c629a2088c235153a04445538aa108e22aa45488036846b022c0888717004a067c3ad83468223022c55285dd154a022c553817d0f1a029c550811115520f9c0848a9d15222a944f5865114ba1f9440a85af138e15742b1823300c62a8c40187ff09560daa088c08b14aa1af45508aa5014e27ac328878d102a04244e38a9d046a14142a5811084eb2a8c2a288eb096909b65518a470a0a142c220865903e50446552826d015e0e4c5528aa3154e05f4158888314060442136caa115461f34553817d02a6116c495888b0a8a0ecc50182b083f70c3c4b640f3839a2a745c2830f07b9022e5538293153e2a445508aa515460e2454e81d301e6022c2ea81e3047607ca045caa7015e11545508a9f052605f4552802503f62a4454e8aa3077e08a45278753050609d4154829d0f2e277c255843308be2c645528a47153a1b0c04c84630aa6294c262826d0eca022c59584b681e72a9c057845515422a7c149817d06822a9401281fb15222a7455183bf0452293c3a9828304ea0aa414e8391071e0ebc4b18ab3092603cc001848308f103ce5528a4713be11d407984630aa6294c136808a877f2a8c0e98aa5148e2a841c484130b4221fc49583bf07a610bc34a84f501d227b40ad83ca88ab2a9c1498a9f15222a740848aa088432a743c984d285272aa43f7829315490446550865b15461f3451c86df07c614fc401811105ad0b0630282c083bb01ec2e381dc882b158405e44058bba2a7a1f2c95715e90f7654e8c43106a15421ebc2ff08960a520a8c557154504c603d8240813b0274370401b8406054400d87a50261019e6218cb300cd027604e87a512d90f4e1c480bc87832a8455187cd1256291c40083e2877f291c49587cd07b90ef63dc8b1b0c290ece55081c10e5106fe2b781be8757144c5cc409d988203e404e8a9c82cb2aa452b8164837f139c2cf81be87470f9c19c843f07c903964a480e5044906fe3bf81be873f2aac14a437f865210521bec22108290d8e2ac8414865317342ac42af855e1562193c62109220eac2af431b92b21e42183ca9d12c204b2172c069030d053e4ab814e85c3) (ReplayFast.packedGroup 6 0x330c28087b9030218841f78305003232cc55287630eb61d940b1801f1546384c5508dc10b3e15b4714825b12c231040b18cfb06d202942e685e3030218841f7859f0a261dfc54e828d153e34441bb82e11c62042428987531d463a4422589fd052500660068a9d0a0200d41918009002200ec67d800d18820da40528031185a2a74046808f176217342f1842b0f72330c0c0862107de0c1428084c7006a03b46598aa505d2058c6e08e910b42007c2b68aa31c26394459e8e2904b6144c02d894f0efe2a7c688898906ee0b84718803f0b0600dc3a98018806f3a8c2258099006d006601d800d153a140401a805901da20a400c8aa10b3a040c3034059801a2a742808035064500f606b8570807700344b08a9c806b00343c98a9c806300c40068a9d0a06023c046896102fa002413f80af001a2a7433084a480632a9401a803b0062003400480af153a162455184a303e22b1440780590466019c4bc803c80e30ee41584067954607c4562817d00890166551854300b204ec25a404589562a5a018c03b006a002455184a3002209fc0f8817d001a2a742c480af0f2617541f883f300620fcc1f8803b006a2a8c004801104fe07c40be80af042a00342578a3308f20114328864d153e088c3fa896708ca0cac03d80d30476203c21e844c808b0f9c2ea8a9d0b121e4c02282710ce1011652f83e08063203c033821d00da07dc04480590466001454b831f008a280c0a680310352086c09e866480b32a742fd87ad00b20e92033caa3105600ac2878045046612943d6805992c6243c5404045952e0c7c501826e807b2a8c54e858906562b8425a831d0b72113a01dc03500122a8c25181f102fa02bc10a800d153a00ec0068a9d001216240f88aa105de258400c8a9f0b72011419c403b9392191c01d85d507e20fcc01e84af146611e452f83e0807b191c4e48009002209fc0be80af042a003454e87930e22169c501814d02de09bc0d4817b01a206d410e81f703f2022454f83b70eb6067a01dc6471546128c0be80af158a203c40b871912f20f7c0e18115063a2edc33c403580122a8c251800d153a16241a8803500760f9c550894305de258400c8a9f0b72266a01dc34f06a20d34551800d153a00242c4817d015e08543c981f10c8e00ec54e84a30baa078c38c882b13da27a44f1850f150e1c343888601040100ee40b871912ea0db420d8aa1038601d4214842d1286042408a86790ac22bdc46c853d00762c643ad875f08b22acc186842703c2293c19d8190806b0d440048aa30946003454e858902fa02bc3c9832b0ba612bc138840709de078c415850f0e1a16e42e18458801b002455389e5153e2a942ee800d006a07c4185817d017609e41f384f9055a077c22f81d1090e0ebc13440358ea6279454f81f107ce003434480bb09f20ab40be827915422a94400803500b20e841c2872f154600f40f783e502c211b4079405983e202ec27c82ad02fa09e45508aa5001a0e6c1e280f5007a17e42bc8596807b0f9c23b83d1090e1092006c34d069e00340c58aa6805b2a8c55087cd070e24ac29381dd0b1d00361a7803d001a01640e584ab002209fc5518aa1015602ec34680ef1bae13946e08cfb06fa08840508d0f0a2638a4709883500e600b44a18529125630b408580f51ca217340338c4301ba178c15e86170ace187417384e70efe262418c807108ce08246928b85040d01c601e8149002207c4050834f007a003402c81cb15462a840558073017614a41e2868d020a0ab414f879706a215fc21a8653154a01c43ad8693154e1d34216826503a101c60a38251055602843cb8aa304fe06cc285850500e21ffc2d440ab8f9a2a92039c0bb0d1a0aac1a7803d001a01640e581051542028454f879715460d441bd8073007200440f8814704a21a3415580a1153e0ab43cb8aa304fe0b5c3ff80b30d821b2c2b18aa703120e0421b80ab0ec60bd44798ba701c102ae0388505137501ce2c2810f153e1d6c3a187650ba227b45768aa500e6194c055874c821f039c2c2837b069e00340e58aa306a22bb40a48653036606b41638841107e1aac564410593da0f7a077c40100b102ae4328863041a04e438389410ad101ce52d854c80e32a7c11289490ac61ed4551832b0ac6043c40f84af07fe0f3c08840598142016454f403d81422a7c01e80598bba2a9201ec0bb065e00f434682ab01422a7c3cb8aa306a209fc553840105620f9c5018381154a20ac0158aa1071a143c077859b0f4e218402c864502ce05a43ad874c80b32a8c19581a3026201c201ec32f01422a7c55285dd154e0d3c1a6840105620f9c1b68381086e054421680bb007a08ec0508a9f0d1a0ab414f82ab0f2e2a8c1a881f1059a2acc2418785103e28cc36682d500b2158c1968659120e1d9451281430a660e4c08280aa80b3004424181f104fe043c2d9821904ca25ac0ec807300b209aa0a8c3a102a60fea0a1c8e70656231c46484bd032901c6551824f0b1d01ae2ea857480bb01740358071156504f602b8ab6804b00940044133954624ac5528aa10f9a0eb2090c8510762216a075c7c91541018e11f832e806f2aac0fd40178efe0b84154400b9542002c0848a9c80172a94008802500c617741f38aa30a26048428a80cd1c522a842728dd71ca2330c69d8e9100161e9401b82671966)))) (q (q (ReplayFast.packedGroup 6 0x18c02c891d121624640308009004e013455184a3002a2a7c554891300c6016401d8a5d123a242c48c828f02ee0fdc003843b00ce17541f984650dba0934036802313da11243f28535019d008e543856b0482047c54e834b012e008a030c28715422a8c55487e50076297400484a300c2019c05a846480cf2aa40bb83f714ba2b1425583df07c627b43f28649140100ee0bb832f03c6020c57683df0ca600ea031c015153e00240ba81fd0cc501860368547124901660038b46809b013443f8aa2809b01345508411154224ac551404d809a009c554817707ed013655085a30b4a19e400a8a9f14ba05dc05e864f0fca28044dc89ed150e2a8c52e891f121a245425185350ce2039a013c0270b4a168c00a8a9f01321b3423e4027954229d42788aa2802b2a9400a81eb03d213f200acaa502ee018c1fb8015029a1f94552895702ee002455184a300b601842578a41004e198c02481750a1e2a742d08aa105c6148c1ef8a8710c603dc0354015954a2a8c02d805900122a9402681c502ee1f944ab8aa310fe019c55280091546128c43f8059009a05dc3f289570baa0144475801502ee00243318aa1100224ac171818f083900560138af9153a005455088011256036c0c7867106561b44408857280cf1bdc30c88b10956214c2938aa10266143c04b80730cf2198c3ba40638fca2aa427e889505b61b5436b88f11541018655184a310fe05343f2895702ee13745018a8709561b4422485d50b4e2724028832b06ca2004550405b8cd229d416d8ada80b300240128177154a1f944ab828f095e2aec109802700f62a8c11d8663009205d443f84a3147629042878a9d0b42107c550880112560b8c29180db08b20f7c543886301ee0d9c19585d50aea1e2c318893f0ac223c2026caa915760132028c76b15410056257804d095e16844ad8449001201240bb8aa310fe128c01f8aa1038a2a1c4958015065e107439185d515f2119455c80a903ee19c404480c501aa1032026caa914ea004a01fc44902ee053454384dc8027004c5544027804a0a3c5548017132a11940314017955201b41a780a903ee085c1168478802b12bc33f81410ed5004e44a8520801f33ec13e85dd0bad001e0048a751552003c00984650e4627b400a800115422a8c495887f00ea2a94007801314ea2aa423287230c322a8c43f8a7314de009c0f4801714be11d40308006802f29d400780131552119401f8a6f14e61c8c4f68aa10c32009c0f4806715461f3443f892b0002005c34a804d00c22b1422b80fd0255005e55480cd001e004c2328aa11b8210fc7518a6f14e6009c0f4805b002e2aa45378a73004e07a45518aa10f9a21fc4958b35001e004c23287590e9601440808457158a018400340519552009c5518aa10f9a111c21f887f000201645518aa10f9a111c21f887f13da194431f879f165e0144338898513ae0dd4513814a80b30164323864d0db2089436d89cf056e0cac11987dd1505005e714844b15461f342238d3b19f6330c1be83790442144c43f892b1c2627b42508cb3053601340308ac51d22195c22b81b911ca239c2e485e3037e0b645ed8c2d16be139c02984950bae167c00b407592ae2004197828114be2a943e680c300e60fa424c874f153e1e3439e80910c8a05944a484f310420be2039c00f00262aa42328015065e200443f872313da1f941408a5f1402191c05b406795521e241a68aa30f9a111c43f8ac50cae052c0c889d71386219412e405b954621fc475848c80b32a8c43f89ed001e004c2328a010d321a843ee80c90466013451386a900c21c840a5402795462a843e68447087e21fc49589ed001e004c2328001153e2bdc52e878d0ca21a540138a010fba06f403087210cae1eb416f4051818205b44a4403d818a1a6c07d803c807f29d40068aa8807727b45cf40378072149a01ac32b04690036553800d154500c6241849308fe000c23c4023953e29741a482308033205c0b34011953a2584242871d06c100365528011001a07c401a80190076008c018803f158a07c401b8aa50022003401a80190076008c018803f02fa019a01fc5d507ce27ac38c40318032003454e80310ab608cc19582bb154100c600c832b001a2a744b0850d006a0024057803110fe2a8409b87cd05761afc17583a7046500c60068a9d0a1a258401a80190656127435f839704661fb42c38aa080472a744b0850d153e15942ee83e70d121ec40a2868b0465004601d800d153a25845528037003200d40f8834d06a20d3c0c5803f00ea0d445528019001a2a740088a5f09321c6c4f587e5179d0046552800d153a07c400c8037069e0d340c5803f00e60d440068a9d12c200c4004801103e209fc05780050f96288428e88e70112127402c805b00460364122823904360144015832e80e70d4401a817300e501d654f8565144213cc40f84af00e72a744b0850d00ce08cc2428aa080cf2a744b08aa50a1a041450d84a7009e12ac3e180fe80b7145c29984af0911016653284af157616ea01fc35112c217541f389eb0fca1c6411b832b04660aec550403b954a1d6c3ae8037001a27ac21088e705762a8201bc009030a003454f87bb1539006600680090032061454f8a9d03b625840e440198012004467d800d18820da40528031185a2a74046808f176217342f184c70856) (q (ReplayFast.packedGroup 6 0x10dc164869d0cb627dc15182c310b6086c0c6819b0835009e44181e90752119c4d4841b072614a4214842d0742216c5c34013851e2a8c441832f070600ac01d805b01e201ec0d383f880230f9c1fa872313da004c5528a33153a0f9c1fa87930a1a220c39189ed14061a4c50d8027011e00445504013954a2a742868961002625845528a331106025404784c1141a1c6a009c0270026013a013ca9d12c21e4c04c812c80432a740d88020802f2a7458c8a76802b2a8c47384ca8027179c5504007800e2aa453a8aa51552004c28f4007800e2a7400a80170b4202fa00bcaa5154200540038a9d004e156c00b810708261a5428680e8802f001c54e8027002e158434a84131541005e0038a9d004e15840268753000e2a743c9800d0b421da448e8a7314de244c485877309020fc400483f30dba17540668037004e156c373812900a227b459d801700120a3c01b802714be232c55184a30059005e14487e3119201640f485d5051e11742348017132a116411d8297027d0166551800909460a3c01b802c80a3001c54e80270ab600543c985a1006e031c38c8a63046619340758a8f092e297c465823b15460ffc19786be805b0ffc35f802d13522a1a026c015000e2a7400687930b4200dc0138723102e013454e866b0cda1054550404d89021da448589130ac2156c37380c703d22a8c251804d02b619e40ea404d91c20cac52f8b0307fd001e551804d15520024051802700a212bc5528061000e01742b1855d165a016434a80631056273428784b90bba0f9c2da40638d2a19b4554834d0012033401b832f03c62d1c0ff84db08f61c8c25585b50ca601ec2048403011a2f7a02ec009155203341478a9f03d2017400480a310561db4550405d865e078c0f2847a80b705fc01586f3105501660268aa9000e009c2b28563002a1e3400480cd070e008c1a6838b00c22a942518051095e028c04480590ca2143c228827703c606aa02cc03b0226043419781e3168e0474128814908f6045c21a834100b9001e030804d155200240138089014607dc003846510561db455040078012013455480270112028c0fb8aa500a212bc5628ac3066a1c8454f8007009a2aa400481f500c2028c0008b4708a620ac28781050971001e00385630d29001e00a8a9f0f1a01345548061154a128c0068063002a2a7c3c6804d155200240fa8061001a028c326812f000e2a7c3c6812f0b6e01fc03c804d155200342508051154a290400484a3019a00dc486891f0b2a016a003c7691226247400380590e46114c41589ed0a1e261a031c9270ed2242c48e80590e4612ac11d89ed01ce0394198406180a22a945208009094612bc0268aa9019a00340518037004e0224337817f135207dc34884650002001c56183350e422a7c3c689d10bca24f4250890d123e168c493864d0b6e04bc02dc679032e04fc4c986310f061e1c18482cf08b20702028caa5009a2aa402880070012009c04480a300c607dc34880371216247455084a310b60a3c02d8059043a1194030899504a20524391841b09560a0407e8483090e02f403284cf048201bc08d4063801200dc0268aa900a2242c48e8aa109460a3c0518387135217ac0ee82470836078c02dc76d1055014655080631256128c01b80270826019c2098063006e00240268aa9019a128c00680270ea601442df85eb1196232407e805b0d2a0cdc167854f056e0b443c685e50ca21da405e8679123e2c2410889b913162292033c14f12ae27ac3f2852510022df405e885d0d2a084443082330656049445d4063806e00240268aa9094624ac013810700ce24ac364843100c5019e54f806700120134554803709460a3c0f5892b01460ce41c389a90bd60774038406780ce27340288af91196232440b8a010c9a10bc0314067820e053c08b88f513d619e40af82550a0a06642df4063806e009c21d89271246231c028405b8b2a1724296404d9546016c552403790fe2a8a013c02715522254529812a804f00dc52e8026806f00dc28c403b82fe02b44154037806e013400480a3006e2a7c0f4802714be0c0400a83c9139a083c550803b15462be41c389a9065e0d04255872304a207fc55289ed104e194c2518413095e2e9c08a892501be08940ae839c809b04245504037804e297c54f8009153a00dc4e68aa1007626a41978009153a03344e68af90792083c0f48301051e05240ff8827095e2a9433f807b0682086c5d3821f009900de54e8009153e00dc57c817f0056027c3b68aa0806f2a840138a5f1546255c400803713520a941404037804e2a7c0048a9d014607a408288011546255c0048a5f06020a3c52987e5029e0d142dd828110ba2a9447584af070e0d341a7833d0826128c3728255124a00dc0ae819301b100ee00489cd15f22a8c140803b05f5013611388ac807700245508003034229d443f8aa5164228cc28b88e70e4627b401d8315083211b4045403b8012000c53a809913fa25d420986d706e61c8c34a81d509d1009e551887f0255008e2168290802b2a940118015153e009c554804d1226018c01d8059123a242c48c800900d62aa452e87e51546128c033846500da02d2035ca9d050e17b455185fb001216f4554817707ee297425181d7048e019c324841d0baa27b44984061958a19fa011c015153e009c554804d1226) (ReplayFast.packedGroup 6 0x32cc14d83eb0026330c6e081bf1d22384c0038e5100660074004803919f601e46168e2900a6139c4a7802113121dfc2cf807b092a028c0458a1e807337040068d3b06fa0de42b78e911c26394401f806b0b3e38a402f402999660a6c66185cd0d2e17044388c2c802b2a944e589471546144c7098e911c52003469d801500a210fc0148dd7001633ec6e0822106ba2d7c173877f007101461f38722807334ec1ed83790c3a139c17e863700c60a545558049131100560368a9f093207a411e824300a20814104800901460054551848700b21a7416483a1093e2a840718943007226a4038406d87ce1c8a035c59f010d012e50d804b0119019650d81c7026e156c19e405f929e1dfc4c480219d462a94748844b00d5002e005805f00422a9202fcaa30caa14da024c0071ca100fe54f8d1106b500a62058ea2804b191c3f289c90cee029c40a4013801200fc0ba8aa5154200a4012806f065e1334128801315ee0892012c03f0012001c39b8e13001a34ec0128cfb19660a6c0528aa30092310c07c85e316be0b9c55084e51b820ff41bc8dd70c3a05d455287cd014605dc0148e5107220ea4714865b12c61f9428982570efe26242fa805b153e29743768a29013619e40f980890c9e01cc23288b102aa2ea2024caa1007e002400387370211008e00483af004500fe54e8dc1001a34ec0128cfb19660a6c05283fd06f2310407c85e316be15bc0bb8aa109ca001c552844b007e017c751841d08922a8c6eb87bb00c900fe214842d154200940bb8009154a001c54e804901220ea44b1828f19660fdc75180950c320f0c1e383f108ca2d1c0368073154602243e687bb09162a7c35f89f7007e086a04acaa5089637040068d3b19f60a6c05283fd06f2310407c85e316be15bc2728dd7012a019653d8e51001a34ec67d8a9f1a22103c39882f31c521f5c5518e130c7609642898064812b2a743dd8aa280d718dc03540499b82003469d802519f632cc14d80a507fa0de462080f90bc62d7c2b78a9d154200240038e5100922a8c7098e9109ca33ec71487bb0a26139c54f8d11129e103c39882f300cd01ce00480a903ed01ae1cf806280532a84004806b153a001c552844b1d2200a4552823b065e01cc0f1817102ae05642ee8a9e80531cdc5518e1309ca375c0128cfb18860da405283fd001a34ec6e083790c3a001c7288cb3039e03e42f18b5f05ce29ec01483270fae08ac59c894f0756262426c8063052a0044259406b954232cc4018a37185a0bc40068d3b004a33ec659829b014a178c5af8321047602440038e511c5201ac54f8d11081e1cc41798e91003e2a8c709851309ce253c0f6805a812301bc0f1832f09fe08fc54f406b8f762a8a005caa700160022030c06b00c20a82031c06b00c6098a047c92b0c25006e07c801a811b0094172408b84522a82041c3d5154101fe57c800880fb06ec1da8aa8806f00dc004407b813a0022001c1e900062c6203cc5ad1541012e401804a80eb330c0c0813480d701ac17b407383ea0cba037c35106e101ae1ca800305fd005e001801680cf000c1034065800609ea031c00304e50186001829880bb000c321405b800601f202cc00307a1014600186d2809b000c561404580060a0201ac00308f500ae0018474804325d4554401580060ce2009c3f3047d000e0018aa6802338a42898b248007004454f80030bba2a92001caa300122a8400183f5154a2a8400480071546000c009872313da004454f84a31466220c01083150bba028c57b8a9f05aa27b43c686cd0d2a289419e80150a0a1e9c19f864b05ad005652b80350e79004e0088a9f0f1a1b3452b87530e46049c4f6865115ee06da008caa100222a74009810880230044551800900062a82008c01114a62a944ba881716d6004c004800b00220c545518aa512ea026440b83430e3200542858505044a0dcc2768232802b2a84004828f03d2028c5528aa3094628cc441800712ea152c2e782cb0a5212ac42d849a80272a945518009094628cc4418007002225d400983c9151a1cdc4e685cf15420ec4299851b13fe11bc239834f065e2c8400a807b0dca23cc40b811907b21c64536823304960d7c06a833308860b7437786e90b55004e54e801114a62a8c5528975013200ac12883f303fe08fc329896f00261e4c40b8719022a26f44da89c3138a1f8c56d8373044a29b427682c1084624da015c009051e2a745528aa3094628cc441801112ea026402689ff08de26a419786dd008a00ec015850f0f26205c38687190c12069409080e0809b07a454e80110012001c5298aa51546128c519888312ea02641d48b0707860f1c3e7805b07620ebc550801510b6000c028805d009a009408c83d900b229b439187930fc604a4481404d851e086c02689f680bb2a8c004800311062a944ba87fb03aa1c8a02dc009000e2a74583844d00020fc455188830022294c54e87cf154a25d404c805b0ff60754391405b94a625d430c8059811e2a743c988170a02013c1624051953a053453085db0a820ad43c986930589013621c8722806f0d3c0f3402d819a0022008c7530021009e4e6832e8027294c4f481228023002400980a300222a8a009caa3002200240058aa3000e00245508aa50f9a28cc14789dd079a220c0f4849907ce009c1e2801308fe0c2c24387230722))) (q (q (ReplayFast.packedGroup 5 0xa40048007154204244f58a9d00fe0ea4065803a80372a8400b83f308c2078c037802903d200241f886dd0baa2a8c002883b003601040178013154a2a8c004802d01162734025401b8016042454e80b9005d005e55185131c2638a40068d3b002e375c005801319f608845508dc10212310c2e085e316be0b9c3bf804900232a8c2898e131c52003469d8cfb00260df41bc84e50c3a139c62185c100122a7441a802913120c6402d806f0036004459c87d700ea00fc6168aa515461b0452e878d13d606742ee80250d2a18ac3cf825e80372a9422583bb00c60a5474884b2802f0f7c00d8007001200a40218005048a000c0108a9d0792028c22284390e6e2a3452783af1566005c08d808505160a8c02382c3045e0cbc02b80550afd00860f4802880370f7c224844513da100420d8aa30a26384c714800d1a76013c010804f0035008667d837d04422a946598007085a128c14d8aa11b820de401a803d00de00e45af835d0bc62974010403d80120c4c1d440398ade00e201ac29b000e00a4001840f1986003469d800905e600f46618005001a34ec52f8a5d008a00d401f806f095e1a5c1ac81b8807b00f40378737075231041e185c1175a05ac310403d85362a8c2518007198600140068d3b004200fc2b2865105da206450082530fc60c9c4a48bad00a63104616802704a2060a010ccc31546173434b8c2d0f721e944a184d4803700b47288aa107be11240068793198627b425584011546144c7098e291a7600245528079148e1f346598c2d06ae13741bf832900a605346e083790036028c1e48027011e01f42bf80830ca600f200dccb31d22310400d8b5f0ade139c4a7802113121dfc2cf807b0d6e1bac1a3404f83d200a201cc59f00d61dfc019c04913120c6401040299546004c54f8aa100b22a92002c0051549009e00480270e6d00661c48a9d0f2600744d68507002a0064589401d8712061a00aca9d0f26205c06340059c262a8c00e89cb0026001c7288033128e00140068d3b15423704014836306f201442bd8b5f0ade00543a9801300a2003469d801d005215ec5af8038802b375c00582e714f633ec124803f0fae2ce41d589890632067402780151d460b4c31b829500c1013e4f58a9d12c21e4c2868069135a013c183404b93d62a744b0850d009e012a028c01d002600a42ee805f00da01443f2800d1a7637040098cc306c60de42ac85e316be15bc1f38aa11c262a8c0038e510066251c0028dd705ce042453d8249188607a471482bf1d22105c4a7861500ce16c4193406d99f60144005405f80262a8c550805993d62bdc1b740518ea6177201cc00d1a76) (ReplayFast.packedGroup 4 0x297c552817f02f201740018023153a31041e183c7000a34ec0128077110a15840078cfb154a001c00d80090e6e31042e083a907860f1c0068d3b0d960072007c3530326003c2aa801e804b001c00d800d0012005c4d48737153a205c337801900020ea44b18029009a12bc0f48aa3002a33ec552817f02f201740018023188217041e183c71a760894176801c8043003c00fcc2d00e9007601f800e802b2a9454e8793071226b400a86e30de21dca00cc0170012001c5518029135219bc00d8737153a205c0bf83ed00562a84348824d00ca01a416b4015954a005454e838915421f340e9818700321374283815b01262b1c411880d0d8d003e0068d3b19f6006c66182210b82178c5af83211546144c7098e29003e139c659816b00662eb43bf800f061d006e0bb80178026006c01481e9002e2a941f9800907e21b741f38aa30a26384c714800d1a76330c6598007004600840138a4f154237041d48a9d188200c44b183c70b820abc5d6816b06c6080c1bc8b5f004a00b42b284a9003a33ec1938038805b2a8c709801707ce006c01083f300520fc400480071542370401383a9188217046598cc3175a07a401880230dba293c1e3816b001a34ec1b18379055e080c5af85131c52125401c40258a2638a40068d3b0fc6291424a80388043)) (q (ReplayFast.packedGroup 3 0x4c1108aa10212310c2e085e316be0b9c3bf8dd71b820042000c0070036005c3378009135205fc39b8a9d0f2600042ea8465049a2a8c55089eb00d20b5c04089ad105d0006550800d002e19bc003801b001226a439b83a912c6205c014804d095e006400081e9154600540228a5f154a05fc0bc805d0006008c54e879318820f0c1e380051a76003c32684d112f214040d789310aaa00742c48020803b005c4d48029154a001c0f4817f02f20174011801b001a002439b8a9d0f2631041d483c3078e34ec27d8020801f003400b866f000e006c00489a90e6e0ea44b18817005201342578019000207a45518015008a) (ReplayFast.packedGroup 1 0x2a8c55280b1154e00a400b80011542000c1f88109153a00dc34840038006001c728400380022a8c2898e290016384c0068d3b19f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000808000080090000000000004000010085014000020200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000808000080090000000000004000010085014000020200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000808000080090000000000004000010085014000020200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 74, 76, 84, 86, 91, 100, 122, 172, 175, 187, 207, 215, 231, 234] 0x48000808000080090000000000004000010085014000020200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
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
    exact (j15.mp hpred)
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
    exact (j14.mp hpred)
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
    exact (j13.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

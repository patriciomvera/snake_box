import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b7)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1a21c42884d) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ae34c4b857)) (.fork (leaf 0x104a07) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c632c61883)) (.fork (leaf 0xee1bc33847) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e634c59873)) (.fork (leaf 0x10f19b) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822e45b8b5)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239464869)) (.fork (leaf 0x16224447889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be33c6584f)) (.fork (leaf 0x1021c437851) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x16a2cc52835)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19623c45883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfe17c2b84f) (leaf 0x122894))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16e2644b893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ea1d439835) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62b45588b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x16e2d459893)) (.fork (leaf 0xbe1642b847) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23746a8cd)) (.fork (leaf 0x12622c41803) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4d81f) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1722d44c839)) (.fork (leaf 0xba1542681d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d638c658ab)) (.fork (leaf 0x1a626c49883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61cc31833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xba1540e815)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x16e2cc53897)) (.fork (leaf 0xf21642a849) (leaf 0xb8569236))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d2394718c5)) (.fork (leaf 0x13e2444788b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1ac3384f) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613425843) (leaf 0x4f01e)) (.fork (leaf 0x14227c48821) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1c61ac33863) (leaf 0x124898))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1101ef)) (.fork (leaf 0x1722644b889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2c45682d) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1622bc56831)) (.fork (leaf 0x1aa15422815) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc3d877) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xfa1742d84d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3ac6586b)) (.fork (leaf 0x12e25449883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de33c4784f)) (.fork (leaf 0xf61d439863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x10f1a5) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea2f45a835)) (.fork (leaf 0x1b21842c857) (leaf 0xb4561234))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1d6394718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba344668cb)) (.fork (leaf 0x1da1b42682d) (leaf 0x12a824))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1822844f89d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1021842e851) (leaf 0x123896))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b2354698c5)) (.fork (leaf 0xee1cc33857) (leaf 0x106605262))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1762dc598a3)) (.fork (leaf 0x1ae17c2b817) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19224444809) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13e26c4781f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xbe16c2b84f) (leaf 0x121812))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a25449815) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e234467891)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x130830))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee2dc53837)) (.fork (leaf 0xf617c2d84b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e27c4780f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1a233c6588f)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x72064)) (.fork (leaf 0x15629451883) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xde1a433863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e2744d893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x20238440861)) (.fork (leaf 0x1de2c45788f) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bf)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1aa1642a845) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021f43d83d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1aa334628c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2744d81d) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21742d81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1de3b4758ab)) (.fork (leaf 0x16228448889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de37c678c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12222408809)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2e45a835)) (.fork (leaf 0xb215c2a819) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x202384688a1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d633c658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f4768bd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e635469893)) (.fork (leaf 0xf21dc39857) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1ae1642b847) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3546689d)) (.fork (leaf 0x18624c41803) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1111c7)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x109145) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2844f81f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17e2ec598ab)) (.fork (leaf 0xc217c2d857) (leaf 0xca58d240))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2644a893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722a453889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xf617c2e85b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1da394628a5)) (.fork (leaf 0x19e27c4788b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1ac2782f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x6604c)) (.fork (leaf 0x1c22844e891) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe61ac31843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b22644a889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e434859) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1da2b45282d) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3603c0600b115c2b054030)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3785f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ca35462845)) (.fork (leaf 0xf21a433849) (leaf 0x12789e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13625c49883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61d439833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1b21e42c857) (leaf 0xb6565234))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da3446688d)) (.fork (leaf 0xe21bc3384f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5)) (.fork (leaf 0x1c22844f899) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de3ac678af)) (.fork (leaf 0x110197) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x20230440841)) (.fork (leaf 0x1121ab) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 88 [87, 86, 84, 96, 120, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c237c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ec35863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x112a23)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xbe16c2781f) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234466891)) (.fork (leaf 0xf21d439835) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1422741081d)) (.fork (leaf 0x1762b4558a3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23a4728a9)) (.fork (leaf 0x11018f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be3446784f)) (.fork (leaf 0x108a0f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x2402803004003004)) (.fork (leaf 0x1c629c51883) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a631461883)) (.fork (leaf 0xde1a433827) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1762744d88b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ee3646b857)) (.fork (leaf 0xf61cc3585b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e440879)) (.fork (leaf 0x15e29c4782f) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2bb)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xea1642a845) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021f43d86d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13a26c4681d) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1722dc5a899)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x14224446889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c434851) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xb215c2a849) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x116a2b)) (.fork (leaf 0x19626c45883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21b43582d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10ea1b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d42a835) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1762d4598a3)) (.fork (leaf 0xbe1642b817) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746689d)) (.fork (leaf 0x18622c41803) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ae31c61847)) (.fork (leaf 0xf61b435863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e2844f897) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1ba1742a81d) (leaf 0x120890))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d638c5586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61ec39833) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xea1541a815)) (.fork (leaf 0x1131a7) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x16e2cc4b837)) (.fork (leaf 0xf21642a819) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1d2394628a5)) (.fork (leaf 0x19e27c4888f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1de1bc35867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x5b036)) (.fork (leaf 0x1c22844f821) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe619c31823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1131ef)) (.fork (leaf 0x1422644a889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e43a859) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc214427849) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622bc48831)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3d85f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21a433829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2744a81d) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f22e45b899)) (.fork (leaf 0x1ba1742d84d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16625449883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1161a5) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1722dc598a7)) (.fork (leaf 0x1b21642b849) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3346584d)) (.fork (leaf 0x10716d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4e821) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17a2d45689d)) (.fork (leaf 0x1021842c821) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1aa34c62855)) (.fork (leaf 0x1ee1dc39867) (leaf 0x107607262))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1722d41c835)) (.fork (leaf 0x1d62ec5582b) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1151dd)) (.fork (leaf 0x19226444809) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1d232462889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xbe16c2b81f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16a2744c895) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233c48851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xf617c2d81b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2102202402803004)) (.fork (leaf 0x15629c51883) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x18e31461883)) (.fork (leaf 0xd219c31847) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x17627c4e89b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be3646b857)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc214426849) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xea15422815) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021f43a83d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744681d) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742d855) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1a22c448889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de33c6384f)) (.fork (leaf 0xee1d439863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x15222414809)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2d452835)) (.fork (leaf 0xc21642b849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2744688b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d633c6584b)) (.fork (leaf 0xe21b42682d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4e899) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842f851) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3946686d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc39867) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e62d4598a3)) (.fork (leaf 0xbe15c23817) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13224444809) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b232463889)) (.fork (leaf 0x1d61b43582b) (leaf 0x128820))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1be27c4d897) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17e2ec5589b)) (.fork (leaf 0xc217c2d81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c234467891)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xee15c1b817)) (.fork (leaf 0x1622a452889) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xba16c2581b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1be344678cb)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x6a054)) (.fork (leaf 0x1c22844e821) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x12581a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b22844c889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021e42c839) (leaf 0x133836))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1b23542c855)) (.fork (leaf 0x1da2f45682d) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23646a859)) (.fork (leaf 0x2022043c871) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d21e434867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4d897) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc21742681d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a625c49883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61dc39863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xde13c1780f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee2e45b897)) (.fork (leaf 0xc21642a849) (leaf 0x11b806))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e63ac71863)) (.fork (leaf 0x10f18d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc2782f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7)) (.fork (leaf 0x1822844f891) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd619c31843) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de33c5786f)) (.fork (leaf 0x13225c4a889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1b235462895)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbe15c27847)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e62ec598a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be35c6789f)) (.fork (leaf 0x13623c45883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17e27c4781f) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2d81f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2744a815) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e234466891)) (.fork (leaf 0xfa1d439835) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x7a0d416825)) (.fork (leaf 0x1762b45588b) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23a4728a9)) (.fork (leaf 0x12223c46889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3446784f)) (.fork (leaf 0x1021c43786d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa213425845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c62cc51883) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1c631c61883)) (.fork (leaf 0xde19c31827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4d88b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee35c698c7)) (.fork (leaf 0x102a03) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2fc5788f) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b9)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1a214426811) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1be35c63857)) (.fork (leaf 0x1021f43d875) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c634c61883)) (.fork (leaf 0xde19c23827) (leaf 0x12689c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d239454869)) (.fork (leaf 0x1a224447889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de33c6588f)) (.fork (leaf 0x1021c436869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xda13425845) (leaf 0x12620c09803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea2d459835)) (.fork (leaf 0xc21642b855) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15626c45883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19e3346584b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x129822))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822f45d89d)) (.fork (leaf 0xbe15c2781f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae2644b893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d42a835) (leaf 0x103e00260))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xde19c17827)) (.fork (leaf 0x1762bc558a3) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xee17c2c857) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23746a89d)) (.fork (leaf 0x14622c41803) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x19e31c61847)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x102145) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xfa1742a81d) (leaf 0x120810))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a62cc49883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61ec39863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13a2540e815)) (.fork (leaf 0x10d1a7) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x16e2cc53837)) (.fork (leaf 0x1b21642a849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1da3a4728a5)) (.fork (leaf 0x15e27c4888f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xde1ac3382f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x5702e)) (.fork (leaf 0x1822844f821) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619c31843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1121ef)) (.fork (leaf 0x1b22644b889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021e43a869) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xa213c2684b)) (.fork (leaf 0x17a2b45288d) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1622bc54831)) (.fork (leaf 0x1aa1d42a815) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21a433849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13a2544681d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1722dc54839)) (.fork (leaf 0xba16c2681d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13625449883) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61d439833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xda17426845) (leaf 0xba1340e80d)) (.fork (leaf 0x1111a5) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21642b849) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1d639471863)) (.fork (leaf 0x19a2b44888d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19a32c6284d)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc778df)) (.fork (leaf 0x1c22844f89d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1021842c851) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23bc758af)) (.fork (leaf 0x16e27c4b817) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba35469855)) (.fork (leaf 0xee1cc33837) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1762dc59893)) (.fork (leaf 0x1ae15c23817) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x15226444809) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b232462889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2d857) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa25449815) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e234467851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1308b0))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xbe16c2581b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2bc4780f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de344678c7)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x79072)) (.fork (leaf 0x16629451883) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x2023045e8a1)) (.fork (leaf 0xee1a433863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13e2744d88b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c69857)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xde1ac33863)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x63e)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1aa1d42c855) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021f43a86d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ca334628c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422744a81d) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822e45b8a9)) (.fork (leaf 0xba16c2a84d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3b47586b)) (.fork (leaf 0x1a228448889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de33c6388f)) (.fork (leaf 0xf61dc3a873) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2d452895)) (.fork (leaf 0x1b21642b855) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2444688b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d633c6588b)) (.fork (leaf 0x1da1b43584d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x10aa13) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21dc39837) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1622b41882d)) (.fork (leaf 0x1762bc5582b) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(finish h)⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1762d459833)) (.fork (leaf 0x1ae1642b817) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3546685d)) (.fork (leaf 0x18628c41803) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1a232463889)) (.fork (leaf 0x1d61b43584b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x10c145) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17e2ec5989b)) (.fork (leaf 0xc217c2d84f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2744a893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c64851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22a453889) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2dc53837)) (.fork (leaf 0xf61742d84b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x6704e)) (.fork (leaf 0x1822844e821) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe61ac31823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1722844c889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e434839) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2b44682d) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x10e1b1)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f23646a899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e324638c3)) (.fork (leaf 0xf21a433829) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21742a81d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac658ab)) (.fork (leaf 0x16625c49883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61dc39833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1b21642b819) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10e18d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a23344684d)) (.fork (leaf 0xe21bc3382f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x85)) (.fork (leaf 0x14227c4c821) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac33863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3ac5786f)) (.fork (leaf 0x114197) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xee19c2b837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba15426845)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(bitC h 23 1 0 (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e62dc59893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13623445883) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1141f7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1be17c2d84f) (leaf 0xced96242))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c234466851)) (.fork (leaf 0xfa1d439855) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23a472869)) (.fork (leaf 0x11318f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3446788f)) (.fork (leaf 0x10a16f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x10114b) (leaf 0x640a813024043084)) (.fork (leaf 0x1c62ac51883) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a631c61883)) (.fork (leaf 0xde19c31847) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17627c4d893) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1be35c69857)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2bc5382f) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2bd)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xb215422815) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021f43d85d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ca324628c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17a2744d81d) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc21742d84d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1101e9)) (.fork (leaf 0x1a224446889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021c434831) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xf21642b855) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023846e8a1)) (.fork (leaf 0x1962ac45883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x110a1f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc39867) (leaf 0x131832))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x620bc1682b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1762d459893)) (.fork (leaf 0x1ae17c2c857) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x14624c41803) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1d61b435863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x107145) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17a2ec5589b)) (.fork (leaf 0xfa1742681d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d632c5586b)) (.fork (leaf 0x16a2644a893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61cc31833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622a453889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ee2dc59837)) (.fork (leaf 0xbe1742d84b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15e27c4788b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x5d03a)) (.fork (leaf 0x1c22844e899) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1c61cc33863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x114a27)) (.fork (leaf 0x1722644a889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e43a839) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe214427849) (leaf 0xbe16c2784b)) (.fork (leaf 0x17a2b45282d) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1622b448831)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23646a859)) (.fork (leaf 0x1021fc3d83f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca33462845)) (.fork (leaf 0x1d21c434867) (leaf 0x12781e))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17a2744681d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1722dc4c839)) (.fork (leaf 0xfa1742d81d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1a625449883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61d439863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xda1341680d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1722dc59897)) (.fork (leaf 0xf21642b819) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e6394718a3)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a23346288d)) (.fork (leaf 0xe21bc35867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844f899) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x10218428821) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea35469855)) (.fork (leaf 0xee1cc2b837) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1722dc1c837)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1762dc59833)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1922a444809) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b234464889)) (.fork (leaf 0xf61ac3182b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x13e25c4781f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe17c2d84f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2744c895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233464851)) (.fork (leaf 0xf21d439855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xf616c2581b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de37c688cf)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x610a212422843084)) (.fork (leaf 0x16629c51883) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x19631461883)) (.fork (leaf 0xde1a433847) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1762744d893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023c440871)) (.fork (leaf 0x17e2bc5382f) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1622bc56891)) (.fork (leaf 0x1aa1d42a845) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17a2844e81d) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822e45b839)) (.fork (leaf 0xba16c2a81d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3ac658ab)) (.fork (leaf 0x340580a012223846010) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x19222424809)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2d44a835)) (.fork (leaf 0xc21642b819) (leaf 0x11a804))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a2334658c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x14227c4e891) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1021842f821) (leaf 0x123816))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1dc39857) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62bc5582b) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e62d459893)) (.fork (leaf 0x1ae17c2b847) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746689d)) (.fork (leaf 0x15224444809) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1d232463889)) (.fork (leaf 0x1d61bc35863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1762cc5589b)) (.fork (leaf 0xc217c2b84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c234467851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22a452889) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf61742d81b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15e27c4780f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de344678cb)) (.fork (leaf 0xde19c2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x6d05a)) (.fork (leaf 0x14e29451883) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x10a163) (leaf 0x12589a))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b23544c859)) (.fork (leaf 0x20220438841) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4d88f) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1722d454839)) (.fork (leaf 0xfa1742a84d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16626c49883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61dc39833) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7a0d40e815)) (.fork (leaf 0x16e2bc53827) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17e2dc59837)) (.fork (leaf 0xc21642a819) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x11518d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1bc35867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb613425843) (leaf 0x87)) (.fork (leaf 0x1c22844f891) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1822fc5b89f)) (.fork (leaf 0xd619c31823) (leaf 0x124818))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1422644b889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xde19c27847)) (.fork (leaf 0x1da2b45582d) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e62ec59893)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be35c6785f)) (.fork (leaf 0x15623c45883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1be17c2d81f) (leaf 0x122814))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13e2644b893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a233448851)) (.fork (leaf 0xea1cc2a835) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23a472869)) (.fork (leaf 0x14224447889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1a233c4784f)) (.fork (leaf 0x1021c437869) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a632c61883)) (.fork (leaf 0xce18c23827) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e638c59873)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ee35c69857)) (.fork (leaf 0x10317b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdc62858be10a190da656c893f15590d9e41a8b7286cb0a042f743638b5a2dca1b0c25b06ae247c4cd435f96c606542b1821886bb2d94598887486b7065428243598892111412c421d843a2d8a1abc9a5133e096a1aacb690ca626944b243538ba616a21a8ca0d1422096a1a7cb650ba602d414b434d8ba6175443d434b829a053c12c434997aa214a1a3c9c1138a09221a2c09702190d0e7fd900a856f0adc7344339856e399a197c2b71cc90cb615b8e62850f0a1c6bd4327850e35e2190c2871aed0c7e1438d74863b0a1c6b94199833235b218dc1991ad50c660cc8d68862f06646b3431583323592147c28f1a9d0c461478d4c861b0a3c6a5430b851e3522184c28f1a8d0c1e0058d3e860b0b2467443018592339a17fc2c919c90bf61648ce285f7049c66342bf857e32da17cc2bf19690b061608ca885ab0b04653429599320b5414a8c8a85ef0b5464342e996b61e3a170cb590641018e5ae8062859f2dbc25a8478858b1d743af8b7e80d701ac10b414382862d8215bce5d0002397a10cc21916c50ace5b0813f00560512157c09701190a4e52c8a5b049102fe36980bf16c90a3e6a182691a8906666b08d63032f065c3cf819916c9065e0cb8b62851335445df8d52850f35bc1368d70825b34bc6968bb91a05046e68b811b1a31002e0058d291a2e3464143800b05620b24694812d19b233a467d800b0592049c694812d1a56343c6888d0319ee339c1708cd6850f33b45db8cee825b346468b8ccf17563342005c2e9025a0b2467582b119ba0b1466682bf197a0a3c1448293055e0acc143800b2012401c626400b8016316a143c28718d10ace1598c72855f0abc640429385263242144c28919410a3e15b8cae825b0b241588127057e0b0467f8d0119da33bc6748cd919b6333c6688cc9196e32a40968295051e32246458c8518f204a463b412d9932324c64a812d059d0ba616482b1024e344c68a8d0305ae33ec6748cdb05c3331c65f8ba319810b5e6818ced176633ba16ac2d518ea098c63b42d5851e31e2167c72b16c10b2666f826b19c10ac609382c51995049e16482cf05620a541478c9b193a32546448c8b190a31e40938c76859f0b0465542c9857e32e2162c2c505820adc65642c5857e32ea160cca30006329215fccb104ce32ca15bc2890562327a144c2930512323a149c2af052631fa157c2b3055e31c2159c2b3056e401c8028c4a856f002c62c42b3850e319a158c289052a3232144c293051231f2149c2af052631ba157c2af056240148018c488563002c62b42af850e319214ac289051e31ea144c293051231b2149c293052a400c8008c46852b002c62a4293850e318a147c28918d60a3c1498fff1ffa310a149c00b18a10a3e1438c5e85130a2414790011ffe3112147c00b18a50a26630828796ba3172005cb59189d00260048bfd00150a160048bfb00150a060048bf9001509ce0048bf7001509be0048bf10015001e0048bd9001500160028b8f000d09b60028b8d000d09ae0028b8b000d000e0028b89000d00060008b87000509a60008b850005099e0008b830005098e0008b810005096e5af8b5b16f509665ae8b5916f109265ad8b5f16ed085e5ac8b5d16e908560058b570011084e5a9800a84232d3c005420f9696002a105cb43001508265a0800a840f2cf4005420395d2002a0fdca47001507de49d800683eb24e400341e3926a001a0efc931000d0756497800683a7240c00141d19202000a0e6c8ff0005072e47e8002839323ec00141c591ea000a0d8c8f3001506be3d98006835b1ec400341ab8f5e001a0d4c7ad000d069e3d58006834b1ea400341a38ef6000a0d0c7750005067e3b78002833b1bb4003419b8dd6001a0bfc6e7000d05e6371800682ef1b8400341758dbe001a0b9c6a1000505c634e800282df1a2c003416d8d0e001a0b5c685000d058e341800682b319fc003413b8cfa001a099c645000504c63218002825f18fc001412b8c7a000a094c63b0005049e31c8002824b001c31b80048247001c31a80048243001c3198004823f001c3188004823b001c31780048213000c3158000820f000c314800081ef000c313800081eb000c312800081e7000c311800081e3000c310800081df184c00440ed8c160022075c6050011034e2f6800881a317ac00440cf8bd20022066c5e50011032e2f180088193160c00440c786aa0012062c34f0009030e1a6800481830d2c00240a786920012052c3470009024e1a1800481230c34000408b86160002044c3090001021e1838000810b0c14000408385f20022040c2f7001101f60d8800480f706bc0024079835a001203bc1ab000901d60d4800480e7069c0024071834a0012037c1a3000901b60bc800080d705dc000406782ea0002032c173000101860b8800080bf034c002405d81a2001202ac0cf0009013e0668004809703240024047818e0012021c0c5000901060618004807f0304002403b8102000201cc079000900c603a8004805f01cc002402d80de0012015c06d000900a60358004804f00c4000402580560002011c029000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x16a62d48b728b6716cc5b945eb90fa2d922f4c87b16c9179e43b8b648bcb000448245e394de2dc2142c2850c1d120e2418b6e8bc312045b745df88fe2dba2eac8b716cd17364598b668b9709ac377430f80020c3a137c26f1495170e4b48b6882f709a40bd44d984de13622e0c267011900ce1318032843f087c5b141b384da06ca10dc21b16c501fe001807e8b7b09a43bf429b85362d9214ec29d16c90a6614c8b648607001c181429f853e2d922d8ca7116e116be5398b708b5729d45b8459192c22da22c6c2851699162e4b28b688b132c245b9458780122d522c2cb0316e5160e45c8b668b0329ac5b8457f96162dca2becb0716e515ee5828b72828305045b0413f827e2d822bbc5ab16e515d63a28b608ae3099c352456b8e922d822b4c73f16c115963a38b608abf1d045b0454b91762d9a28cc74316c1144e45a8b66861b22c45b342ff8012186a160c5130a322df206ec30d01ba34dc69c8d2f1a5a04b40aa8d171a3a341c1608ced19de038e0718b6e81bb0bfc68b855f0a9603741608d0919e20bf425784cd05f20b5427582f719062e54642455f85fe345c2a58d031a0e0b0406ecced01ba33ba2aecb671166307c45b40e78bb6065414340e581ce039410b455996c20b94029813e8aaf36c44088db28aa30d6420f437d86fa2dc20a2c14516c1153e5588c35155113ae2758c9685ff0bfc69044d189a23f3a2a6c4d11f99152e17f8d22899b133466144af895e334a2a4cb6501760b9414b453d92c62da229bce031112381229acf1314263c52292c2b304b1148e40a823b04b6144600282588a13390c16b8e408a0738447098e031c0a37dc5eb8dee8a033b4c4d38ed489ff02f405c84fd90ea2d9223ccb6f08f22ec424144fb821a2ebc08544f991ce22c2279c33f0a1d12ee0ca850c80b7016c3388b60893f2b0424943a386ae127c12d422184422d8a1aec6b10d56123c086435395b20fec554430786a62dca180c5db052d0bee5b286d106b90bb63dd87c104910b5e5b382d705da23a45b142d791da2d82164c4b909762d84158c6d10e7d0a3e1d18b7285131f443e98248850f15bc21b419984c619220a4c7cd0f8a0922093cb69127e2afc4b4411b96c2050c5d4814882332afc529847281d3111c2218b7c80170a24279828703320afc6af828f06020bec005812705620b2469f8d2d1a8233b416b811919da34b40748cbe8233331c66d811b19de33b46978d2d199e334408c871d16c1046e6748cd719ce33f4687811b1a490bee17d8cf7060e04b46854301860e04b41808d0f1a4e002c6a044f3898a3622144cd9b1b3213cc1448d8a89e70afc6ad831b064e0c462628d86857f0c4427982ff1a4e0afc1808d1089e734f417f8d211a2e346469d8d2f177634b217fc2bf1a1a342c16b82c1852a33ca15fc29505f633e214ac2ff09e613e415f82c109d60a5227cc4cd198913ce2578cd489d713ac5b08c930ce23252275cc9300b63252274ce4f000e3942270ce8b000a3a3226bce9916d2250c74d44d589aa2d847a084c91e7d135679f8a431e81134e5b48b711f422b347cf44d196e23f2c2088fc8899f3fac1428fec860b3fcc0048ff486030bec67e8305095e0ac466c42fb8602133c26682fa899f12bc66b44cd997e028c66044c59afa2d9c3ea8d7e898339fc1a08e7c852f0a5c5b244bd8316089c11044b796c608ac026821c895f333c05e8cd0894f3b3476f8ee11da63b547638beb1d7912865b98b1710462c2224fc90f12d112765138a2116fd1256442888306ad124e5588c371555124635a8852891724fc55f8aae833b3e0c28b8f8482f32d840bc819d0e810f8e5b188ef0f3a0f8a037cb6500de121e059825888fb2dcc5818c3b16110a861508b6488e72aac6108ab288c710445b844598b5e2dca228c435014a10ea21bc33f0a0910a65278a510491104e49f8b6888232c642e08b72881b2d843a18175080f1d3c12d4405847e090410b427d974a09f2201c1b90803060c11381ec87ff0a9c0c1827e87fb090404643fb9292252c12443f981b62d8202dc67300b62d8a1fbc4eb09d2085a1fac5450a8e2df21f9ca4316c105d65b0874302ea1cfa1f8ca6d16e101be14b829d00de0fb6154825887d3028408643e7957e251455543e584f22e7c13e43e3900a2d8a1f0c50f178614221efc76b0eda2dfa1ebcb67119a0f5a1eecb6711c620d445b43db919a22ca1ebcb670f6a1bd447388b487ab2f0410f43d3912a2dfa1e8c94512c10f3e6db8dcc879b380c1568e0487971b1443d43c3980a1d220a3c14716c10e3e594838e87832d8c1118bc304390eee1c1896287731e143bf42739f6609cc7da41f782f207da1dbcf1308963c521dac14916c102fe5948b2f070502f605e80bf16c10ece7778efe87633d2c1378f4c87572b6455a43a59faa0e921d4c4db0b510e9e43f8b64872b0e547ef43a5872a3f721d1c5b317a216a21d0c91716e10e7e37886a4873b11ec5b7439b8b7e090c2d743998b7e16ba1cbcb6912c230cc4af43959fb20a047ed4393958a24fc3df8aac872320fc41e8248871327341c4438f965e2dfa1c6c83b107209221c5c17304910e264e582488447088c5b1438796ca21fc6148876870b11e45b743839342268c5bf438188fa2dba0fbc1f704b50dfe4ca8c3313250df648a8b1514d90dce5b387bf1171) (ReplayFast.packedGroup 6 0x5be0b1816f0abd1d9e02283968ecb24844858a4f0bc91d8e442825a8ebf0e0c2c5475d96de177c5f3839c8e9f37846fb47498a7a30ac2c547478d5e15c23a2c8850bd11d0e44286c90bd11d065b08a3d16c21b44336856883570fc40d585aa8c97192c0cc473f835e069c2f5473b96d22afc39cc91502db16440b685c28d8f2d843a686c70ae91cd62df85768e531b342b8472796ca176c0ca85488e4b0a2c14682188e43037c07082168e3f2b4455b8ab2853b0a6c5e0829c8e2b037c07086888e27093c126867a8e171e2c54185808e0f17442ee85848e07141421a8197017a0e1a380c341140e10d237fcad115722aca378c03d02ca043a33bc357112219da377c16902ce2df2376c7cb06191bae5b985d707351ba612582470cf51b9e32681988dcb1a04202821700ca09da371cb65054e062415046e18f8e1f0c12446df817a02ec2b446dd8f7a1ee412446db8c9e066236cc03707d11b5e52e84e716e51b5652685d1051d1b4e0c0819102f51a0606f86808d8706040da817a8d7b1f2456c8aa88d6f2d9415486b581660a6a359c177033615d2358cb710b5616bc488878b04b5078e2d781e307e11aae48585e48d4b2314351c7bf11790e8e1d18b688d431afc307469f96c61a6c1af469d85ae1752150cb65053e2eb415043d596c60f5410e44118b7e10442bd43e985a20fa234dc2df05ce2df234cc03701c206dc0194697867a0c3a1cdc39b16e51a56127824d042d1a4e168809502191a4616b830c8d1f237445f85d48d1b089c11583588d1706ec18642dd85ba1752344c4e509c6085a0f2c1e5178e079a343c1ef0d0b089c11582588d071efc56284928d0302e404a83fc882310445b8449f8f7e127a33fcb73162a29342bd46679246158c26f86668cfb1bec2b8467b86ea0ddc10b467994aa295c12446778706222c1ab467594aa19ce49085e48ce33c741db466f96ce1ed446285828cd704545d0810e8ccf176c0c985048cc7057c04e81108cbf3d947bc465d9eca3dd2197cf5b1e6e0cba32dcf171e4d196677a8f088caf3bd478246539dae3ba2324cead1d850c667568ec885fb0bf418c46479c12387a30bce091c49180626b8df28bfb37746f945799bba37e2262c4c51b990c261848da88aab363c6d445238612368a275cd8f1b4513a627084eb1c15138626b84e91be9135e26b84e11bbd135e26284d71b9d131618e84c51b710c76184831d1b490abe13382ae86130c541848d9089a7204c119852289a32d9c3e388e70dfa22c21cfc9cd0d56099c41786cd073d132e5228a3485eb2ce43c9406985ea01a2194c4cb0651133e2bc855485e3180417843238bfa0c8a14ac2950c2d0bde14a8d1d05ee134c69a4315852a0c542678d1e84e709cc268461384e6184a284c5090c2519167c08f908c873dfc7c846419f023e3a31fcf7f1f1d18f67b08f708c773d847b746399e5e12ba31bcf111e4518d67878f228c673c4479046319e1e3c82317ceef1e0118b67678ee28c573b4477146299d9e3b92313ced11dc918961968eb8856f38ac15b46239c5a0ada310ce011c29187e6ff8e148c3b380470b461b9baa37a2005c00b1b8918660058dc28c2f347418a42958c2e0a5467a461799e23422182cfe306090c9e7f0830486373f8c7f343119fc23f9a06ec0dd1b590be606e8daa801703740058dae857f0be46c940dd8c2e0c44193831b01ba0afc6ae461785f2365a30ac2f91b290c167f28304872b3f5c1ca44d19f8e1342309cfc509a115367e1854c8c233f042a642739f3a09ca284cf9b04e513367cc84cc89ab3e5c26644c19f2a1302257cf3d095d0ce679d833887633ce41d884d51e890ec61d88f50865b39ec19643219cf20c8218fce75063d0c667388318856f38fc15b43179c7a0c5a185ce3906150bf671a82fc89d737c4274cddb09c3372c26bcdb5098b368418ec3091b190c5669982f68613134c262831d062a35546988308898b13146c044d39a36133e6788d0485ab321416a434399060b52182c343060a133c7f84305860a3fe21a1c34309a6133c7f744d3860a3fda139c2731f62134c7d3427384e63eea266c4cd1f5e134c7d244cd84e63ee2260c4c11f5a134c7d144c184e63eda257c4af09aa3d22257c3b11ea90ce619c84d51e8d0ce61d88f52865f0cbc26a8f42865f0ec47a7432d865a0cbc2608e88865f138474b432d89ae3a92190c321065a1304743432d89c23a52190c4d71d450c7e18f832109823a12190c4e11d250c7e26b8ea086330c6418f84c11d050c7e2708e908633135c74f42b7856e0c642848e4c863313a472d431786720c5c2848e4a862f13a472c430b865e0c2c2848e48861713a472b42fd865a0bf42848e4685fb13a472a42f985f20c8406e8d5906310be62628d8485ef0bdc18f83170616355a17bc4c51b050b5617e84af099a0be416a82f709d5132652184c916c1183e13386a90d4913ce13386b30d4902361338095011912fe2e884f287e711fc25f83f28c1b099c06b80b5011909f6153818304fa0ffa1dcc26907710ff613383fc8c17099c04b808c87f32dbc51f8a3d07f21202304c00916a9181e133839e85df0b5c1774605902608cc6978d2d0eb6057c291443d88762f8421e4603809e00fc21c45ff8082017421c45fb887e2ea421c45ef83d22ef40f545ed8b5a2dca06ac26b01a9))) (q (ReplayFast.packedGroup 6 0x54c160834a8a07384c2818ded1bed24e626e8696926f1fd43dc825a926b14745be489b9c06226c7024933816e1702498c0d701b2085a497cf1d125b3e2c7958f7b067224ae45d8f6a92532324564858c924f158c28249258ac61432491c13f175e050248fc1850b01246641a891796622c321d0c3a116d1105e20e8ba1082d242607a80f112122d9a483c90716e1244e05d843a921f213c00182589213231436e85cc920f178c60b85aa920b0644282490385ae0c0a480cb63009a0b8c11148ff962e2c32166c161059a042a14dcb65053e2e9c14d48fd96c6087c5cc822091f706041688276847324942824235846a08e40744031806200a410f483b96e2092433c883a91ef23dc5b348f985ca086247bc8e10cdd232e465803d021d23d60c281ea8717231446581e88567050c020813e839b08ec159845104b104ce09981cd071523ce2808ea90c9108ee5b0814d01620512119cdb11b6608cc11d82588e9b02ec21a44078e9a101a039c1e700e607a2476cb610a32302c2b248eb84ee01d413d48e982a2054c5be48db818e0962305c0b90c151ef609683151086345a36dc6fd0f7a19a436d485f8b7e105242dcb630316089c10f47a384da096a3b9cb6f09022fa423f46ab8cf21aaa3b6ca25145e2dfa2a5c6f50a951dae3b687a310be3b847768edb0ee50afe42d8d9f16c6362c11782bf1b4e36ea31cc76d0ed518563d18638865f217c3d1832e89831db426043b18f460ec2274c85b0c290bf63d282fc863f1e9418f42d590b60b542748e2486431e9419046258f4a189217cc85b05f1235e42d82be86130b5442d830881bb216c06e460190b60b5430044e190b60b54270452385aa216c29148d585aa216c2748e1e898b216c16a84c4863b216c16a831c862b216c16a8314825b216c16a812c89af216c16a84d71bf1186e005861a8a131db428442738eda09ca309c76d0c2513363b684cc89ab1db426a463d90be18f231dc85f0c750ce63d18338895f1e8c79884ae91a3217c7ae48bb90be3d7a45cc6f70df2092245bca2f0b1922d60a7803d022922ce37b86f90525064e0c9817a9163085c455c33d0869225e4638896914b2d9c26888e70f92092437d830c9143079c01881ec89f313e45b3489f832a0a7a44ec3cd1c21226e450889f04b5225e47387c9117922560898b91022122464e389c90491223e5b080db0289222e0618258910f380c1638e0488af20d41b9444f889e115c5be488196e620d459885848e0f1c1c2ed887f906a2d9223fcb6f091e11fa43ecd2f0eaa34b21e5cef3076e0f2a43dcb650bb6065414c487996ce20d45b383dd11c6307445848779f1a3dcc7bb48759f06213c7c24871821e2e7c089486f81360aa413f486d832a0882435cb670a26160c37e839090d33b1c7538eb089032dbc247848090cf0e5430883a510ad179e2f38c2309f90fce5b784c907e6120c06f867a852b238c419829490cb24f44a0824890c72dbc241875d06d61c82430c4b10869186655f8ab28017216c30c800b045e3672005c2f90015217e7ab86d71eb1216e6a881851aa51db67d5876d10251e963d28b6890af3fa41824855808200fc08848518ac21412427ca831502096a2b9c5730ac62ab2426c0bd0da210e2385c70b16e1212e2b985631565211e19b84450bf5210e69781551a5921065b8878b1077242c1f84839867e12c421f47438e862d92019c03700651dde3bb8b6e82b315d40ac85688e8b2d943628744905f1d443a98b7e881b2d8412d8665081920b65b0874d0d8a15d201ac035009200ca40dc5630a8520663658606902f2da45b887b3157e1cec3fd4609965e18223cbc4b115b21e5a409cad916c520465668b70901f20345b181951336267402d85730431203656c866d1325077e29e81df0b21202e19d830e90132afc5b84807815a023a3acc7590eae2dfa402cb6f06da200625884788eeb2da41ab877504b501ee282850d066e01ec12c47fd832e087a3b9ceeb1dfa3c2c3b947fb96d20d5c12d89110b8502ae055808e8507118c0468095050609ea3fbc42308420f823face03112638121e5cef71e0e3c6217bcb6506ae12541e542958d9613f2096c295025a0bda3f8c0450caa04321a1c16106050b561a1804505a91fae1ab87488fd309ac1ab47e59d623b1a3f0c111021a17fc01782588fbf3e0c5418f848fb70444017810c845f36c41178db288b73c4c22d8f148fab3d9c7bb47cd96c202ec09f47c79b6220546d947c38bba17442be47c19bb237823ddca590f5d1ee670188971c091ede0b08258834b17a40d284fc8c132b5430447b5958a2aaa3d9cb71149a245455f81aa8f630cf428247af921217923d6c57316c51eae1b7836b042d1ea64cb8c3113311e9e33289968f4b39ac1d08e6c8f473ccc2528f348f432dc45268abf0f160df23cfcb310da20bec0d285e88ee718dc33886391e5618ec19c87728efb22043be4797899212d44cb866d16c11e4e5b48915024d1e4635782488f1f34bc696878982be059412c47838b7a09223bfc33d07c11df64438b7e8ef73c2c78e408f811e170202bc0570d3105ae0b5813b0abd1de61ab825b123e26723bbc48f07391dd6488858a85db0bb455547738c7e3d7c3b58f6b0ee33dec7c5476f897211e23b6cfa90ae63eaa3b5c50909aa0e543088311074a0c9a3b4c2c104b1) (q (ReplayFast.packedGroup 6 0x2a1429148d5950a227446a44c5950a2274262412d950a04b21e7c89d079d135e44e8a8509ad186e44e861a801722740058dd51bd50e564448394874b22241d24af59dce3baa579c89d1ba52bc644e8dd095d73b9c7764ae9859608a40f643ab8f922afc526893f07552b9e1e1857495cb2dcc2d98bd30aed1c6e37a84070e352b8e1ce8bb509051d8e441876295c3038c2ea46c796c21bd451e86c70819219e444861310cd2b7e1e68dec95bb28d4135884e95b7118c05084148bc706142f18c3f123d2b5e7078dd90bf928de0508a3695a71c5c2c84acf95821efc5554acd957e2da2563ca350a0d2b0e2ed82aa8cc31e1c45d464b8cc2192a30bc61706152af636583a6957701140854ab996e62c5c4d94ab7957e293455546a591c620743524039805600e41e04aaf94fe2dfa150cb65032a0a82551ca4d0c31061e0c3817d02f521fe2e885db10fe2dca32dcebd0cb522267e885dd1fa5140e6fe8502858f222415c8b6485870b1c16182588f9f1f3c0dd8b62913b371c1228dc8906f2d946f78dfb113909165b38837048a2d9254ec92b1ef52a5632382fc9527195c19746b58bae1ad2548cde112a121be168886e951b2dbc2f08be90bbd0e065b784b901b60e02543cb6f09721ef606d85e08a93175c2a44315950a0c543de4a8599da038c677490f9bc637dc4874a8391ba3b2a53dcb6f091e29d606d85de94e717e45b74a71928a251c1244a6f842e02e421a4a6d96e22afc2d5487d904a209c1244315862a04b443e8d1894d71a2419f89048b7b1f442de4a19830a0fc23d1c45514321e8a534c14f148d1d362ed874c94cf1124058843c94cb2d9c463855c93cb02ec21a47a586163834711407980f2096218bc359108e10ec058825886171e9418542b78f4a18746fe82b71c221894713862d062e0ecc46e86311d96185476f863f1dda279431c42fd8f4a0bf2531c7a5062d188e3d2862294c31e9415b4a5f8f16101a52ec5db016610e23d1c7a304b1294e4088b68949716dc2dd89e6949316ec1424a47807a19aa0f1c9eb03c606bc12d4a45887e011c21a4a438ba217742c44a3f94a2245a3e0ce110a0614dc3e04a3b94a2127a51bc463162e09da51ac51f0a420962518cb6511c22594124879d074d26d676989b51da9243e1e68e0c91df148448747418e8223bc5b04a2d90222da2511c8c1119e2dfa487c51f121d21464288561143b01c428742ab832a249a152c2ab054a2df250dc7ad13d9285e2b789ec942b02ec25a84348f4b38c416c8e2e81bb1e9406e8a131b4d037606e8dbe942736c46d98d9f179a3672508c6f90dcd1e0e33c8782941f17e43bb4a0d88c62c5420c475b8eb61d8412d4a0b8dea2d82501c4630b1e1622500c23f09be064a4fec7c912ad27ee05082d104ee2f3c13a49f9808a0b440f749f7805a00a40f749f5882227ce5268b7093df1b440ac4485890a125c2448b7c814b024c052841a9057031c062841a868b085c3908344861f0cc418743a9903a20a44158b6516e6174c2fc83a893db174c1ad49eb96e2178c61685ae93d31bec37e824893cf08b41148b7c8ae31ab42b8403f92ce25a401f80d493cb3bec7c58f0b1ef63c744d4892a93c3362c2aa8dbb1b7a08bc6ce84ea93bb238c37a85748d47238c37a86a293b7028413b49d5912217924e8cf870999273e70182c31c0918f620d8ba50839188658a863c89cf238c18642878ba2139c14342ed95820bb230ec6210c3a380c7028dfb1bde2f5c6f648bb96e22c5c1f8420987e208242d8463d96e615ec614857e8c771bec37e82928a4b2d8425a84510a4912be257863c863f12bc31d430b86160c7a17cc2f91b7d1e9606e8dc08c7b22ec31e432d91763db2190c3210f4a0cb475d495586423ada46ec3211d690ce679683388f5b2b743d645e5820e179207bc0f712a91aae08386aa912f1bd444b46d58dae1b52411c9c31045232e46388ca8a972d9c473854a88af115c5b3479f8f3e2d923ddc9450f751d964a287648ea31bd446e87510a311c062ee87008d1f1a3c5b34675939619d24b7c8270d5e19f2369c1b50da512ee2e984ba926b014c4b747499f063e140ce8934852b0a545b246bf8e922da2353c8270d7e1a9c33e455589d215522f3c5e716c926fe48a8abf0b2126ee598857c936f137426f8216936720a42bd49b1962a2dca4d7c915164a27c24d6c91516d126a67958338932b0a4c2c24983949a2c542bf49178f0e16f2303c6ad0c0d208e58d8823122d25e65b081451732051a4b8c42908e5185630a863a92df03640db8032863b0c7426283cf045e367201fc03f008609ea170c3a105c1215e7b1865f1f1a184c1ca8857074a18442668f891ee61972468cf190763234479483b092db29ec7c2429d853a2d924b4c04f00be09ea4b3c04b00aa09ea4b2c833106209224b1c01f003a1e3a43bcf631ece3df43228509072a215c1d2861110ee13524b0c8e316c1257e2898c270b991796214890d0bc925762808b688cb73b4c5f58ed4865f196c197495b96ce236446185d492b324fc4088ab292af2d9c1868c130b0525561a387469287250c5b4495396ca37b429b89519bee38324a7c5630a162f8449247bd9a061ef225ec4bd16c50ace159868487db0a9c1f6494d8b7e16d249dc505014e143236cc48f01c21b620a9cb730ba6090c2f6415182a2) (ReplayFast.packedGroup 6 0x271c3dd47518ea22d82031c05b00c50ba60c282e886170c2c56b490f921e2b5a5eacbd50325191e01e814f0456013403f42fd8c8e0bf2609c28914e22ab25f7c7c917dd30462df89fa84ef092c04a8276981b02543064c0b964a29c4604c78717d9248e6978d2d12461e3a603c18517d9300e247875c92c3036c4b085d498031b3c3a34bfd836e2fee0da821691ab235417e4bf9813e03525fbc29700860a7a5f8ca7516dd2fbe470881d06192ede706861686172edc48742d585aa0c2a5f6cb71157e24541f847718c7e1dc25f5c3cf0af1191e30083cd0c8d0e964958f671ef63ddc7c58f8709aa0e925f2ca6906b107b65d28b8483d707b45c881ea857f0afc5784be3868229124f0c9e115e12f862c18c150b992bd676e8af497bf0cf410b4ba5957e1f443e98a7117492f7637a88e3080d2f6e16b858297b30d2c4bc4a158dea2c8a2acc5d116c2285419e84b501761524126824f01ca15644584bb7976e38322fdc3370bf52f5e25a813908691b0652686188c0b0f3c3028db28a9b34bc69686c10f1d0e9613984c1072a153418d83a506092dae2618b6a97ab06142d74bd389522df25e6c7ab10012f161448bbf903a2eea5dec8c7117217325ddc9e909cd2ee6365896e8fb31f441448a710f5d0bd617a87d8976f14dc6f746059b1618125d7cbaf05f9248e002875a858f07bc0c283f0856b380c70282b5058d1ef625a87bc922712d4489413f85ca04fa288c0bb05ca248a15cce031c0a226c15c82b50a2129d625a8a74976b0cb47bd4bb387f62e125d7cb5b0c8d2dee6c58b631b3e08bc5bd436596d20d943508b70975b3b1c5c0436596d20d945b98b650486176c3d6893f0b5a2e4e36b8b9297572e145b8436596d20d943508b70974f2e8406d89609743038c1864b8f95ae0f347064b1996322d82350c7ad149a186449f436596d22e845cd8b6906ca1f3c3d68b71170a24fa2b8c68513ce12a4522436596e603bc5b48b67174217443d68b71157e2e8c5b785f1174e2d8c2ad8bc3105a24fc5598b85149e1f4c4b28ab104ce0d942b884b50db2085c19e877f0d2e033c23588e9112a02822b8c2d116e6099c49f8abf0ba22d8437d86cb0d4213cc36c8217067a1dfc34b846b08e204343ed88db008a09b43f5436584ce1f4c4b2855b0be203bc37b8b8f0ae20d945b080bd1156014c09f82e317392e9e3e48b85127d2e962148ab297471eb40718b6f08ee1a5c5d18b63178620b43904ba38f9223842a78b85061a07444a3896497431eb436b8b71157e2acc49f4b9f896a2daa5cec0e908791dae75e85010ed52e6e5b985d1051d2c0e074843e83eb07d45814605879e0c743028db0973300f40f74b978292153a5cac6d7172718645b846ad9c4e298a2b6cf83146a3e12203c81d118e17521b2c4b516c21bd425487d30ada156c2e882890d5a2d9412182a5053a0a8405e84250d3615c42dc8365072213c42f643c3881a101c1e14b8f8d5a0a244b28b8d91c6255a5c5c68902a52e2625a85e095630a242148ab0915717444558216970f36ec5784b85955a30fc55447c78f8e24da5c1cf83033a1d2427b80e9095210fa310cb73149a18822d6c5bf0b59134e2698db297033b6c57a46c184da1d6a307c6c10c1d2dee27583ce96f302842a84b77848e092c10b480781be201a5bac18303dd20064008b6e96db01142c84b6b816e10d21d1ca2907451ab641986ac96bf2f3c14c493381ca24ca13cc279177a09ea5aec3cf1bc52d6e1e785fc86670d641994b5995ae38341e7888704651e8e7898f1508b61e8a2b5c6c50ad52d5e2a683a4943f3acc76347a3943e1e8a5aacedb15ea3bda5a9c91514d92d4657f8005126d1dae763876a95af378c56b4b4f848a090c5b28b4d96ce27f647089fc96970c2c6f18e2315af37b44a98df715ad121e78388d0866710fc21d8333090d2d26711830a968f007401089cf046638341e78de31bed236e21f8a4511b52d1678586370ce218544d4863f12563dec7c584d510cd172605d8558819f1724067843e8ee31dc431c43a386ae0e8a5a1c6510a792d062458b7088f711ec5b74b3f9f062b747c24b3d9df23c1c1db8f18967702c44bc4b3993d2092433481988f6f056c3db4a77922a2afc53b4b37848a0c32599c9e916452cb61248b278d9a25ba591c8e709f230942894b1f922a2afc59283f094ef1e2c53b46538c92194a4d9cb73163626ca371cb61147a1b442ba406f8dc601ba351c8350d452c264198b08963323a408d4b0b848a17323cec7c50f3a28fa339c3fb0ce52c263678570960f20c441983fb12ca10a45824673921a293c3394b05921a19ca40cc63f1256206257dc4cd10cd290651489150b210b1e163825888ab116c12c8f1308aa3c524e8cabf127e2ad2416c24715f5161e5208586881b20b420648199ef63d9c7c58f7713a2219a356c6ad10312c0e0ea888894030604500456b82460484203856b180a20b257fce030586381257dc18102f51cd639a8b7287471afc32883a2831b06340d94a858ec60e9a44ec4c9148922264cc8c0513391b9e33486e68c2318441d2431d913a2a1418e48579112215a15bcee711120ada43bc88910ed1dae77388890ed518e644486388ca73b9c32942d5950a227416a462f9dce18ba1d9cee707650c2654283088c032a1444e860089c32a1444e84e08a47)))) (q (q (ReplayFast.packedGroup 6 0x1ab4190862d122a25940b9836316f6243c5a489551d963b7c3178f731e063c945588fbf1f263a9c7588ec717020d947c184f705a23e1428f851d0ae207bc4fc803d0d7e269459f44718a021eb45b3862100661b542988ab11f7e3e4c75e82cf045e37b45b28d8b11ae037400582d116e207b45c28915157e2d147b98b6f1e4a099c4e2883302e606ec3e486d7178610046cf882d1c3217446d38b871bce37ec30e87c10d5a0c84316847104e237646f08df704c2380c706836316922dec4aa85fd152a174416782d108023c0c36a85f11ec603bc2538f831f0a13dc28f851d0ae217bc2df803d16f111c60f388a1006e085c19e86970efe11c446d4363825a0c5468c8d0311c628a42ea87170b210986128826106c509c6138825d06c51e0e09683151a322b8c68146218f5a2d9c5b986d50a6200cc4e489c705122e145b840338daa00cc310460f91ba183a3c0c7990f021e0a3c5c11d0f161d1a5a2cabf127e2aca59ac755022d2bae37a84068dab1eb45758b3516e22d145b48abf0daa2aca5a2c93f16d12d0646c85ea956327244e38289156129ae4e489c7051229aa206cb6111c6103259ac563059d2c1e4b48258891312242548a8c95d72bac5b98b710d422da2310cb650c422dc2575c563059d2ac657e8aa894d72bf42a748f39dbe18ba360c93f0d81129e75984a71d8e18bc479836485f70e340d082fa935b0cc430089ac91e72e044798af49493140475449ad8a6e2a523b5cb691d4e14047588edf0c5e1daa370c9ad0b21194e48a896a8b8f3af42808652859f29241678b6316ce1eb45b785f90f922eac49f8b6889a71ee444384d28a6722e420342cf859e2da45248b6716c6174414787ad17e61f241f1c6d716810b3e5b485c714922d8c5b28b6711c21eb458089c9138e2bf43708b97061a0f8c0718b610a660b3a1f1cb630cda0f8c5dd4a4996d22dcc5b18b6707562dc20e3c1c702290c9e6ec8ded16ca2bc43a78326941312d43b9480b86d6202a4bac4b501b62a322e3cb670b8e2dcc5b18b6907562dc2302c6c5074d0c6e5b08d170c090c1618d8304828f02c40a345c796e2171c2b189748b031e2c2c049758b8e14bc4ba4a018d9615a24ecc243129925d60198b6316d22d9c1d58b9a8e83038c06d874092670dd4499867a92a7255476548d5807a17ba306c24f0c19226e16d8a489063303c1d347c7837a28023a3c81d0ec6214a39ac95316911cc6697875b1a591b2635c86c90b951bce39a8bf507311bbe5fa85768d5f293c4e0454b918e152a354c12d09d5183e76584f39dbe2bca193cb8f16b238341e780050f8d0c467b48f771f1a1354139831109e60c9a2e3c7ad16d224fc5c986a100662e6a2dcc5bf014209ea2c3ca5110621e043cc85bc8af32e0457a89b50c92226c54a40338a6200ca279cb5709823e24237cf630cb9034e75380d286cb305c5a2429b9bb237842bc8b8e806700cc5b842819e1a3c7211bcb350b0d07466d882371b65034e18c8b810a01028e5dd873107c500ce5b48b6706ca1eb40778b6f0d422afc0e885f114d61f4c5d287c9020e2d8c5e1855b127e2e54019887d091e2c9c5b080db05a216e402286bf0536267c4d28b2716c21abc59286cf092a1d1c45388530f161bcc05088d480672da43d6893f172a1a84558836516ce2da453587c916c615bc3e987ad174a2dbc0e8893f172a2f0c3e7882d05a2156c13385f1122a2afc0778b070d9e034c51e86fb11c619f430784f30baa00cc13385f1122a036c051846b094a24d40b68b6d042e1fec08a830f0b8d00ce0ac85690aea1de402d81b104da0a04235846f094a00cc5ee8b6d042e045418786a885032e8c086811116da01143778a2713b21afc140897507062cd450440d384ce17c45b080db01a611ac49a8697042d2ac65b28b0885372d942e9824302a6099414d48d582aa0442354c15f04b1171e136834a81a70b442df80a1083e171c088818311d2034c13a45c78b7e028420f811111d211841a543319bb2138454a8adf11a9028e13380a30d5204340888037008a23a410b86bf0b8e0d5c136815106960cc41f04a6b8f5a2e1449f434f849e0d3a4fec81d13f9074635087ad03a22e944ea8b65127e2e5453541d1957e153c55686d703a2251c55889d515d52c262df815295d72d94535c1530b7d16e606d82d110e20434474825f0b8e16e42f646738fa219cc144434f96ca0b941a7485990b2214a4eac6f71611134e2698db092833e0c4778f8490ef0cb443b46f384b60d442e540138026003c535456b8ad62d82373c0f502122752351c8cd0d45188e4a086f30dcd0c86311832094c3298419046258c4618921caca610c490c6e1ca831a86230e54188462f95d618ba60bcaeb1df92bce5758efa85f30be457940dd81ba2bca531ce2914c52bc66de8af096f3123c5bc43c387862d822acc55916c92eee5dd8b66977f2efc5b343a387462da2599cb3316cd2f365e68b6e966f1efc59b4c03848a17325c4cc0316dd2c8e5c48b6e942b28545b34a7594ea2dba2d6c5ad16e5101e2038b66960b2c8c5b349c193822c122a4c54916c91ad635a8b6497bb00f40b28114941f283c5b749dd93ba2d822f2c0f50bc903de07880f68d5703d4355437992860de2276c6d709d92b8e5ee8b668f3b207c3ce4ad795c62dba2f1c5e316e11b6e4a086da8f77) (q (ReplayFast.packedGroup 6 0x30c67c58f7b125626a4617c3b71e3930b623185bf0b112b962318b1715c930ae25a8b6e984f2afc2394c2396ce1bd45324a1d943a141216acf73065a3dec16a4b2d869605445964c1f8bf22dba60ec35f044200b403d429b85362d2219cc63f067123fe41488fe98371f6c1ac4bc396c606e42b18847096e2d4a46ac8d504b1276e16889da96a72d8c3428259031623f2151c19505ca0a8a574c685044128ae11386850696288e04e889493e728b416340a9844e0624110408f8152023a0a3cb61029a051a4f8c09711290c2e113822b0d0a0cdc18546ed83721bb45b148f596ce22fc46c85d48bcf087c0cb83d516ca238c2f344fb85a200f427d48a180ba010421d480989d22d8c6cf8da70edd1fae6f088371bfa1f023f1c01d002e02c41ac843a8f032da41d08809072d0e1607183848b1b1aec51489f08a7f28ac5b4418d84b20fb40c6400796e2293400389c713920a242498abf16d10ee61fd8b3883e712c40f3c33f148902b65a98b708107250c55b8b68800f271c4e4828916de20d429485f30bee14fc29c8007095212d45b08bbb01062dbc41a89c713920a2400384b516c22eec52d8c3b14860b3c16c80f3095214e429f85f70be614a40cb818b0b7a061411880ad066e143c5b882c107722ba2056cb7107721e0456688a104b22da4135893f0fd5020e4a7808312da2da2041ca5b18762da4041819f17d9020e5b885bd030a2ba45b4891716a501fe02d866d0105001e61d8539138620d45b48c1b000e006c19b89f307c2290c5268b70800f14e461d8b6f138e27241448835174e2da460d853f0bee17cc29489c3000e065c0c881f31342268c4d3807f17760b3c52d85bd05b22f0c521818516522cbc51188a103ce07ac12c8037045208b4522844f067a02b421d41f396de271c4e48289106a2e9c54684990f262dc2003c53916de271c4e48289106a2e9c5468b691836104c24c8007129d02b6056821680ff2d8409f834b04b2013408d81f3007a01fa118c18505b201143f181e6800f2da45b789c713920a2441a8ba7091230ec29f85f70be614a45b88817149a1e4c55f891504d62f0c5f685ab072e096448b8045000e08c447a858d017d306e61d818b129e2dc42908a4d16a527ce46d89f31485135e5b080b1087a01740a0430b91b60f8214dc31509d2369c5c38de309ae0c2c14d4c0f89be13743904bf3867a137456148b18bb61a043e388b097bb28b41be8b688e9b0cf43a64bdb9f16219e26a8866978717e423e4ba38512257a5cbcb6304422cee49d868493bb2b04555479f96ca238c3cf49c18d021f1c33d479196c220bc4ee42c7845600f4163471b8f0e1e42328c865138111b65b084b50cf611b405b897889c32dbc2708ad706ea039208fc11f0ca21c6a09fcb61029a2cea05acb61016a04fa5cacb611a32210c291488d911a19da2e3cea70b8d2e4e36b8bec95bf136c5c9492789b6249a345c81d0d15170604c85c0937720d42c2439d96de1c84247839c882f0d6420b485793762dba30bc22b00a20f52270cb6f096a2a3216acf6910ad0a6e18a84e91b4e2e1c27583cf0536376427082d515be185a5c7ca710bca0922237c4cd08de3e225c1c9cf12452d665b48acb0dc12cb619a850e86032d940ca83008c532dbc2fc862882870b640a14b1390aa25e20a1cb6100b22f6c0a143bb96d224fc1dd408381060862569c19516c9298e1c8857a94af02e42984a3f876618c24efc68504491cfe0d788310e7d1636467858c93771c841ce47478d721d1a39cc73916d126d64ef87288107020c10f403f87da00fc12c49838aca30542af40d5813603524b6cb7115961e1452b837c92b30b945b2495196e620d44dd4937832a2492049c0c5012524665b88ac1149a0fc22c6ca270b19245e28e851716f9024e0498506921f1c842f0458d96261632481c98316e5240603b8274913f0d1c59641c18386070242cc8c50b0520b65b282e50a611b4e12386d28edf08bc5c346d591b2160a359c96d1f051a5e125808c8ce3026c08a462996de0db43b7462192ca2eea2fec1590d66213a01fc09b007d15c602d80590ad114c65b285d3032a0a5a27bcb650ba6227a253c8c510fa17321d2cde112a22d22158c8e30561004e2e880128183024c06083d886733c0c59e867107620ce41d241c18382085a238c0590972269c1ec43c3949a24621b2c829118a0b3a14fcb250f0e245c35d88c7032e0d2414f436396c2036c5b082e50176073625a81cc859f173460a858284c33af431686291da63b544da8ecb1356237449b81d79c1a298a019c033127e2da20d1cb250f0e216451f4033859e15bc01940ef94522b4a019cb690a021eb45b3862100661b542988ab11f7e3e4c75e80ef059e08bc6f68b651b16235c06e800b08e2294c0758959155a1b5c0e981a303761f243e9828912ca367c1a38b6f1e4a05c40b98da71e062e1c70c8de71bf618743e086ad064218b41688b71122a3dcc5e185d106c62dec4878b4912aa3d8c1b2818303ae078413882611bb2380c2fe8a95094e3e0c7c287df150216fc050848f17062de4166890102c2240c1e14365859e1b54019862108e21eb4298895914a62ab40dd81a316ce1f4c1a381d316de0a2407780eb16e217447b18ebd0a0208bc6c588d70f92367c6d38b8716ca37b406e8de71bf61f04005861d1c32) (ReplayFast.packedGroup 6 0x2d246ec82511521052e5b183c106160534058814a8e6f2d0c3fd413d96c623e45b886d116c624d44a18b67147a1cdc4bd8b6f16d22afc57583a1122a123c09e85930142105247cc05716dd203e5a88c9d057e2d2c5bd8c9e8e7b2d8c0ca88f88e6f1bd412288e30e961c3c2ea413d8f5a2da455f82450cca1cf439b897b13162bac4888a7b027a12dc10c880f0d0e065c5428b64993f04b468b85a101b22dbc25a847e993b136c5b886d716d22afc64e8ab315b1327649f8b68876b090c5b24047808e0ed264dc90b10ed2d4612586888d0f37641218de11c322d946f68df716922d4470642b396de19ec23c42519c06221c128868683f307e41594c999b4e2e1a500cb6113d228041244c979c321ab243bc87716e12d2e1218e19169532567df85a71f79324e3d5888c883b09641ac8337083a03141f04c91984a01ec1104c8f850e2aaa5d9cb6717a61e7456c87c90df62eca646cb6102a225e24bac97516dd322e3e3821694fb2d9c47185d4802715bc00944d988be136253ccdfb1c211da653c8a7d16fd059e0b3876899133af42808bac990f010c02f843a98f331e45b84adb962a2b6a51bca3714d932161448a71156d320e1d081aa818f031c42648b791a622da640c8350b1131fe23180a1082931f605986848acb2dc458a80ac8a332d8428c8565017a318263dc87f148525362e8894c98f3061448f8c410b6131de1c18b11116d01e65b28195184a13dc298804300f1319e2f189070b56294c0f24c1998322d8a4cec163133906965b288e30da2069260cc56f04311b0e0b2810a831f063c3614c0784f609fc2318c06948329045b44a0394e201aa474c05b0f5a200c10c48778b5630642d847ef8f1a1fba429cc6716e50cce25883328c47177450145158fa6188a0d6c9a9076212bc43b415182a2145428d88e8835306a40d6885287b72d9c3df83da989302746244a5794ae2d922a4cb65031e15222bccb810af23b5260ec78316f52f6e7bd864117b507065b181950ac62fcc05981c118390c4e222831306b131d651a8a6c8fe3036c5b744fd84b20cdc5b8850f162a293451a80ac85632d8451e82b086b72b645b1833d06b505de2f5817709f91b2624787f08d731d8c1a886c904b5172e35c85ca98e72d9c3df88e310b131c612183e490b3207442c4c6f96e617d42d942998082015414c4c67949a319a636c337088a10e203cc07903160962634cc6916e531ae2e8884698d319e4633cb17130531963a187789447123c5114c5985262dca623c04d023530c61bb893488f7038c5b7848f08f5306e60d84188f4f26943d34c218f9e1eb4610861695cb17e45724b5f98b22dba3d7c8650f5d18e677b8f0d0c6e185431f8c310c7128de2d88185146d26ae020829c90e3036c438429796be0a5a2bccb810af226ac7694c3d876e3c625fcc0b317f112865b98a4d09411abe4a486ae8ddf2dcc3778458981b065c0ca84fc980324fc55b42bd830a0df20abc2bd02ad2f2e41488c70d392e8e5b984db0bf22e6a53bc05b0cda216a112c2e500b20892511c34b144609622fbc5f714ed21b65b1856310d92bae5b48aeb0b8529de25982fe946700d410b481f96e622444d9481b8372206a2aec55d0b9a17545b182d700b206ec10c412182460484421873116c120461e687b916c90be617c8db101ba235c6c58bcb1b651f5e5b181bb0fad1a2e5b7848f1465154e5b488110aa50a7e412829e8347207c0d144c591c61a2a1dcc28907710a6e262829a8f172e8c5b3411f823a047a299c53316cd03be0778b68824b04943c5496181c62582508cb2514ed225e4148896913703c4508488d988e2dba10ac2151119185e30b8b628b83092c2e040a981522d8a041c36d01051cfe0d3873e86cb0d945b342b185622d82244c48916dd0f8e26d83e28a97152c5b344a38946226a5f7c9c518011bce3798b7287330e645b94bd397de2d9a4fec9fd16cd2c265848b7283271394126819293072dcc2c48c3d0af5144e2898b66811f035c047483196ca20c42f5495f93062d821b7c95f16cd015e1b78056859f0b3c5b342418482303211bc8f1046d202e271880a93ab27144ea4b27938a2c9a581cbd31605318e00d80170465018e47e8063043d318616b88e3052d022e04580910a0917262e48b6086b71eb42ed835a98bf0114086406b949a309a013c091004e01aa55cca4d1571034e0698b68937726ec5b944a7894e2d9a531ca6316e5033606684430d3501e61108c2500f131762df82430142105420c88eb018600fa62dcf871f7a2bea62cc67b141d07760ee863c98af028420a8c5596e22934616486b85ae0b944358b60854f0a9c11381b298a70e8450c4c5190522c5c2c444e796ce0a2441a80e309cd07761d0858a83b307740ec810c850b17cc1424c4f891e025c5ff8895083201744454bff891e025c20a43138586060c13a430f86260c3a575cbff0b1528464a3828914210c0e5758b6682af0b8c0ab8302989b2d9c463887d059d312e1a08506984b088401682188a27144c612830c978f2f1c10d409f813e31262248418988f123c543488191022dca1ffc245106a20a41ff8b6492a32afc5b441558ad205543a5488192a231044404c458cf22dca621c0970c1930e63448c37866a285a61ac09f04f11ed63df87b498673c3431b86150c7e1424182861109aa))) (q (q (ReplayFast.packedGroup 6 0xa92011c30b05da2d8c5b2819514ae17443d6835b1276086c011807885db29ac5b440238046085a046cb67138e27241448afd011a307c2498b71157e2da2046cb0116ce271c4e4828915f22bf461d8413011a2dc455b8b68833f0b64167408d982a038c5b7847b16d209a45f6819f011904ce327889102660d4c5b3413385da193c448826316c2270c5b784b5026602ec45843538db62da2099c9c9138e0bb45b78b670dba193c57e89c306a62d8c0ca81330ab1193e4b68b6885db0bb44b68b6885db2d94099cb6f138e2c044e48b670dba2eec5b084b51122193c4e389c916ce1b7457e8c1f02661fb45558a7116d104ce60f89c7160227245b386dd15fa173409982ed16e1193e23c8a7512862da424c864f16b22dc22e3c5c716d115e675e8ec70af23a9a40ac4a502210e065b7836d070102d65b084b90169204e05085bf048e23ea407ca710f6913fe3da8b68816b2d8402c80b484a7276c168818304b20d2c12942ff96e22afc45d408d8cf61ba427f808c85d70bac2e785f505fd12365b785f1091a177a1f2c07d07c9203624c85de8ff724fc5b447f596de12d423f47cb8a7e2fc23e2c48f14e91ee650d88128da71efc1b243a796c615bc0ca86d305ca01645e341af922a2da20d3c1a7035e0e9a3cdcb6f09621dca3cbcf03079510de2e884368cb33bcc32c8c3c8f0b1c844f84775933a264a3a5cb7316ce1bd443c47379b6236cc6318b3f102a08bc5b14733855211245fc472f97e6322a38ec5bf0ddf307c26d85b48c932e0457a865b0c911b4e5b180590ade1cf219dc33b142d1a1e5b989cd11010fce24c83f28cef2da456587748cc32c5c377446196e21e14483890b049111765b2821516820e0a169c46108ba279a142c5c505a61234142462b86822b0a314c1b90042007400c856316a5189e5b387c5107a13e22abcb6316ca158c053443f86b2096419b843e855b224c1568b648a9f1eb42b18b848a9b2d943d68ad916c60b944168195026e152e5e3821889d7136c555449b81463a9c46e44979286309c5b4423d847a113a1e8c92b17b50f3e0c18c70876b26fc5b4432781420c6e0a78253807a045a109cb631b3a155c64c42058fd61ab20efcabf12160f42016c695060d00a6014802d03d1071e4eb8a18837f236c287413d8cc22dc2053cb63097627b4053807881b3139436940c7891e215a051c6270c56196c76540679b16019c5b08d17025a27845a58b7b018e0ed405140c79bb2090c6f08e1916ca37b46fb8b491c1a1fd44e78923063a2d3c68140a380ce345c09689e116962dec0518b6117662dc2051c0671a2e04b44f08b4b16f62d9c6c580c7014617e45b740a3876a019c68b812d13c22d2c5bd8d8b16ce2d84407824516de077c0518b6116ce239c18140a39a060c745b48d2f1a5a04845b784790992200456c866d11ce24fc1bf87970682267c1ab84950a9a1e6c051871d15860e9a051c3410cda239c0518154818f3674275831b1a061f245b082450a95028e2b185d1018e143a033c06704862d92033c0d900ce06fc0e340679086019c06c8d8b0f9e04f4681831513c22d2c5b38b7b063a2b644708d19038e06dc05141cb862a13aa0e3c13d1a060c544f08b6716962dec47081c701b21f3c12288431b160c7468c8b7700022f8418684d10df61cbc12188491461071e06c87cf048a210c6c58d03062a27845a5831d1a322dec5b780db1c322d240338ad91bb2090c1688de11bda37dc7068e0304a622d43438b69127e1e9c399830c827b2d3c15f8b4b16f604b409e8d188147028c4a481ca827b2d9c18a8d030dea03643e7824504862d94471830c80cf019c1218b65048a04f45a682be827b03643e7806704862d945b38245169604f41218b65048a2d3209ecb7b025a2e3468c406781b238645a4880f1a060c544f08b4b0c52362c6818843063a34645b3831516f61f2c1218b6511c22da45b780db0496019c3d584b9150e11e424b859b0bea04f43d6856f0146153c5278b70827b340c18a8b7b00ce04f40db8205042e0cec282413d9a060c545bd8d8b0aaa27841688ded1b3a13ac1e78b47064e36c4596825f038d036606c849b1bb238645a4812d1a320c546818b670dea090c6f68b65048a29f438c8717027a0afc6f08df71c1a1fd43dc8b69127e084c55f8b708a7b065460c449b876a036418a8d03025a3464122849b16ce1bd453e449b81b20c5468188c716cd049646386bb164a0492082c1050235114612285d48397091418680a315521ccc0e5880c81470914051830c87a717c42fa8b7c842b268c4d0821507a619da06ccb6f13c22d2c5bd8b670f9211444a180d90dd22eaa228c0d913c22d9c5a58b7b16d224fc3e48b6f096a11e42fc8b8516e109465b48883092a1cda0efc37506ee2dda06cc0d904862d9206ccb6701b22b6415f8b4b16f604b468c83151a061bd44718b77048a38642038a7d1692376446988c30e321c3c38b82431bc237b46fb8e0d12ae381470188990f721fd437a88e300022a2454d82890d96077a109cb690a7a0d5a0efcb6903be14f412d89b9137a058c5bf82130e95052e04e845f0936106a09ec315169e340a06cc0d900a62d8c56c40d995b2203c15f8b6716962dec0968d19062a340c09e85d101b200dc3d687251bda30ac37a88e3048a0b7415f8b63029604e470c8ae308a2) (ReplayFast.packedGroup 6 0x2dc43508b450dae0a3a150c2d700b62a12132c265054125263c18948950b2d8407c8bf0925f18fc49746399de618e214fc243053d041676a8ebd0c1d03e607c810494d72dcc2e884db0b6529864718bf694af06ec1e04a5397162dca518c5d10d12143a296c03d16e20eac55f8b63045607940f7852d0376124a49ec93d0ce9286e0428504942b1b5c2938a53092519be61188e71a0619bc6c5831490d311f40118b0c8f5f21a43d743a5879a0e92497c92f10cd284e6fb89ab879a1e921e8cf730f0a3c2c1db86331e3a18544d483d08ce30534338485f8142217a0bdc2170d1205ec106c20d06e108f608a8815008a1b82119c055135507466d88db303a208f411949f18fa22aaa4f7c2b31bb21faa389ceb10e2527965b98b770de527865b084b517b127760c8867a93af0c7c31f49cf9d660c6209dc13b0b15270e4d685c68a17141c5fa850a937f238c4f7490180fa2402330c4630cc119d6485867492531b6449449bd9f0629fc7c241e78ba2079a440cb73071222024dcc8f3126a18ba376c6f503722d8c47386ec9347165423c48af907e20f44578b6914e22adc5b84213862a084c6c5499d867e176c26189e4930b0aa461a496d9dee2552424cd9d109125567b98c32929313cc3d789358cb63b1a499c9dd16e124a634082169223123c1f4490f96c2053c62345ef930a25f42e1402f8d0a096401785ee920f2d9405d8727179e21ea27fc94309fd0c5618a8b8715e2284c0e5482b96ce1f24582454b8a962d8a052c82b014a141a169cb6304320f5417382d30d0923ee5b0810d022e1bd43aa854088b3118c58b84588d93028436448f997d61e9436e83cd112523761178b868bf7243c5b743338456089c19944538d0a17ec226c685089a114c4f3482d96ca1a5441648bb8ba20cfc5b548b58ba22ddc38e48a196e617442d6449b8d5a126a44dc6d3106d22665b18221043a062c0268358912737b45ad485996ca37bc1e688579bee075a328c651049104b60968b8715e2284c3544849870a369c57882131b161aa2410c38509d2202668c80ff1a05081630d820489171554369861d0566122a3f6c5550da6187441b848a8f832afc5b44251910a09423d7cee115e51e2e7708c168c5f3b8431747859dbe305a051c95501451e0e4aa8ecc8e7f2374051471391ba3b3236ece0f16910be617c8de480170be400540dd81ba3792369c0dd1bcd155606e800a863b0c746f14315862a1552274c31509d104b60968554814f029c5b2407980f22d8a0e0c0b90381118600a8784805b00b45b941fd88c227aa063c0c716dd07e60fe81f88cfb324c5b7464f90b22d9a263c1090f5d0bae26382ea892f0db424b462998a22dca313cb1518fd156659089288aaf2ae45b945498da62d9a2a0cae716c1077e0ef8b688a4b18a45b1423f8d9620cc33e418f847e063a288c0f51135104e39f8b6486a720845f741498f922852039ce191b3e0be45b28ded00e61e0c5308809029108c66cf82f9057e08c470c8a610d5a104c60e835289c312d428842058c3a0812268c93f0d79122e3568a60840b0814530414982921ab2236cad90915104e6f38836870b04b427443539bce378c281434b949a127a184cb651bde0f3453c42b396ca37b429b8a788477053404e81168463002c6f3861c8293379c6fd87c082672d8468c8843061104a61a5811682072d9c07fc8e30605023617c8dd90016379430e40739bda2d94005861f0c3a14dc6ec8de480472dc40118b6315fa27244e38ad9029227445b4402380462d9c61d8afd18f5008e07f82471386008c5b0808d06a6307c0998afd09c201cc5b4893f16c2307c3e583b516e101ce0dc8b6f16c212d406d823b08f20acc022846d016e040c292822700e607bc0c28bdc81ff0d4c60f8b6f00462d8425a8afd187627244e380ff04d222445b4886508f22d8460f87cb037214ac1188129076a2dc2118cb6916c215243c5838504622fb21c2cb610f960ed45b840ff96de008c5b08353183e13841c28b6108da03fc499438586a62dbc0118b61096a307c23c435396ce2bf44e389c90512124c5b88abf16d105065b080b111420502046cb671392271c046828916d224fc55b8b70811b2bf461d8353183e2c0416b808d061a2dbc0118b61096a0e144a180e30b062034295854104620ed45b8435397da2da2046cb671392271c1444023960227244e38b670512008c4f4808d05ae0c32176c0bd11550236011889104c627241fd8b67138e0a2458084d117762d8c5b2808d05da1a545f9835b15610bb6011889104c62d9c4e389c905122c045dd84d116c602345b283fb0ba2295c29881c115621eb41ad8bfb014d02362d38a570d11008e5b389c713920a2457e802309b62dc42498abf16d1008e0468b67138e27241448afd1602008c529849317922da45b883ab05da0b5c18642ed861a238c5b282430aad008e0468b67138e27241448b01004613e45b14023804602341348b67138e272414485d116022dbc5b482ed103619ec1a98713032a02e4630830c86a72d94471830c85db24fc4e389c916ce0a2455b8b70804702341348b67138e272414489c30ba22c042d28c1f061a189c16b88e316c62d9429880b3004602345b7862716c62d9c58089c713920a2418688e316ca06542d282d70a620a842f885f50ba212a421685050ab6)) (q (ReplayFast.packedGroup 6 0x434233880c849f2da448a8abf0cd2008c5268bb913a2262c09e8b8e84472dbc5b080db0fe904be03d84f100f61efc3f982bf1a0613a4369822f1b16367c0e58b5d0a06325c03387d10b76093c1508ef31d4e114c2aa861d0642028c1d98b691d6204bc3e885e71f7e238c49f82a1180a19940dd87f31e4a2dbc7b9824500b63d8c207841d051a0a2c18882231f2608ac59f8638883b3d8c7df893f157e3c9420e874313fe1d943538288883b21d431c8f93100a2a9454f8a6b0ef2118c20e44f184862d920d2c1a518c9107620986b0881f14045c084f71d8e201475e424f80f6093c1218b6486232ac45f98694849f3c0c2dd866500f61efc0338d0309d21fcc15f86d3045e362c6cf81cb16ba140c2aa861d192e0c8405181bb16de016c47183111e0616ec332807b0f7e019c68184e90fe60afc369822f1b16367c0e58b5d0a06155430e8c970642028c0dd8f251ee6091402d8b691d4e3ac43c189b9049e24fc55f8b2511c6174433287d10fe604bc122805b004629343028bb910962e3c14487250682246c420892704b6065c2db424f9f7e103c146824f049a0a2c5e6822306be08ac7c98b3f1ec61daa207c915127e2afc59288e30ba219940dd87bf081e201426d8563154a2a7c05681ab03ea096c135860b0b6d103e7df850111c6174478186651e4a3e4c27b8f6307a23e0c43a8b3f0b6e08ac3fc803309e2103c2d943119de60edc1d9863116d22afc7538eb108a63c2c78e831109b6158c5528ab114ee2e8c02d8725091e17441228b170b3216a411587f90b6e105c3bf8b7686233c944d484af127e2afc5b7848f17e2345c1db8ef30ba23c0c6cf8f73045e340c02d8f9309ee1e5c1d881ad065a3efc64a8f7b0b3229343508645062231240fb8a770e4a0cbc20e8ded0cae006c2e3878f1c3226b2305c19716761fe227bc501170213dc76381ed1d7a099c0098bcc8c0b008c3608bb913162e3a2f3cb1707120f0a2ddcb6f16c2036c3fa45b7910a18122d4cc490839148e697812112461c8c0d386b080f701ec5b4445996ba0c742918d8b11ee367a21dc6890e2a182a1aec9bf16c10466560811883ef261c4c88ab282c720744b0413b83962d7203dc07b16dd04ae097812b1179046646287bf0fdd01fe0b1813a80f704645b285d306ba065403d807f09b6138c2728715168a200c16b82e516c219a40fb87d114261bca0fbc6f31052284c1c481f680ff24fc2e9835d0cc2065455f805b0b5219d41d5884b0a960b945b086650cd210c43c389f100fe27aa218c24907121a9c2868417909e1ac21aec6d7149a16a2157ca4d10450a8635782a0823301ec08c86f2843312cc5be41f78eca0a244f482670e520b741ae4119903a2cc452688ff139a272c2478289174e1ddc2ef8a130ba210c421782af13ba249a03dc5d108b224fc55f805b0de620a4526807b122a008c2b287b310d22fb409e820702321bcc526807b122a2afc09e8023127e07dc2e885bf0ddd07de55b8ab3025e262c5c78bb916c2036c3fa411996ca138403f8ab7156604bc101821113161b9c5c7871b13d225bc347849d0cca07dc4d7407f832a293449f8abf1096016c26d81b9129e0eac33283d504562b7203dc6f3149a24fc55f884b0ba2016c247807b091e1bcc526893f157e212c41485d100b616fc2da86ef18921c5456f8119156e27c43fa81bb16c2216c471898b00fe27a439586ab15f2179c606822b082d01fe24788e30e2a0b740508c1a80f72d940ca84e100f60654526893f157e212c2e8805b0dde06e41d5807f0b7616dc1ea8219045a1a34173869f160612a419b8c7d087501ee55b806b0376152c42d83d505ce08ac55c822b0b2e292c03d84a9190e1ad255ccc49082f1a14049841695630ddc34c435d842e00dc1ae485996de016c42c80e30dea1f3242cc85907f6101a401c05b0f5a200c2a5485996ca2dbc42c86f501c6016c3e64859956220a446383fb10b21bca4efcbf713bd2ac646383fb0ba913862708b608ff3016c0cb87f9043d1f365b084b50f992a6e19983d4950b192477b48dd9b4e237252bc1bb0a251f365b082e50f9909966f7826516c9216612285d4904b0e8442f44f792f6264427b47ff8ffe14dc0eb47ff96ba21621fdc0f9103a2d944548827104a1ffc16b805b032a2dc41fd854f0a9503965b080e5016a085a37cc6f90dee10a251dcf25056d284e49f8ab691d31c845c4489f957e10a4555410592f62644082429f96ca2ef4528829e8f5f127c51d83db149e22e227bced515090d261a4824309ed135e4a987ae88a73ac44a442a18cd2227a132cb5d142505065ae8bea81f3231c07c814102a706ec167414196d203e44718b6516e21ffc16b805b032a0d7c10c88e90d422d145b986d702a6090c13241018d5e227a07ccb7116d22afc5b78b61096a016c07c885305ae2dcc5268b170b1217740a087ff108e2f0c3428a57092503e62298a9b03760a845b7805b05ae1ffc1e0805b0be217d4116868d16c203e406d8b19023616dc080841888a72a6c09782a116de17d42f8805b05ae2dc43ff81bb16c212d42e883c115622aa426b84529563241c5b04aa98fa227541a3867295370a845b785f916e2231c2e686f90dee10a42498abf16d12a460ca856f0a952a1675e8bac85431ffc16b805b16d20a844718b65032a176c2a587ad0ac6) (ReplayFast.packedGroup 6 0x2da42808b650a6e37b46c588d70aaa187c75384d1057e1b4c15986250c5a0ecc3188d9f045e34643548b5d1bee075c54184f31e163c741858fbd1d7a3e4c7818e190e6a3ac47638b8107963c940d6430b96d20c2c0dd8a1316e10c2e5b08c6b16e22da45b284d116c205e45b784b514ce284c35087d116a612dc16b8407083a14ca17fcb6510522c6c4348b2f165205e44638b7116d228a449f8abf0f260ed463b870512b505e617f81790f7e0d920bcc179149a2dc20bcc17916ca0bfc5b7848f1a0613a46c583150da60acc70c86ad091608bc1db8ef31ee63af47c98f0316e23d8c58b8bb31b3e072c5ae87350146254c23283b31e1618c478e831f16d23a9c2808abf14263ac40dd8ec71e4a2e044d483cb12560ec40d68f7b1ece3ef43228f771f1a1354139830516ae13047c382d110be16fc1d08c49058e15b20bcc2ff02f21efc1b2429393922ee20bcc17916e207560dd8a1316d105e670c82ff16de2c6c5b2882916e23d8c5268bb31486367c09b8b690f661a8450985650fa21f4c448881f1772123c3ec828906820754000873102f2180c2ff88950e421c54482417985fe3c947818ebd1a0613a46c583150da60acc356822f03962d7439a89530916028c28088f31a2e2d946f689ad1d663b1c30085790f163c2c31a86150d82293450987d30fa222445dc87d9131225cc49f86ff10522c6c4348b2f1652238c7b980f91f261e4c2e38a21144e127419c877d12821b140bc87570b9504de4148b1b16e229344348a4316de2d9425a8b6914261f443e982931122207c5dc848f17e21f642d183410e020c2c09b4293963620a43e887d311222ee43e1828905262f8c263413797ae04da278c5ff0c06225209bc13707810bfe5b482ff0376284c5b842ff85fe2dc21c7c93f10522c5c526806b0d42290c25e843e85ff2da45b08b6f01b612d409f893f10522c5c526806b1486211c16882fe820b22fc36a40f990520e3c08280f9118e1bd42ea4317896a0c5a082c38f020a1efc1b2410596e2293427882d1020913c62498abf16d104165b784f1091e0edc7798d0309d2362c18a86d3045e1f246cf81cb16ba140c0dd8b71149a20a458b8a43056e3d8c2aa861d1ee60e3c02d8f030a462da4753893f0c321a8431283d510b608ac1998e191d7a199428086ad150618b459f810511e63c2c3188f1d063e18fc27b85950b4616a2291cb6f09e2123c1db8ef31a0613a46c583150da608bc3e48d9f03962d7428181bb16e2293441482b71ec6155430e8f73071e3c0c5b28ded11c637dc3ff832116d23a9c49f86190d421cfc1d986310cca041429182231e16168c78e89d709ed148e0dd87c900b62dc4350885b157e0e3c5b288e3076e3bcc3e987d1149a20a458b8a431ec63dcc7818665020a088c7858f1d063e18fc27b85950b5208ac29687f9030a16dc41d81e3157913de7c98fbd10ce3c9449644f185a20e3c5b882b70fa61f442788b650cca0654526881f0b4606ec58b8b69015a2afc3508915058e2b741b844f196e21f4c3e88a4d11220e3c5dc8b6916e224fc30c898b0fb10e3e1c78b71149a124c55f8b68871f1f4402d8b6f10520e3c46380f915c21f345b28b71080e14cc20ec7050e12077a1c7c7c916c22dbc25a8a67037620a406d8b71162e2934521884705a20bfe5348b530d422da215cc71f071d0ab670282ad1c050ade15b81b900f701ec5b982b7037630045b442b7883a2dbc03d82b7100a016c5b98a4d0632176c4008943092e2da430c87ad15350ade20e805b16de0adc5588466856f0bfc1db8b6f1de601ec18c8f0316e63dcc20e8f251a0613a402d84e10cda367c6d3876f0da6199475e822f1f7a15547c9834b1b16072c5ae8b691d4e1a8428083d50456386415c8b3f1ec60ada233c6810e5d0bfe03d8b73149a1074233805b16de138433488910f0e06bc17f8b6888cf01ec2ab446589e62924229441d883a01ec402898716e629344c8861916d110762328f25083a19b46cf86651d7a2dbc5b288e300f62dcc58b88291f7a016c2ab8a4d0632158c42d822308ce293433481af11221e1c17f8b6888cf123c53a8d1716d23a9c2808abf0a923c0c1db8ef31a0613a42aa8ded16ca14dc30f8da70ede1b4c15986250c5a0ecc3188f73045e238c6c581cb16ba37dc0eb8a8309e63c2c78e89a9095e18fc5b285371bda340c7b1892b1ef63e2c57d8f871eee3d9c1d8879717023b1c7588bb70a461802232cf25083a3af45b288e300f62dcc4148fbd1f260d2c2ab831908ca2da428086a11e060edc7798d0309d219b46cf8da70ede1b4c15985551bda2d9429b861f045e362c0e58b5d1bee075c190862d076618c433282231ee6119c4a984f31e163c744d484af0ee23d8c49544679c321cd2232c9c713920a245098b68883b2dbc5b080db0fe9103e5b988290d0e31a218ccb731052214a188ceb11d4d088e1118b6485433a9c06983190f150a3677983b715250a2e4f38a4b0d0a02742328418849f104c5084223967e21d411587f90b6d04be7c18f850d6621d453f875880f701ec1218b6f0ba22d9412f8b6f049e123c5b4893f044604bc03d82450b32284c0cf854f174e06e453b80a11835097e14786d909c62792127c07b048601ec5b7812f044617445b2824f16d2016c12f824b04ae0a3c1f187150d1225ec01b86990f26))))) (q (q (q (ReplayFast.packedGroup 6 0xc5436982b316ca14dc6f6822f0f92367c0e58b5d1bee075c75e8ea71506155430f832104c21404479848f1f7e3e4c3d283111d8e2e047b18f2514f612341e885f51f0615b40a8803d10e104de68b8f251c3203e61db8f030c622da42808ea71a060c5411781cb16ba37dc75e8fbf0f4a3ac47638b810f163c2c78e81ad167a171c4d68963024225047b183d081db1dfc5bb40eb8f4624ba05ccebd12a61192049cebd15063bcc78184651d623c2c7638f1d035a0f2c5c0895c80530b945058bca804f00a409b899d16c22dc42ed8195067e15bc07380f910522dbc258833310c202e404986d7077e125c01383d48127024c07582d70dae1b7c4c0898f15661f02075c0eb11ce1f245d0848081d715bc11081bb14262da2049c0e3090101963de8b6e80c32dbc06d8b2280632d8406d89e08053079401487bf06c900a65b481e5026e176c0ca80f9105200a446388970dea2dbc0a98bcb16e22c5c5268abf0d42088461284bd0d1a0c5c01880b3087a132410d873280632dc421f86850992001419b8c6d0a0e02f428f895f14be16ba014cb69127e00a455b8b7080532dbc2478b69127e04dc07c802904d602cc2248a5d013a10f41a084c91336264c139835715122dc43d08b171906106a014c1bb0fa61f243e88b6f091e2da409b85db032a2dc452686a101262da45b886a1157e293458b8ebd0a02362c46b85551a060c54369861d1d4e08bc3e48d9f03962d7428186250c5a06ec3e987d116de07941db8137032a3dcc07c8f0305ae38643568a8311e618c40be868500520f540188259056a018407580650df620ec0c2818c80cb04dc0ca8b6916e21a842ed8ebd1ee6079475385011b16235c68183150da62dbc3e887d3037608bc3e48d9f03962d7407c8b17149a0b5c0be8685157e00a41ea803104b20ad41db85031c321ab45418f030aaa1874312862d11e618c403080eb0a0e0cf441482dd0db201940c6409384423094342868d071e024c25984a901420832032c48f03c201941a240eb96e215b409b8e1905ce0b7c5268b171ec6362c46b8555076e176c7c98f0309ea28d403b851b18ea03242b28b0307423bcc16d80eb01da07bc5ff80370d123ef451d406196e215b416b86a1149a2c5c7b181bb0fa204dc2ed81951ee620a478187b10a1a28d403b8c750aca242c779828913d213cc13382dd1e1607bc78e8037063e085c31f819309ed00c61db8f0316d2140475e8d8b11ae155468183150da61874753822f0f92367c0e58b5d0a06189431681371c321ab454188f30c620b9468b8b710d822b5449f8a4d0e3e2afc58b8f6303761f445b781e51ee603e4414801900921e3c14d8eb11d8e2e043c58f0b1e3a0c7c01880610056000c17382df16e2123c2ed84f50192105c0f580e313d2291c48582db10ee147458141eb80560b9416b8b710d3a1a3c16e81751192232c4fb8a390e2a06145bf8629040e16ba030cf830c7e13dc2d3843a80632da43e4813716e21a840ca81bb0062000c3608ad5127e293438f8abf162e2dbc0f285db01f220a43d8850d082e0184071891080c3012417282d7091e1a7434782dd02ea23244fb8345147201845578bd482fb176c00d8021066e31b421f8507099231d436f890b13d100a616b8b71162e176c0ca88290d0a0f540f581850b5e20ec13386fb0d3a0b741c58029006e096451a817d17be141a15cc8e3140109ce54b8aa11325086e3aa88ed0531083620f841b1496207a0f2c13716c202ec172819516de12d421e868d16e22da449f8ab70d420eac0dd822083ab03f407d81e503de28541064137826e2dc41a541798962120209bc137149a2dc209bcb6f16ca05e409b856f118e20a44fe8ae316c22dc458b8a431072075437b8b69157e124c3e88289174a29c4485897d15d5075634685d50b9a0b5c0dd889882cb1eac51941398316141a09bc179067e2d9407c88291f2638645b88f63162e29345218b6f096207cc41c8435017a04dc24784450d1a05945b88a4d10522c5c521817916de20e409b868d067e12c421a8e190ade016406d87fb0d7a075409c821b1132062c171815282cb2d8468b88e31766367c13984a102ca038c4b088f50ad223244c08a390571059624784b10ade12045b483bf01061b040dd898f043e216c4af819104b2059423087aa84e73c941db8f031de6362c46b8d03062a1b4c15986ad091608bc0e58b5d0e6a028c1d986310c2a0cfc2b78f731bda2d9400988630b462874381878f110a26b44a08eb30c7e25247858f1d135224ac7bd8f8b09aa09cc1828b5709823e1c7bb8f6707620f2c06942e385b22f920eac3b71e06362c46b8d03062a1b4c15986ad045e367c0e58b5d0e6a3bcc5b28ded062225247858f1d0916028c1d98631108605e45268829162e290c02b8f931a32033c4d68fbd1e4a06b406983ca826f2dc45b2817905d62dc45b28b6f02f2015c5268829162e290c17180cf1766075409b42eb96c20a4c1718a4d00462da450986c1131a1f62171ca4d1366271c4e4828914262da2067c33f173e036c02c84b10ade004c175868914621eac50e80cf11b60f6448783eb07de0b8c1e984848617296c52c8bc485ff340c18a81cb16ba1cd46f68b611a32210c18886010af105e60bc834b16e105e60bc8a4d16e105e65b2817905fe238c18142ff85fe0edc7818ef31d7a) (q (ReplayFast.packedGroup 6 0x3ac5b741219d4e2da475e85010c1d03ae0138b61091e25d2011cb69007a011407589a50d7d000e5b78027029220a40018023031a2d947b18b71076e3c0c7798e190a6e37b46c588d70aaa187c753839502421b4c15986ad0e7e0ecc3188ae31a062da47b9822f0366052401388290006008c2478b71162e29345218b6909b6253406c82d10b7e217c374825d018e027c1d0852d18ea1dfa0d9cfbd1e4a20140a986151d7a345c0db418d8006054c5b0410584b20cdc0df402382922da45b28105052603cc1858b71122a2afc0c68b6916e22afc48a8149163620a40828b6505260c2c52180f315c6238c01385630046136c536813d091e2e3c1248341000214142878197032216dc39084f111dd063609e881e820b052458d8b690006009c2b18b6510522d8425a80db027e2dc452683ab10d2290c2928b29165e04145b484db0f9613f40c68792820b19fc53a89c9138e129414485590f2604141c1418d934e191a001c02716de06cc24789751a2e0edc7818e191b16235c0a48829031a048424586d305661ab4753873f1de60ecc3188f2516d22d945718d0311c6307c7de8f73045e158c6f6853916e23d8c25086150bba07545b88a4d157e2c5c5b78b6510520cfc258885110721e6c381835912c22214422800303c5075675e81b78a020eac5418d9f09e6072c7858b5d1e3a1cd44d48eb1125632247bd83cb0c8a0ec416a8819065e3e0c7c287df0cae148449189c2836705240c68b650526009c60f85630616001c4d9418d96c2009c5b78be9096a036c240417d9d6232220bdcf831f0a1f7c290892282a72dbc06d87f482932dcc0a4802709b617441474149804e2dcc2fc8b6e80b7016c336835e8277151c2514139903a238c16e41218cde0afa08fcded175d024e096831d16ba340c3548a651b3d01d64ac8906804f024c03a802716e6047c2b7833f16ca27b436b8b71093d047e0498075004e2dcc639801316c222ec33e4093804e2dcc04985d700ea2dbc0738013067e138c07cc4b100ae29ba049c22f1b1601d40138fbf16e6024c00985d116e23d8c5b78f25096220e40f9811f004e01d45b98b6f0962004c09d8b6916e2024c5b280f301f206ec26286fb113e10a460540f980ea009c5b98b6f0ba220e42fa81f30be211345b2809301e6362c46b8e1901fe340c18a848b0da60acc3568ea70e7e2dc45b48abf00ae2c942588f251ec60cfc2b780131ee6238c40e8ded045e3efc7c98f03076e123c22284091016085c2fd82671176250c4b884291a2e367c07c80ad0d522d7439a8eb10f0626e431886150c7e219c7c58f7b125626a478e8f0b054226b4090878f11de04e209dc863091d047e221848f10c617c42fa8e1911ae2d9407f8d03062a1b4c15986ad076e3bcc7b985550a6e37b430f8f931e062da47538395023e367c39f81cb07662d7431887350c2a114c7858f1d135224ac7bd864510ce3e2c05087490ada00f4166411f8f921e7459980fb949e0f9a07ccb65128215b42db80510ff903d63c289350f1503ce07980f50fa62efa067c01f003a005c06d8a22812701d40138b7316de17445b08057019d01d65b48075004e03ec07c893f0f7e231404986db059e209c44f8b7081272dcc34186d7158a24fc3df857309762d8405d815301c6024c5b740fb804e03e4375409396c217d42f884b5191901d609d8b711b16235c70c8ebd004e3efc5b98f931e0603ec77983b716d23a9c280893f01fa367c15f82310c5a0ecc318807501fe226c0bd86ad1e4a024a03ac0f916de009c03a8b7281f72dc4592813b0d76231c5b78d8b11ae386407c8ebd004e2dcc03a814901fe367c15f823111361ab45b48ea70a0228a408f873f150623cc7928ebd1d4e2dcc0bd8eb11d8e362c46b889b0d5a2a0c5b88b69122a3c0c5b88b69157e24fc2808f6316e6175c7df8f9317020f4459f82430d020b442d680fb0dae0b1a0bdc22f1b1605f2075cf6301d62dc209dcb6f01f2009c5b98b090db21a0434440fd8f922b645c240fb837606dc5fe8aad0d120d6a075cb3f01d501f646b83150da620dc2818bb31b3e04ea03ac1950bae2d84270836305ca02ec25a8053044e1d344478695054601f403a817b0c1a03ec07e81d5037607ba0bec26500ce1aa43938d1682a72c2c1b78726826f27a453e40f996e22d9407c8c7316ca207407c8b6f0f5e009c5b985d116c212d43f18c6b103a1efc4628961091e29ec050848d0bea193c24f82d70dae243c2d68271062e1a1412b8255031604440a881b281f32dc41db8b69157e3af470c8ded16ca14dc6c588d70aaa187c75383950a0218b449f80f9118e009c5b98b6f045e174440e8fbf1f263c0c5a68ae31b3e0afc5b08d190d521b4c25a8c6b0fc62d7415986850e6a1ab44a98eb111e63b1c3188b810f163c2c78e8f25035a0f2c0928b2514520e8c52082510922061438289f90376173207ccb7116d2140475e8ded16ca14dc6c588d70aaa187c68183150da60acc75386250c5a08bc49f8137170a2b646cf81cb16ba37dc0eb8a8311e62afc2498a51149e20740138f931c322eec68c8f2501f104de5b88d8b11ae340c18a86d305662d9429b8ded045e1f246cf81cb16ba37dc0eb8ebd1d4e2a0c2aa861f064209845b4850111e6009c7c981371c32009c5b985d116de12d43f180db16d23c0c6c588d71a06) (ReplayFast.packedGroup 6 0x5ac18c802d1c32127c49f8abf08e60afc6c58d9f091e17c42fa8031168a212c55581bb0196345c354826516c228f446b86d3106e1ab46f78ef30a023af4118862d07662b5438f81950ba63c947c98fbf1d4e04847588c891dee3c346178637035a19642e38f6312aa3e0c7c287df137a147c54085210f1e0bf4681805b0dea1b1c41783fb04861462065c1950ba60b94621873d11fa014c07c868901160c3c3dc8b97051602140a540af96de000c0b58319005a24fc55f847315561f4c0dd89f1109600c42fa85f1091e179c0578b6101fe0b4458485bf01421b6434487150fb60ff46278291015102be0ca80030632174c5b7848f01b60b94621873d11fa014c34484bb12762e5c515828b095a02bc07f8c8c80632da45b7800302d60c640168e19093e362c46b8b6500ce1b4c15986ad091617d42f88ebd1e4a123c7798f73045e3e4c55f8501127e2aac239862d13e21f4c6cf83b30bce076c7df8b5d0e6a02e47538eb119123bdc42f85bf01420e8420c80c31ec621dc6198f83033a03a4224842b0ada1484018803d01fe0b32016c02d16d1019e6c582bf025a0c5447081c11a3100b65b7800302d60c642478abf127e2d143d68ad902c6019c0db85d3032a04d45b08a3d005a000c0b583190ba606fc1cd402d83aa038438a80cb134a00b450986750fa21f4c218402d86b600b20eac00316c228f40b5831916de06542e981b7127e123c0ea8a130cea06ec3e8828913d20e7c36680a10ad2225405282d703c907562e9839a80cf058c0ea8d8b11ae15540b58b4515b20afc369861d1b3e140475e8f2516de000c18c8ef31ee608bc7c98b65056606fc7df8f6303c62d8468b88e30d522d7409d83210c5a0ecc753812100ce3ac464486391f063e143ef85d115021b1c12f41e585322ba209ac1950ba60b946218a7b15ae152c0458025026a1a54344882d037e0c1a033c0670de5078e5b7848f16ca01ec25a85de83b71aa440481ca80f705ac5b7807b000507061818d02837f284c1e187d10fa60e220b1c00306321984121816b16de000c5b2807b02d62d145688ad500062dbc3308b65048a2c8458e893f157e123c2ef84c9096a2d8447186d10f220adc15881c10dfa1d6416281be80f7036c07181630562231c03d41d582d6127a0e0cb610da2257a0dfc3610b0e104c64d8a0082fb2da4753817c82d72dbc0b580030bf20c620d9c7a70ef105ae0b5800309b60c620b5c003063205ac5b78ae516d20ea40d98b6101ce06e40db856313da0d0425d85d3157e065400181c1147a24fc5688a9f15322b5456c81bf019622fc46489a513422dfc20b8a7f04d616ac4f58b9712161e1c4f486908293015c0a441c1947a0dfa0dfca9f059d06de42c82b683671f145b7416b96de000c0b585f906310686418834d032e24ea0b5cb6516de05ac0d081b316c10686247838082d72d94001815316c206fc0a9800316c22dbc2478b69127e070407186f50dfa283c15b837706ea068445389e516c22d9440e8b310f3e05aa0d0cb61147a2d9447186d10abe283c1ba8377091e20742c181b7140209a40d08b5f106216dc23088830ec20d820e0c00316c22d941588ae3056d06fe20786690dfa0ac20dbc67513c906d60618b5283672dbc24788e306da000c3bb848301c603fc15b82c882d72d845b282b10df6038c51e86d112be238c40e874505ee0d844cd816b0ec2248459c889504d2025c5af412382461d1a0d1ceb119123bda0a3c0370ce1002e68184e91b4e2e1c36982b303962d7409d8ef31bda37dc5b285371a3218045db80b91d7a002c30f83210c5a0ecc17f81471a0626b42e3418d80b22d94172818d16ca06541a7418d98722d940a481950ba615bc0da824d13bd0526344833b042d051e77b86591e1a30bc31b81ac828b3d8c77b89550ada130c0a3413b96ca37b429b88568257231c28883fb025503de37b80f681f32d942e981950d2a14c405380790d1200ec05240518ade014430b8a9105ae295a075cb270d5e0a24626894b1709034646386bb13aa1abc14485cd12ae068c45c40cb8f52266c1a087b8816b15bc5b084b9186e0cec0ca80b5074e07e45fe822480b728bc2ac40298fa20d1c3ec402796c20b9405d80db096a05440a2400396d22dc40a480030755001e17385f680072da4013800317e6001c26f85390a760e72003c02700062dbc0a48bf3000e00a43e38928800f000c2ed802705560d040ca8563126e2dbc07580f902922dc458b81b9184a016c25e81c1192209ac49f818d004e06e400181950ac62dbc2ed81c110da3244135813b000e032c0a489c713922dc40d7893f01f22c5c4148a4d157e0a242c482cf033e2ad410888bf15a206cc0ed881701a2319a0d9c9c1103506362478359013a10f420d84c907420dfc4cd8a8b0e160d5a068c2070939032e2ab8b70800f009c0dc800310da08b411481950ac6176c64881c116de17dc49b81490be6113c0c6843d095211a44f380cb01a23124003887a831b009c0dc800310da158c2ed819519222dc40e0826b0aae04ee01381b9000603e45b780eb00b6158c2ed85f705560d040ca893b126e05245b88b17183e24fc5b78abf045a08a4247813b173a1324254899b0516245c1ab81af0b0103e65b7802700062d8405d84b5186222c2075cbf30bb60cfc07384df01f1000e0a480030a92))) (q (ReplayFast.packedGroup 6 0x4e002800300a21f443e9810116ca01443e48003000a1f443e9834703762dbc0058be7128620745b48abf0ade0c645b080db00e611ac009803d008a2e4435f805b16a60cd4339897d092a099c1a986cf15be1eac456834d1209004e06d80130d261eaa039cb6f091e2fc45b0405196ca01440b58b6900060014593894301e6227a033c0f3113d0146005894302d600145b48abf00a2011435f8b8512f9016e5b0814d162501465b7800b128605ac0028b69122a2afc5c28051093217ba028c16b12862da455f8aab0dae2d945b78b6101b6002c5f38003103a15bc18c80510be217d402d8151097d016e0a1810e80a32fc45b04031800600145938b6f00ae0c6403c8695032a174c59280df01c61c543908c3917fa20ac0288a1704d2064c0c38341030a096401885130fa60a242148347121a179454783f080630b5c5304027851224343e984290fb231d4625402381b600c2005c003000a05ac18c86af0046002c5938289004e2da455f893f155615cc44f86d713da098c37e851305ae10cc19e86950601009e001816b0d5e2c9c14480f30852124c55f8b688017000c18c8b6f0046002c0138b6f16c2123c5f840278bea17c45b080db0ba612d439380270b9216843bf869480172da4001816b06322dbc011893f01fa2afc5b082e501b606542e98005055e0b441208b090dae1a240a3800a80470014001816b0d5e2d9440e8023164e238c3688a3d05122e840cf8b69157e24fc555889f14a21bf433483b902aa0114335402396de123c5b7800302d6001429a8b690a023af468184e90aaa37b45b285370c3e08bc0998b870da629e475386250c5a24fc07e8d9f172a2d7409d8a8311e62d8470c87351d62322407a86331e4a2afc06d88431a320abc7df8f731f26008c5b4893f122a2afc40e8b25118a1e341aa812316d2245455f893f06aa23141688b2507d21b245b681190cee278c0d440239b1626b42e38ef91e1a3c744d484af00460fa202cc3b30c6500c627280b4805b153438685188017124c42581bb0a962e5c0298688800b2dbc00280590016000c018831880172dbc0028e19045e036c68b838502d62d8407180591056367c6d38b8716ca1a946c581db16ba1cd477986d305661ab4001831901fe002c4a4807301460ecc0168a4f1a06131436888e3103a15bc5268fbf1e4a123c7b98f93147a01ec1588a7706ba15c423a847704463d8c6198ef701a6016c3c780c110bd01660168a4d0dae2c240018b6f000a036c5b08a3d1c32038c0b5802d149a3efc7928ef31ee608bc7c98b65103a238c07f8a7d0e820d7418686e31a0623144648d9f00e62a5c6c58067046e076c03e812f16ba1ab439a80b901460ecc7b18c331dee002c6448b6880173ac47534005805a1b5c00580e716de000c18c800b0ade00b45288a4f0dae123c5b2805913d203cc5718139098a10a41338005002619f202ccb65103a002c2b7802d14a2293c5b08059118e22e45de855d05120644133867c80b33bcc5b285371bda05ac5b7800b1042155430f8e1916c23a9c1ca822f1a0604cc5c386d30566210c68c881d08b204ec39f83b30e6a3ac4229888d128601640168a4d1f7e3c942478f93075a03f43238d9f028a034c4d68d8b0f7e193c050891105ae07640e783c0800b2d9436888e3103a28f415886e302b229dc378866304b200143b181a080b72d9440e8ded1c322f4c6cf89ad1b161efc48484a6801700b452686d700162c245b2400b96d200b452686d7161224fc40e802d14a2293c001800b13d2238c51e8bbf0d1e04dc54b88c9046e1e9c0d28b2b0706281c444400b800605ac70c8821045e24fc07e8d9f1b4e2e1c36982b30d5a3bcc2808ebd00e618b41d9881d005a29347df8a51149e3c947c98b611a32210c00588b9177a101c4ad87af152e0a241fd8d8b0f52024c5b4805b1d4e2d9439a89d511ca3ac477983831ec632244a489bd12d9002e5b0884316de000c0b583191c3208bc49f80fd1b3e14040168a4d1f7e30fc792848f1f26033c0058d8b0f7e15cc42f85bf0142244427d8419039e06d203cc4e3067500c638a80e6805b00b42b78b6f00ae000c0b58319091e00c45b285d316d22afc49f861908e6124c0dd8c21012e037c38a81491872285c126818700f209641e283af077a0f1c173823308f20f542f884d90515025e0ca856f091e2e242f885f5015e06542e9856f00ae123c1b583bf077a1a541ea8a170d12025c05580a50d0902be2f084ab07920f1429e83d50a160b7c160828a814f1f3c2494031806200b40b5800316c228f45b7848f11c62da407980ff157e24fc30c81f713e225f41588a0101c6242c2c5804507d101ee5b7848f00f61d72018c02d0ade2dbc02b8f25000605ac18c8ef3045e0164446818d128613fc24b8b691d4e362c0338d9f04620e9c55f86191c32208436981db1bda27c455582b316ba06ec3e986ad0e6a216c2f3873f08a63ac47df83b302d6000c18c8b6f00ae063470c8b69157e250c02c80db091e08bc7c983ad12fa191c01880ff01b216fc62787aa8063210c7798d19028a034c4d68d03104a2baa016cb6900620654001816b0632174c5b7802d0bea17c42478abf127e2d145558473109627c40dd87d3015e032c5b08a3d01f22c5c2d185a50cea029c64289e905ae1b340ac843081f308bc0578b6f0006) (q (ReplayFast.packedGroup 6 0x29203ecb6f16ce01f41a58b70806b0ddc0e1803480fb01f40f58c2916c2123c0de80a116ce238c05f87db05b20dca05fcc2900fa2d845b480c116c607ac5b88acb091e2a340de80a116ce238c2b181dd16ce2da436d88e310f21bec5b8867901822d8c0c5801d16d22b2c5b38c2906e624fc16c88c1119e317c05f86bf0b160e8456d863d03fa108401341dd86b20dcc49f82d91182233c62f80bf0d7e07720f5c07d16c2038c43c41bd80fa2d9c3518b6080fb12d406d877280e701f403985371bb203720bfc03d0d8505665b7833f0f3615846078a1c8277054c23d847909920dfc2b4834110990316168810b0ecd03065b48b6707562dc2056c0ad127e2da2056cb6916ce03140718aed15ee2be45988c290bba04ec5b18b71015a1fc406240ad96c22dbc4718bb1174e1c5406c8abf0e42212c3e887d300020cf43bf89ed0f6209240cb823f0d960e1c0bf80ad11de22742fe40ad815a0304536413b96ce03140718c2911c21f2418640ed800204ea062cb710bba0314103871d037a092c5af40c5814230a457c8af708222cc41688b7115da17740f58b63000603140f58b6301422cc41688b7115ee2dbc2478abf109603b45b3815918521bd41ee895b0e2e1c6405f8653018225aa076cb6101d631ac0f940c596de123c36c8abf0fb6212c0768b79074207e450c8337018a09dc51842078f9e2ada0fcc7db022209643f08967067a2dda076c00311d624042d380ec83e70c6c5a941eb96e20eac5b3407780ee0f920f2c48f10bd000e0018b668327287c0c941e389ae196c27941939d4e064a0e0ca3f0381076e02c82810c2a26a431f8a9d005a06cc0ed41cd96c2036c0e641db80520c12027c855087a013c02e8894836b00c40da80e4835b021c01940a59e060edc2434051835a190c02880a5060906d67b187d4814b00c40da8f63014906fe1db8f030fca135c0df4141828226ac44986dc83b32d9c46c88c30ba907565b086f5081903464d480d0839f37bc5b283cd00f907063bd81c081a312bc06841bf82de2d540df41c18c2a26a404a41bf93523c1c25788d101a1039e4e78a84812b2a7404a805b0366039a0c6c18d149206420ccc3b7033106ee5b18d9f037503465da8643005a0c1401480d101c906ee1178330836f21241c288dc80a33e3402840e59f1a03920dacf8d099906ce7c580e4835b3da47bb41a99ece197a0d2ceb30f0500b67c9802c80b73e4c02d41a191e618c20cfc8f30c6506663178632832719243c541918c923be20c6cb811df104d609a8b728197136c065413382662d82057c321015d06263e98aa881ff2d9c07f86f9093d061e4b28a7c82fb1d4c51c826e82df3c0c1db877a82d7171c0b1cf030519055e5b981570b0905665888ac9116d04fe0c4813e817702ec2ed82a282af31042be415596ca272c17d8388829729444f841478fa6251c55541458dae29344504143876e0a0209fc183054d014e029873c82770ae45b0406f802e01ba01dc27900760a72037cb65003e1adc5e0806e82731bd453e413796ce1bd407f40078ace001a09ac83f139a1612099c6f511c615aa097c2290596055a07fc8cd0f7e0dba074c2bb01d103e66ec80f91bc236745b18d8b039603fa095c93f01f9049610a85ea824705f477b41199ed2046207acf8b01e904667b986431eee3e34028830508de00c2087cdd90e6e21d45ad88111529025e7b480968203136c4a640ff9bda37dc5b287a509a623e207cc4e9042503de7c58f671eee03d604a8c5a813b0274224841a81e728f40d940eb96c212d409f40e780620c12072cf9309a9034e46f88f116fd03467b187d481971b5c49940c18742217a05ac2d70b05024e7b38092815f3af43168a490e7d02ae5b48ea70345029632e8f88812f0cb47be409592561902049c92b1ef901f62aa861e80f7186c30f40738aaa1872033c61b0c39016e7de850880a33ef430940319f7a1842016cfbf0a1100a67df8610804f1774563402391d22dba003c5d9000d004e08384c680170a5c5b240058a8e0a12001cb71000600140138b27001601445b4400b8016009c37a816b00060c6400980ff000a2c9c0ca85d3118e1abc51e80eb0512008c6018669005a0662013c0030632004c0ca85d3000a002c5b082e50d5e009c014894b10fa0a7c14480f7017a0a5a014c16b000a002c00980030632174c0ca8b6105ca2da400180270d5e00a441380f7017a0a5a014c28903da227c4018510804f207406840238d76231c5928003063221f412485d50f0e0b5c1a4401380160014001816b16ca20744ea8b69157e2454095893f002610a44f8401396d228a4592873b024a0d1c1a8858c8017000c0028b2502d60c645b7800b00ae15bc5b48abf0026065403c869500462c9c028803103da323c3e887d3068e174c3e9828918422a5c0148027047202ac3444051928e29c42148787163d008e03c805716c2008c072401396de123c0018b6500b62da40028b27103a002c2b78b25063203cc214801314e21e1c2de8b93032e10da009cb6f000605ac18c8b6516d2016c002881d11c62c9c0798429049e01443688013157e002c02b8067051200a4000891d01b21c842fd821709921a4c04a8045112a1afc3ad816f0d71016e5b4893f000a2dbc5b080510932004c5b48915157e002c2b785c3067e11c2028c00b150e) (ReplayFast.packedGroup 6 0x2dbc5b38b65106a013c0288b7102022da42688b63000616fc24780a1083205ec42f893f040e03641688023010a1c84170832506460bc41bd87f709021a3423f809f06f200942d285f5078209ec129808105dd00ee2e883e080472dc40768b650ba6008c5b4805116de2d9c0958a130d822d8c61087b9000630dc03c805702920f141de83ed16ee268c01d402381da2d945b4805116ce1b5c2d184d116c601e4272802281db2dc45b78b67106a013c5b48051127e29340958abf0d8204040a5814716c607dc4be898f0006123c409885f05a202841d0813b01b603b4390422385a22da45b78c11057a07aa08ac1151762042a0a4c18f0291086e4758b06825324c40944179814205e20a9c03716ed040658a8a4d10d1014605085bf00a22dbc2478419183e003c08080df07ee054c60f8b6f001e0dd445a415388f2108c21085b516ee00045b3815316c2088c10d8b65009e249c0cb829509cd040660f8b6f001e02842df8051091e106450785df0dd2108c21285b5018e0fda028c15316c2086c5b28b6711c620d4111804f183e04042d3859f0ac62dbc0078b770f62014419e8c0d08122132080cc1f020105ee0bd841882a7307c0a9422396e22da45b38b630755031e06f85c0801f003c0088377018d030647580c084432384186419b8336150210dc24309b6307c4a6401394aa18ac0094027832a009a10cc39116e508564ca8b728427118c31380890dc90846168818307fe10444fd403f87da0b441e7803e841f036c16881eb091e0c9a086c1170eaa043201ac0e1006907f634282d1037207f2106c22b05a215141fa869b054a0d0a0fec9f303f107ee06d831a83f30b440dc840311a907ae2478c5c83bb123c070803705a2028459a86d8839b123c16880db01420c6c5b6839704761b243428b7504b1070e00f803e837b1b5c275408396e6293404141bb8e320dba09dcaeb027506d67b9805a83432da42808ebd1d4e3c0c54181a1076d067602a896704fe118c2f14191941a030c313417b8186217a0bcc0c110bd05665878b728277317c2c5410596e6283403640eb8b7e1062074cb730afe15ec12285dd009e01ba060c4190fb625a4445409594522052041cb73009e26ea036cb73009e3202010cb6700422d8c41a87c916de2e9c056808316e100861688835009e00846168a4d16e1008600180a111d603ac0368b6f091e20d406080e9009e1b5c23e841501121c84010879b012a13b2075c003014224042b7818b06e103a62c7859f11d5030619f80c081cb315448040c18006062c2b78a1d0a0e1b5c0508835009e30b41688900816f00ac08b40ad82f22dba053c0b902de26a409180a5095e016a04ec0e904e9016e5da864300b606d4182409589de0ca4170407d855a2e0a028c3751271013e5b8805116ce2dbc0608b6300fa0b445988c290bba254402785630372025454f848f12ea2d84471809d0806056453b8b690a4e14ac2948a1d0906108409d409d9e4a17746148b31018201f45b78b6700a22d8c4a8804f012a02b43e887d301ee3d8c1db8f031de6000c6ec8e191b3e0be415f82050fd61ab41178d8b091e25d468b86a90282028c51f861516c20f744718aa7153e29347b9809d16de123c05082d10e1e05fc1ac8839141a18f41d081ab0b560fc40fa82e90eb61e5406284cb041e07ec345409d8a8221cc42e86c51bda38145ad8a95034a078c0b789a9153a0274224894101ea3a9c05f87d4813b1b1405e848f01422cc42ee8839141a18f4426843d07420d0426481ab0b561dd40fa825a812b2d8c0dc856316ce2e9c18682d711c612f40e68b6101d6243c5d480b7186226dc082404f96ce29340568c2909261f4c3e880f700fa2dbc5988f251c3203045b180031bb2367c17c82bf0fd61ab4102822f1b1602b47818f731de60edc7b1804f16de2d9c0288b2f165230a44ad809512c21c5c38c88d3077502560608b6316de123c028809501d602741ee83a10e2e1c641cb4095966203045b7848f16ce293424987cf185201444ad8b2f165217740538b6107ba1c5c38c88d30775013e68181cb0282028c51f8615009e036c5b08d17012a26a43bd84531d4d02565b180031de62a7404a864302f6016c0dd8305006203943ea80a501ce3a9a0adc70f02fd03de448867e809f123c0508ef305a21f6c44a8ea708a605bc4d480951f063e140ce856d0a3a3124027815d02b6171410c40a781420b44423831b0ff606f2028cb6716de03045b182d11662177407180510dea22cc5b080eb096a2dc4050848f0ff61dcc423831b12a2029c0de405196e22dbc5b38b31149a03045b180031bb238646cf82f900fa0afc10287eb0d5a08bc6c58d030396050405180e31e4a0b440568f031ee630a42ee8b691d4e140449f8abf0e26070c5b08d170df61bf41db80a1091e06843ed8c5f03d63bcc229816f135212bc0fc8f0316c6000c6ec8d9f05f20afc10287eb0d5a08bc6c581cb0282028c7538713076e0684779845302de3c944d484af16de123c050879b1d7a3d8c3f28a9d16aa03dc7538963089206ec50685c70af606440528bb500a207740b140f7814a15b407b41f9829609247b1809512161f7c2b687e90b1507ae5b48abf0cfe07764e986e0838729345b18abf10962dbc25a82d1019e29a44238773040e2d4a0decb6316a62b3442540bf81ce)))) (q (q (ReplayFast.packedGroup 6 0x99c10b8b67091e0b44050804f010606440b88173010e01945b0819b11c6056c2a0403f96ca37bc1e6810b007e1d3c3d281a11ee6029a010cb6900d62d8c0018b67157e08dc24780ed028e0b44050804916d201ac5b18003091e004c168800100422d94202827d06b10126144821900b62da40358b63000609443d68b6701da2b3c1038abf05a20284024835913f602a4200813f0b8a0324066405b96ca013c01080f703220c4c043802500ca2d8201fc0ed130604d413785dd032a00fa010cb6900d62d8c12887ad16ce03b41038013009e0d9c036819102720d64346802103160b8403480628093060c1ac822d18a618f2009cb7100262dba01dc16f076e3c0c7798a3f135212bc753816d1ee6070402d810f017d004e0768b6901a603b45b48abf127e124c035817716d224fc03580ed157e124c001803701420384168848f022e098c04f8109020e242c01d805d16d2027c076817901420b4424780e1002200345fe893f00d6093c3d68abf088a07cc34680ed0926004c072890b009e2afc12787ad127e01ac56a8011001a2ff401b80a101c20b4424781170db2052402486d9006e0b440c180ff03dd012612c803900920b5c1ea821f15d6065c092401380262d9a0bcc06d16cd00ee247822d020a088c3ee87d705ea00ea0bbcb67093e052c02b803100520c245b283cd1bde000c6ec82bf0e9e075c0578d8b16ce367c7b98b69127e08bc1318ef3076e01d468b80130d5205e47928b5b1e062edc51f80a681a72d8c613893e813f013c5b48abf049e1eb449f806b15aa03b4249871f002200345fe803701420384168848f022e1b64131817702ae30b42c48419013e04e40ac80e508960f7c06987d116cd034e124817102e607cc5b0854101a62684512817c81d71f2427c40b78a3223b456940918b7e02dc12680eb084607140488478838b09342118b6f0e4211fa075c0eb16dd009e18f802682f702842df848f02f506ce5558abf16e1042e5558c211565035e3c4871102150266168822b1731023e125808f01ae02642df817b04a506ae06f869681d7123c05080ea8183030420a419d802e07f2088c2d90e3204420c8c85f04bd05d6025819c801f003c5b74139814206445b940f78b7e0a12046c13916cd00860108b728047173c0118c6e80e7008c375405180e6073a01dc3f103560ba2016c7eb040a126a013ca9d0c7e00b40d98027060900c66cf8b6300060232014cd9f16c6000c6ec82f8804f00c4011802880272dcc011828b0fa60b440118b71149a2afc041805116e229343e987bf0006008c01d8b71157e29343e987d10f7e1f3c00182d10046159407b8b15122a240c122883f07220b1c50c886f0fb2004c1a0852f004d00ee050821100760004355862b0cce14e429d839c80770e4453189f5000a02842478007013e064450682590d0a00ea028c6c10f5a06540288245115e0e4445486ab038a0d044c4898b02ea1c1c037850711de28da145cb6501062dc2080c10116e50a1662a8b72809f013c5b941db8046076a103c20716e50a0e07b8b7281a3008c06841bf804606fa016c023005905560aa8b728503284c5b9427b8046294a13cc93d16e509de01188a084e70d2c5b9427198f22dca09ec13d16e509be3138b7284d3280c5b9426580462e8a130c86b16e5097e62b8b7284bb139c5b9406b80d62dca12bcbdd16e5095648c8b7284a32a8c5b9424f8d822dca126c023073109060118b08847f1a845b9423980462e6a11bcab716e508ce011828e84630eac5b9422d941a2dca113c62316e5089631d8b72844720ec5b9421391222dca106c87916e507de22b8b7283d718245b941d58f762dca0e1c0230bd9066e1ee8b7282f30e245b94177871a2dca0a4caef16e503f641f8b7281db29345b940e596222dca05bc0230aed020641e8b7280d301a41954079927e03f45b8407796ca2d84362819b0bd101463d68a4d0f9e000c16880230cfe15ec23180a1091e27ec10881810d02027c0c882590d0a0f54024821704260d6a01fc089143500ee2218447041a07e2011c023149a2dc2012cb6511c61b2c2f4402396d2014449f8b6f16ce13445b1800305a2008c2d385a30b2e2b7c38a8ad516e22afc01f80230b2e169c0288b6916de2d9c2688b6300060b4403c8077004a00ec00d851f0aca07aa03ccb6916ce01442688b63032a008c49f8adf0f5a165c2ce85a700060b4409f8507004a0cdc01d403f96ca013c41a810103ca123c05089db0b720e842ef841902f623ac09d805f143231e426481791342267c4bd825316221d443b481d480772da45b78b6700a213445b1819500462dc455f8147127e1ed4103814b15be1eb427187150b2e169c00180d905a200fc342803d184a0f540f78049030a085c13382831075009600b81c280472da45b78b6700a213445b18023032a174c0018243127e0364168848f0b7e028460889d9130a2dc40c285f1157e1b04350820706fa088c3dc885f083200f404282d30e4202da011cb6916de2d9c02884d116c624fc3da800301b20b445b2804f106a2dc455f8a130d821a84103810115aa123c2df80a110be10641d0802301ca1744346809f06b200f416381ef161e2c4463c88ef004a065c3d888fd043e1c84099802b148d00965b28b69127e117409d8961114605da011cb6700a22da42688b630076) (q (ReplayFast.packedGroup 6 0x5c49f807501c61c543908bb104660cf43bf847708ea291456e83f906b9020e021805f127e17440348009190e1104357833d12ca1c8403a40798ba20cfc258844080eb002448a8abf047a023407740738ba201a40048915157e053425a80db005e24fc0958b6305a2026c03a8095047a0e5c0778049011a1abc1228c87180d01be00480ed136201b2034cb6101b602c40a684b512f22d8c03c406585a2026c00f801d127e1b8c158897f0f122aec2c5403b800600ec5b140638356085a01fc009038e00fa02dcf0308aa1dea02cc45300b1012600486f501de19340c3404796ca090c2eb806e807f16fc4ed403b96ce1f2441586fd0df62da40048b7101f62c942148c091665004e0098b6680731f241b440318b8e0634052402f805e00c45398b7116d2000c5b3823116c500c60018b6716c62da40958b70805f00bc5b3800316c61f2456c8b6907c608e2017cb6700062d8c5b4823116e100ae4d682fd16c9009e5048b6e80433bcc1db805880372d946f783a48033376457f83ed023d005624f8243028900260048b6e80271f24110400996d224fc004801b16c6000c0098b61004e2d9c5b8802116d22afc0a581e5074216fc24780a1083205ec1688813005600540008011011202144f4827b16ca238c0178475007600c401e801902fe035c38687808063150437182ec805f2d8c001827b0bea17c4168803116ca2d845b182d1002e006401e87db022e04dc0b08039005e0bbc17984cf0aa6156c0648a308063086c2cd845107c2240412c805d022e04445b6402b9ee6009c00480210be2006c5b1800310262da45b88abf0e4200c45b180030b7e123c050841905a231741208195002e00f436b8117109600ac169403196ca2da4280801316c200245b3848f00362d8c00180a105a2204c39080310dea38640148dd91b3e345c0db87eb0d5a08140f283a1045e2dc455f8ef311c604dc6c586a90282028c01f80091c32006c0148b63000637646cf80131a2e06dc3f586ad040a08bc5b0848f01420b444098721006204dc6c586a90282028c5b3813311c61bd401385bf083205ec7b18b711de61c4438c85411e4a114405e821b12d20edc0638165128202e409181da807f2db408688fb0dc602f478180c7076e28fc10b80571d7a3a9c79281be8077000c2df80a10436166c1f0890106b100c62df86d916ee0302009c0270012006c5b1800303ca0e842df848f014210640bd82d116d22dc455f80db041e0c6c5b2821b048a004c68c803116d200245b38b7100362d8c00181e5091e004c68c8021014205ec16885bf0832036c18d821b0b361684122820f16ca009c55f814b0bea17c41d08001010a27a40e683e114fa0544088403196ee1b6404687190399004e004801b16c6000c1078b65004e2d9c5b88b69157e052c0f283a102f6004c56787bf149e123c5b182d101b6028418d854f16a608ec0678b6d117206ea009c0091c32006c5b1800302f6123c16880db01420c6c57f8dd9041e37b46cf81b70e9e1e9401085bf0832086c2cd85a1004e07941178d8b0d522d6c54a803b0012386400d8b630006083c6f6802902f6123c16880db01420c6c57f8a790d5a3bcc0d281e31ee600c419080a3004217d42f885bf08323d8c097845f0e923a9c792801280771a1412c890103060f840f7808502a5009e0048b6716e200845b48abf029617d42f8801b16c6000c2df848f014210640bd81e505a21f3c5558aad01f61b5c3d6824116ca009c06d808f06362ff410d8085048a166c1f08bbb0a0a28740a881ff0402011c12c402780122d9c5b88b69157e052c3e78aab0dae09045b280fb16c22eec1228144804300845b0848f17e10086004801b16c6000c0f283a10b7e123c050841910262da45b88abf004224fc0488073048a2d9453e8027010e0224119842308f1009e5bb86d90e321c5c2c8402183ca16fc16880a116ce123c07186f50db203043bb808716ed006e5b48b7116ce04aa009cef301ce273c0a181991352009a004cb7116de2da455f8b6701da051c050848f001208b420c863d00da0e845b283f1002608644c1822712262d8401087bf003500865b48abf01da0284004848f0c7a0e840098b67028e0864116806d16ca260c20c822712262d840108003027a22945b140219bb2345c1c283cd1bde3c9470c8d8b025a226c3f686ad0e9e1e940518ea71ec63c0c7898ef3147e1854229816f135206d441c81a30149006e3f382ce80272d9c076848f01420024116806d16ca0f345b48abf0c7a0e8450c8def1ec63c4c7928e1900260b447798109020e00044a28269101e10141038f7316c600a415f8d8b058e000c18488d71bb221bc35687ed0e9e15b43d28ea70146114c0e08f0304f100265b4893f1d4e2da45b38f25091e2afc07681471c32004c16880a11de609440358207159e052c3d68b631b3e00a40188d8b057e000c11783951bb21fac356873f0042006400d803d013208ac7b18185030200fc08380011216088c1a28721025209c4104826f022e2d8468b820305c21edc01586f50d520c941ea821d02820bc45b28ded08a60bbc440836703b200ec004876c807f2d9c0768acf16d201ac5b18207004202640c082371c323a9c018839500520afc0018dd90fd61ab439f82510f5a2afc792848f028e004c77982890432099c10b803f0026) (ReplayFast.packedGroup 6 0xe8409d407196ca2d9c01680190106238c5b7848f00922da436d80850142013c2f486c5004a2194124804700e2038c396872b0392074c4cd8c2d06ae09b41688c1a80932d945b3802d009e011c024803a810b2d9c5b2802d0dea0f6a041cb6f091e25d45b0836d015a038c023401980020062037c00100dd0206000810480f300040804075800208c2036c00100d901ce000813880e3000410a404f8002013a035c001050501a6000815680cf000408c406580020552031c0010e95018600080f480bf0004139405d8002098202dc00113050156000825c80a7000412b404d80020952025c001047d01260008224808f00041064045800207da021c00103d5010600081d4807f0004622403b800211f201cc001033500ce00082188063000462c402d80020d9a014c00101f9008e0008158803f0004076401d8002039200ac0011361004e040800180022dba008c68503f100365b388cf0b0500061328009091e2d9c0508b69127e003416880010dae1c54271868916ee099c5b88abf122a2d140de801d02760a2401f89730bc90006168800d04ca2da449f80a10012123c5b3824116ca00440fd8b6116e2238c55f800101c6004c06f824116ca02f4368823904ee11d412388aa802715040bf870d14810006132800916d2123c05082d1002207ec5b88915157e09045b28b6716c2238c01e800d127e1f6c47d8103148202f440980490002018a008c2410022003405085bf04ca002424785d104ee2ddc19e802916ce099413b848f002a00bc0068b77048a08e42f885bf004617441208b6500220b445b4893f0142002400980010dfa1bec144889f16e1004e009802d16c601840d6801e805b2d9c4718001127e005c186801305122d8c3658b710efe150403a890102d2059a014cb6100c2021c0198a1d0aa10056168800d014216fc5b38265002e038c06d8b610ba208e413b8477048a2ddc18780eb067a096401d8b6312020f82008c26516d224fc5b380150f7e2d94065801116c2238c36d87bf127e09dc59b86fb113e2dc2008cb6904ca24fc5b38011001a1efc0658ac500720e4c5b187ad003f02842df848f0ba2018413b8b7701161dfc04380710aa100461328b69127e00345b387bf019600545b28ac50142123c00880db029e007c01c8b63009a09dc1228b7700022dc40048b67076a052c0888bbb016a046a00fc0450caa044a008cb6916ce2d8436d8265002a2d9456287bf127e2dc40a58028801b2dc4132800916d2245455f801f16ca038449f80a1091e2d9c0958b63005a2da41328b6702562d8c0048915157e007c5b280e10022003449f848f006e0fa45fe80ef148228a438281cd06de0624635402d96c2238c168813b006e0fa40ee88fb01de1bd4365808d03da091443f897712f602da014cb6701f6188200fc0e104ca2da449f80a10012123c5b382430482174c5b886d715be04ac55f891503660b443d6803707d22d8c09d87cf148206544bb897b0e0a1c340298518802b00545b8401d80062da40958b62803300241b3804f041a089423e401796e22da45b7804300d2002448a8abf0ba2006436b8a51149e27a4014802f127e026c168823902562d8c06c804711c6005c1228593048611445dd87d3152e0a24365802d034e00c400f801d099212d423a85750f1201d2018c04100ea020c06d8721176209d42a0833d0bc61c3c52280c5138a26d2016c2d1013624fc13580f306ae22241a085ff148a11d403a401780d200a400c86d7005e04ac5b1804711c60364168893f14a2293c4f485d104d6201c01680f10d9620cc3108a97009607d400b811d0f4e19944d280f309922f8c4cc401785a2026c49f826b002e2b743bf825b0e42069c03a82a9017600c2025c0190dae00bc11c812b16c6011c03485d105a20364403809b005a20cc07881c308c624fc0048915157e05d448f807504fe11d40414043927e2afc0768147001226c4035814b16c6084c0744041829a00c60af8540805b026c49f8a51149e27a436b8009122a005c21482890772098c3258515008a085c3bf8add02ea0452014c01914a201a452789e90dae17440048915157e005c0218029005a002425881e700d21b344e2826700320cfc5288a4f13d2245455f8245048e090c45286070f562d945b188e3050e15bc6068a050ae20f644d381270a7e0184032402d801212c40f38069164e0b4402185b8805329c42148c130512192c3d684bf15ba00a412281c308c600ec48f809b05a209fa014c8a51776011c5b140199c3201a47b98abf08b6007400b800900e6345c00c80550082057c02e804b1c0601e475e802f127e1404095849f1bb2052c5b18d9f0052362c15f82d10fd600b411780470d52301c3568f250282090c4a98ded16b62a540c98a1f033e017c02d80d10061006600c8b630f9211b202fc8e300121abc4f486e28087010c02f8078803301cc68b8385157e051c70c85d100d2116c00f80170012000c11780d9008e3764471888701360b4406e8067010a0aa4161804300be37b453c86ad00f23af4057893f0a0204ac24f884b1b3e362c15f86a91e4a050400c89530326287c0cf808301123dcc00e8017085e016c0688030811310e43578965106201d40cb87150a09021600182d1013601cc55f8009122a301c5e88275030a16c412282d10136011c06c85d100d2))) (q (q (ReplayFast.packedGroup 5 0xf5c6cf400b800600340048ef3001e02ac0128b6f0032000c0098f25001a3d8c7b98005001200740138d17070a03741848e190d5a3bcc090814313522a740ca8def00f602bc01086150bb6003c2f984890ee612cc217842d014a002c3ea82df0021009629c8ac2804701d45b1400f96e22dbc006800900462d8c007846680472d9c03a8b68800b008c5b7848f0142106420a80c316de00340178b67091e028420c8447003a0024244802716c21dcc259802d05a200144fd818306b2306c01e823500c61bb408b81e90f6e0fd2011cb67005a013c07b401d96ce2dc45b4807516de003400480e101be1cbc5b14019879a0032009cdd9005d000e5b8800316c62d9c5b48074800700345b7800316ce2dc45b480190012007c55f8015122a051c50c85db13f6102c41c805b0052004c328401996de003402b846680231d24030400d96e22d940068b6716de036c0378026801b2d945b3800d16e200b45b088e30dea00e44ab87170e321c3c2a086cb03be0a22006cb67001a367c5b8807516d100365b88b6f004a00345b080db004d00365b28b6711c600b40278069005e00ec0508b6f004a0034002848f1de638646c588d71a060c5436989ef0d5a37b40288321039600c40518dd91e4a0edc4ba8d1700462d9c021802516ca2d9c016804f00d200bc01d80a116de0034002848f05a200442a2801d01c604c40b989110ee600fc00c81e10966020404e8c1a803b340c0068d8b039600bc018803b1de637b470c8b6716ca00b40278069004a2dbc24789751a2e08bc6ec8b5b0056004475380e711ae0c5436989ef0d5a06940f18f63076e238c028832101463c9401c801d0fa62d9a00ec0651e0628fc30a816f1352007405280770cca024c43a852900c220140b581a880871f245b14023974e0c343cd877316d23a9c37e81731d7a02e425980590fca00fc280806d01022d54039842703a2050c0528b5b005626a42e384af02c6025c0334011805a013c5b7848f003e03dc0368c4900e6004200ecb6f091e25d45b4801f154e2a7c295852900da120c4028023003a13244768043132e06c41c1402b952a01f4015403b96ce2d94016804f00f22dc2018cdd9001a362c18a8e1901f208bc0a0402596ce2d940378b70801b2d9c5b2802516de00345b080db004d00960378b70801b2d94042802500190066616803f16e100365b480a116ce011c37d86fd01c62dbc247801911c600b402780450f7e00c4168800d158a230401d806d18be2a340c8820b09920e8449f80430ebd00965b28b67005a238c5b7848f16d20124050804f0bd21b142f5802500e204243cc835700aa0644168893f158a) (ReplayFast.packedGroup 3 0xe0018539001a2dbc00184df09ba1a0433d839c800f2d9c0028b71006601aa001cb71000a002c5b3800d003e176c2b18195031e06e40d78925055624ec1a08007145a14a402985ab16d201d449f80410006067461287bf0fce0172001cb7100062dbc0028b6906822b7403f8739134a0fcc4cd4007800a2dc40068b6f0016007c2ed8563032a24ec49281b9035e0b440038467138200d401b854307da319c2f9851d0a2e00240f481f1030a0132005cb71002a0012004c00d04521a144f380b3089e057406a400596ce2dc45b48023002600345b78e19001200740138d1716c20014005801b025a06dc23386d91b16)) (q (ReplayFast.packedGroup 2 0x42000c00316e20004140401f80062dc40958b6680270024009800b18e90076001804b16e10016020800480371f4c5b340118022141a006c1950019006655f8b70802f1f445b3401580062dc45b3805e8027000c00b8b668007000c5b18b6916ce01d45b840118bb60032007c005122a2dc2004c01f16e1) (ReplayFast.packedGroup 1 0x801f16d100065b1800d16d2003c0008019003a1f3c00b801b000600240058a188007000c00a80988007001c00980050682))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008400400800000000000000000000000009000a410000420200020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008400400800000000000000000000000009000a410000420200020000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008400400800000000000000000000000009000a410000420200020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 45, 53, 58, 76, 82, 85, 87, 100, 103, 207, 218, 230, 235, 250] 0x40008400400800000000000000000000000009000a410000420200020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j12.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16bed029c)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b617c2d84b) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15a2444688b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4778b1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca19431825) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1422644b889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ba35469895)) (.fork (leaf 0xfe1dc39837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb615429813) (leaf 0x10ea1b)) (.fork (leaf 0x1da2f45688d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x184f022aa)) (leaf 0x17a2d45689d)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d6394718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021c434831) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16e2a4538a3) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ba2744d895) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021f43a83d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 53 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1776e72a2)) (leaf 0x1722d44c839)) (.fork (leaf 0x1ba1742d81d) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2444788b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21bc3584f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844f821) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1d432825) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1762744d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3646b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x4e01c)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2bb)) (leaf 0x2023045f8b9)) (.fork (leaf 0xd619431823) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d439865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d636c6588b)) (.fork (leaf 0xf21a433829) (leaf 0xca58d240))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23b4668ad)) (.fork (leaf 0x14227c4d897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23746d8cd)) (.fork (leaf 0x14624c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1646c1580)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x150870)) (leaf 0x1722dc54839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21b43584d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1822844f89d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ca35462845)) (.fork (leaf 0xd219422825) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239c728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1aa3144a855)) (.fork (leaf 0x1ee1dc33857) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822c4568a9) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1578fe)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1e639c718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c234467851)) (.fork (leaf 0x1e61dc39833) (leaf 0x12781e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722a453889) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b63346588b)) (.fork (leaf 0xf21a433865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ba2744681d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2022043f861) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13a2340e80d)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17def42a6)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xc217c2d857) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023846c8d1)) (.fork (leaf 0x16224447889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19231c62889)) (.fork (leaf 0xde1a433847) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x72064)) (.fork (leaf 0x1762d459893) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a632c61883)) (.fork (leaf 0xe619c31823) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b635c698c3)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622b45588d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba3346288d)) (.fork (leaf 0xf61b435863) (leaf 0xce595242))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1be27c4d897) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1922a444809) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1422741081d)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 58 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14f8ee)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b616c2984b) (leaf 0x20230440841))) (.fork (.fork (leaf 0x101133) (leaf 0x1141dd)) (.fork (leaf 0x19a2b44688b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d61ec3584b) (leaf 0x123896))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1b434865) (leaf 0xb4561234))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee39c63867)) (.fork (leaf 0x1b22644a889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfe1dc33857) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15269d28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1568fc)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1a625449883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61d439863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e3346588b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021fc3d83f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1322240c809)) (.fork (leaf 0x1e62ec59893) (leaf 0x1606b9296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a6ed2a4)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xba1542681d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023846f8dd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de33c6384f)) (.fork (leaf 0xfe1bc35867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c22844e821) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ce35c638c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x17627c4d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x5a034)) (.fork (leaf 0x16e2d459893) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd619c31843) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x117195) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc32855) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da374688cd)) (.fork (leaf 0xe21a432849) (leaf 0x121812))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4b81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15224444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x173ee02a0)) (leaf 0x1822e45a839)) (.fork (leaf 0xfa1742d855) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c6789f)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3446788f)) (.fork (leaf 0x1da1b43584d) (leaf 0x124898))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1c22844f899) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1131c5)) (.fork (leaf 0x1ca1d436865) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021e43a859) (leaf 0x12b826))) (.fork (.fork (leaf 0xb215422815) (leaf 0x5)) (.fork (leaf 0x1822c456831) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x2b3)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xce19431823) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1da39471865)) (.fork (leaf 0x16a25449815) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a233464851)) (.fork (leaf 0x1e61ec39833) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21a433849) (leaf 0xc8589310))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x2022043c841) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xba1540e815)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(start h 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1816fb2a8)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ce394718c3)) (.fork (leaf 0x1a224446889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1a433827) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62d459893) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca324628c3)) (.fork (leaf 0xea1b432863) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x10213d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e635c69893)) (.fork (leaf 0xf21dc33857) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2b45588d) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba3344684d)) (.fork (leaf 0xde1ac3184b) (leaf 0x122894))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15623c45883) (leaf 0x105603262))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xee19c1b827)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16ced229c)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15a2744688b) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1a432845) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de39c53867)) (.fork (leaf 0x1422644a889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1cc33837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x185703604)) (leaf 0x17a2d45683d)) (.fork (leaf 0xbe15c2781f) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e6394718c3)) (.fork (leaf 0x13625449883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b633c668cb)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2844e895) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be36c6989b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x18620c21803)) (.fork (leaf 0x1e62dc59833) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x152874)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc21742a81d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e27c4788b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21bc3384f) (leaf 0x12581a))) (.fork (.fork (leaf 0x10914b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227448821) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1d239464869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x5602c)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x2bf)) (leaf 0x2023045e8a1)) (.fork (leaf 0xe619431823) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44a815) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d439865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da374668cb)) (.fork (leaf 0x1d21a433849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da394668ad)) (.fork (leaf 0x17e2844f897) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18628c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(start h 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x172ede2a0)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21742d81d) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2744680d) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be3446788f)) (.fork (leaf 0xda1ac3284d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14227c4e821) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1ca1a432825) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c72869)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f47c881)) (.fork (leaf 0x1622b454831) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x18c7112ae)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe619c32863) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2744a893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e234467851)) (.fork (leaf 0x1e61ec39863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622a452889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b633c658c3)) (.fork (leaf 0xd219c32829) (leaf 0xc758730c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2022043e879) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x154878)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc217c2b84f) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d639c728e3)) (.fork (leaf 0x14224446889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1ac2782f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a29451825) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d232463889)) (.fork (leaf 0xee1a433827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c64859)) (.fork (leaf 0xf61cc3583b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459833) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac31843) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16e27c4b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b635c69893)) (.fork (leaf 0xf21dc39857) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xae15429843) (leaf 0x10d1f7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da3746688d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c23746a89d)) (.fork (leaf 0x13623445883) (leaf 0x131832))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16fed829e)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xda19426845))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2744888d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1de344678c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x14227c4e899) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1aa33462845)) (.fork (leaf 0xea1a432825) (leaf 0xb5563234))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b22844c889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x188f0a2ac)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x10aa13) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d639c718a3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61d439833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15229c52889) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11f88e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b634c6585b)) (.fork (leaf 0x2022043f87d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x19222424809)) (.fork (leaf 0x1ea2e45a895) (leaf 0x160eba572)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x153876)) (leaf 0x1762cc5583b)) (.fork (leaf 0xfa1742a81d) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023846e8d1)) (.fork (leaf 0x12223c46889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de37c6784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11d80a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1101e9)) (.fork (leaf 0x17627c4d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1ec3983b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x6604c)) (.fork (leaf 0x16e2d459833) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19631461883)) (.fork (leaf 0x1c61ac33863) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16e2644b893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba3446684d)) (.fork (leaf 0xf21a432829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15226444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2dc53837) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x176ee62a2)) (leaf 0x1722d454839)) (.fork (leaf 0xba16c2681d) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be36c4f85f)) (.fork (leaf 0x10f18d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b43284d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c48821) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x19e324638c3)) (.fork (leaf 0x1ca1b432845) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1762744d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e434859) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7)) (.fork (leaf 0x1622b448831) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2b7)) (leaf 0x118a2f)) (.fork (leaf 0xe61ac32863) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239462865)) (.fork (leaf 0x1aa2744c895) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d22c454889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0x120890))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3ac6686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14622c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(start h 3 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x15587a)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1a228448889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12689c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b234464889)) (.fork (leaf 0xee19c31827) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d638c5586b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021f43d875) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762dc59893) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1d239c53867)) (.fork (leaf 0x16e27c4b817) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c69893)) (.fork (leaf 0xf21dc2b837) (leaf 0x129822))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023e4748d9)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c4778e9)) (.fork (leaf 0x17e27c4781f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba3546685d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xde1ac1782b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16c6d129c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2444688b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec35863) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4768d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ca31461845)) (.fork (leaf 0xea1b434865) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1722644b889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1aa34c62895)) (.fork (leaf 0xee1cc33857) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe615429843) (leaf 0x110a1f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1857032aa)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfe17c2b84f) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d639471863)) (.fork (leaf 0x12e25449883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17a2844e895) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021f42e83d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x14620c11803)) (.fork (leaf 0x1e62dc59893) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1776e75cc)) (leaf 0x1f22e45a839)) (.fork (leaf 0xc21742a84d) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e27c4888f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21bc3582f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2943283505a09c13025842) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422744c821) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23a472869)) (.fork (leaf 0x1b62744d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x4f01e)) (.fork (leaf 0x1101b1) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2bd)) (leaf 0x2023045f8b1)) (.fork (leaf 0xe619431843) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2744a815) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae35469893)) (.fork (leaf 0xf21d439855) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d21e434867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4b88f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23746d89d)) (.fork (leaf 0x18624c41803) (leaf 0x130830))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xee15c1b817)) (.fork (leaf 0x17e2e45b837) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 101] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(start h 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1508f0)) (leaf 0x1722dc4c839)) (.fork (leaf 0xc21742d855) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15a2744680d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1b435865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1ca1a432845) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e2744d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ee1dc33837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023fc60881)) (.fork (leaf 0x1e22c4568a9) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x18bf102ae)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd619c32863) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16a2744a893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e234467891)) (.fork (leaf 0xf61cc31853) (leaf 0x12789e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d22a453889) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d63346588b)) (.fork (leaf 0xd219c32849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2022043f841) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e6f52a6)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc217c2d84f) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a224447889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1de3ac718ab)) (.fork (leaf 0x17627c4d81b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23646b899)) (.fork (leaf 0xf61cc3585b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1c619c31823) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x105175) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61b435863) (leaf 0xced96242))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17e27c4d88f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x11e23445883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee2dc53897) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x16f6d729e)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b61ec2d853) (leaf 0xba15426845))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2744888d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1be344678c7)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ca354668c5)) (.fork (leaf 0xea1a432845) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ce31c53867)) (.fork (leaf 0x1722844c889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1dc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1887092ac)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1a626c49883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61d439853) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1101a7) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b6334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11f80e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2744a88d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1b634c6589b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x15222414809)) (.fork (leaf 0x1ea2d459895) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17aeee2a4)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ba1742a84d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023846f8d1)) (.fork (leaf 0x11018f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1de37c6788f)) (.fork (leaf 0xde1ac3384f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x10e1e9)) (.fork (leaf 0x1b627c4d893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x5b036)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x18e31461883)) (.fork (leaf 0xd619c31823) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e2644b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b635469853)) (.fork (leaf 0xf21d432855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d62b45588b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21a432849) (leaf 0x121892))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19224444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x151872)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xba16c2a81d) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de3446784f)) (.fork (leaf 0xe21b43284d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14227c4c821) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1181c5)) (.fork (leaf 0xda19422825) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e2744d81b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43a839) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x85)) (.fork (leaf 0x1e22c456891) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2b5)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1c619c32863) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ca38c52865)) (.fork (leaf 0x16a2744c895) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1a233448851)) (.fork (leaf 0x1e61cc31833) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21a433829) (leaf 0x120810))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x12622c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13a2540e815)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(start h 2 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x181efc2a8)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfe17c2d857) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ce394718a3)) (.fork (leaf 0x16228448889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde19c2782f) (leaf 0x12681c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d232462889)) (.fork (leaf 0xee1bc33863) (leaf 0x11e80c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d638c6586b)) (.fork (leaf 0x1422744d895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235464859)) (.fork (leaf 0x102a03) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc598a3) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1b432863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x10613d) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21dc33837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622b45288d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd214424809) (leaf 0x114a27)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ba3546689d)) (.fork (leaf 0x15626c45883) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14f86e)) (leaf 0x1722dc5a899)) (.fork (leaf 0xf616c2984b) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x19a2744688b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61ac3182b) (leaf 0x123816))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c4688b1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ca334648c5)) (.fork (leaf 0xda1a432825) (leaf 0x11a804))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1722644a889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1cc2b837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x15687c)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xfe17c2b81f) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e6394718a3)) (.fork (leaf 0x16625449883) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c66851)) (.fork (leaf 0xea1cc31833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d633c668cb)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc4581300))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021fc3d85f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x12222408809)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1528f4)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfa1742a84d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19e27c4780f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21bc3382f) (leaf 0x12589a))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822844e821) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1d239454869)) (.fork (leaf 0x1b62744d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12c828))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x5702e)) (.fork (leaf 0x16e2d4598a3) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x63e)) (leaf 0x2023045c8a1)) (.fork (leaf 0xe61ac33863) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0x128820))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762b45588b) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1da3946686d)) (.fork (leaf 0x1be2844f897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(finish h)⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1736df2a0)) (leaf 0x1822e45a899)) (.fork (leaf 0xba16c2a84d) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19a2b44680d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b43584d) (leaf 0x124818))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1822844f899) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x10f1c5)) (.fork (leaf 0xea1b432825) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17627c4e89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x106a0b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023c460881)) (.fork (leaf 0x1822c456891) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xce19431843) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e63ac71863)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61ec39853) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d21a433865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x2022043c871) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xde13c1780f)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1548f8)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc217c2b81f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1e639c728e3)) (.fork (leaf 0x16224446889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1bc3384f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a232462889)) (.fork (leaf 0xd219c23827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23646b899)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1aa324628c3)) (.fork (leaf 0xe61ac31823) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1101f7)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61b43582b) (leaf 0x122814))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23746689d)) (.fork (leaf 0x13623c45883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xde19c17827)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1706d929e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b616c2581b) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2b44888d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21b435865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4e891) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca33462845)) (.fork (leaf 0x1ca1d434865) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3544a855)) (.fork (leaf 0xee19c2b837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023fc778bf)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x15787e)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1021842c821) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e639c718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c234467891)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1622a453889) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21a433865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2022043f879) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xba1340e80d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1538f6)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x2023846e8a1)) (.fork (leaf 0x14224447889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1de1bc35867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1101c7)) (.fork (leaf 0xee1bc34867) (leaf 0x11d88a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x6a054)) (.fork (leaf 0x1762d4598a3) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a631461883)) (.fork (leaf 0xe619c31843) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c718a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e635469893)) (.fork (leaf 0x1ea1d432855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19226444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf616c1d81b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x176ee65ca)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfa1742d81d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13e2444788b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e32c6388f)) (.fork (leaf 0x1da1b43284d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1822844f821) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ce324638c3)) (.fork (leaf 0xea19422825) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1e23a472869)) (.fork (leaf 0x1b62744d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b235c63857)) (.fork (leaf 0x1021e434839) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x87)) (.fork (leaf 0x1e22c456831) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2b9)) (leaf 0x2023045f8bd)) (.fork (leaf 0xd619431843) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea39462865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d636c658c3)) (.fork (leaf 0xf21a433849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18622c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xbe15c0f817)) (.fork (leaf 0x17e2e45b897) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(start h 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1558fa)) (leaf 0x1822f45689d)) (.fork (leaf 0xfe17c2d84f) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2b452825) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d234464889)) (.fork (leaf 0x1ce19c23827) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17a2744d895) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021f43d83d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11620c05803)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19a31461845)) (.fork (leaf 0x1ca19431845) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c718a7)) (.fork (leaf 0x13225c4a889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e636c69853)) (.fork (leaf 0xfe1dc39857) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2b45288d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4778d1)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13a2444688b) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x138e2da82010386098a26ec4550abd12fe36c8ba0896f282c5098bbc8963279c4ef8bbc895f1b745d0449f86160a9224ec0ab0425124e0a78151055511de1c8838f054911d65d5821d17f20862125cbaf1326092c4cb447387020df4152446d870a0e0c152435d92ba0d7222dc35306b20aaa228d05720cd0d1e1a38e92889f0d1c748444b868e3a3a21fc3471d1910ce1a38e8a85db0bb46d9442f85da36c2212c2ed1b5d107e1768dac88330bb46d542f585ea369220ac2f51b45104e17a8da088170bd46cf440785ea367217cc2f91b11101617c8d8687fb0be46c243f385f2360a1f8c2f91b010fb60058d7887d30ca469043cf8652347a1e5c3291a390f161948d1a87870bdc67f42fd85fa33ba1e0c2fd19d90c7e18f8ce0865b0c7c66f42f399a20cb41798cc2877f0cb465f43bd9736224a1cacb9f0c510e4e5cd861883072e640c1436593a6319c4eb4363974602c41b0c44502810d7e4b9835d942227421a7c6b110610d361c582a4810b0214152434b828a2e8a1a3ce8700023a2219bcd8b0e7e363219ac1d9174d0cce5d181410062051a195cbad067601141a1432199ee33e417dc663175102d633e80b517550be66be82b31afd0bd66cc8d9b033f067c5d342f19b6a36dc177c1bf174d0bb66d382b71b5106a66b48d671a762fc469e41299aa204a46a9400b8016358c6a88d5305ae002c19383291ac606a46888d211a66002c19482f71ac606a46b28d491a9634ec69e8d2f1a3e0ccc68742d79a4a2fb469341a99aa635446838be11a11002e19a81a90652348c1938d150642341417e8cf505de0bb417882f505f20b5c005906520c63212005c00b19250b5e16b8ca085f30be465542f585ea32e2178c2f119910bb61768cd885df0bec67341a986520c9c17b82fd063e34dc69c8d251a4e34846888d131a0e34246808cef19c20cac17982ef1982330c65e8cb1035232ba195ccd11996333409a832a866b0ca419382f71a9a353c69d8d3d065e34cc6908d13066733fc67b8bdb19f10cbe69e8d3b1a4a2fa4693432d865a32b41578cae865b0bbc658432b8dde2e8a194cd17056a3462193c2f70642340a17bc32706520bdc17982ef19a633546668cc1198632f465881a7195d0ca618f8ce2864f0bf4678432186420c7c17d8ce486430bf4679431f99b6000c66e42fd99d20ac467542fb85da0bdc66b42ed85e20bb466342f185ea0bc465b42f585f20bd465442f985f20bec831906119050bee0058c9085f30b5c64f42f785da0bcc66242ed85e20bb465a42f185ea0bc465342f585ea0bdc830905f19010bde0058c8e85eb0b5c64e42f385da0bbc65942ed85e20bb465242f185e20bcc82f905d18fd0bce0058c8c85e30b5c64d42ef85da328c17782f120b6416463d42f180163222177c2d7192d0bb617682ef20ba416c63e42ef8016322a176cc9905af2e7464a400b9732321a004c0091856002a169c0091852002a164c009184e002a15dc009184a002a15cc009183e002a003c0091812002a002c005179a001a15bc0051796001a15ac0051792001a001c005178e001a000c001178a000a159c0011786000a158c0011782000a157c001177e000a156cb9f17362ee2155cb9d17322eda153cb9b173e2ed2152cb99173a2eca151c00b172a0022150c00b1726002214fcb8500150a765bd800a85372c1c005428f9606002a143cb0100150a0657f800a84fb28bc0054279945a002a125c8b9000d092645b8006848f2194005423d90c6002a11cc861001508d63ad800684631d5c003422d8ea2001a106c74d000d0816347800683df1a2c00341d78d0e001a0e9c63d000d072e31d8006839318e400341b38c6a001a0d8c633000d06be3188006835b18bc00341ab8c5a001a0d4c5f50005069e2f98002834b001c2f880048347001c2f780048343001c2f48004830f000c2f2800082f7000c2f1800082f3000c2f0800082ef000c2ef800082eb000c2ee800082e7000c2ed800082e300242ec800a82df00242eb800a827b00242ea800a827700242e7800a8267170c00441318b820022097c59f001104b62cd800882571504004412785fa0012092c2fb0009044e17c800482130bdc002410785e60012082c2f10009040e177800482030aec00040f385720002070c2b500010366159800081930ac400040c7855a0002062c2a30011030e150800881830a7400440bf8366001205ec1b1000902ee0d78004817306b400240b78356001204fc1a90009026e0d3800481170694002408983460012043c1a1000902160bd8000810705dc000408182ea000203fc173000101f6064800480f7031c0024079818a001203bc0c3000901d6060800480e702fc0024071817a0012037c0bb000901b605c800480d702dc002406981160002033c08900010196042800080b3020c000405581020002026c07f0001012e03d8004809301e4002404780ee0012022c075000900f60398004807301c4002403580de0012019c06d000900c60358004805f01a4002402d806a0002015c033000100a60188000804f00bc000402580520002011c027000100860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1c545d18d531aae350418f8d2501da349a1e5cba102ae2e8c6a88d571a820c7c16bcd250d6a349a06ac6f30796354c6a882d70796354439386f301aa0c7c6a18d29078a197419083c1065a1a241df8cbb17a232f2393c3cb1aa21bcc5d08d3d1a82035418f42d79a76350416b831e81ab349406a8d268e4b0a1413747199752198459f873f0fa11c5e4f486a506c90c5e18b831d05491c2e2c7819d05ed1c1e07480e505491c065d088370cc212fa37fcba70372065c19a46fd97460a5402d81408df3118415246f7801216bc2e54581809600d42c04147828e2e8a344c689199d0f2e1e58d5a8b7f16fc81546f58b7e40a2379c3cb1ab90c861908cfa8cbb197468546f1975602c414a82128ddf2ea432f86ed9752201c3ea46eb95a22b642d0435b9df20d6c77d46e99c62202c71946e79752201439b87d88dc72ea45de868f10121f52370cf4b13623d3236fc00505551b7673682891cd51b6e71f8e411c6238cc7128c051c390cfe19f8bac8db30ba426546cf833a1322361cbad06862f3c19f4081810201fc19a46c185a20e7235fc2d1175d1af65d5858f0152084a313cbab0436084c264806f04f9018e031862717451aee56a863a8d4f2ea439e8ba9167a1f5c3f08b2a8d432ebc29086948d3b28344e84695975e0dcc20b83a483c307845d3469383322e9a347cb39166a2ef232cc6570cb2194c5d78ba10836045a346cb3f16862ebc16884a48d1716845de8b35165119964d689a91779186633086650bfb2e8408f8bcf02350fb6168856909490f3e5d580b10787163c10942938eca1dac153428985120a4c5d5885b17450cbe101820105490ca633d8700864f1db43b782a685f3117428a84a485ef14ec30c42f5855e17f2176c96912ca0a9a0a5cba306962f7c0a5412987c60f7c5dd412393aa31ac4e8400b8d161a3417682f505fa365c17c83cf0786002c17b8327065235e46b38d7b1a4a0cbc0918d271a4a35a46b38cf719f203d435d8ba0824733fc68981291a4e34946b48d671a0e342409186e1174504a66908d0f1a3e34d46a481291abd0f0e1e18d2f07da06a46a243cf87da06a41e78d491ac2002c6bd468d85e23702345cdc31ba110161788dbe85fb101434583cb1ac20bf41e78d4a8d1735dc1e58d5b1aa2354c6ba8d6917e6359a1e5c2fd1a8e3514197831f85e634aa17ec2f3078634c2179c3cb0d161a3417e831f0d120bca346c32119f91a2e32e8d0c8d131a245d18ccb0c4e3332344cccb00c63332343ce79000e39ea342ceb3000a3ad2341cec111c63b0a340c68117463e1c2248f848d033e145138f868cff3ff428f8ffe8cfb411c169904887d3413c0049050879f0f0c69a83e90cba0c9c68843c3879e19f419083c28cfb1974687432199ee2ea467c8321012e2e82338cea705d63a92109c213175519b62b882a711aa2742335c4530a8d19a65d48b3d0ccf1cf43e846638ae22c8a32ecd070166342232acd671ad21c9439182ac83bb3bcc7838f091df23bec7768c191dc907665d381d901120772328c2ad056a0aaa327cb3d0f562caa325c2e3062e0af231fc001061218fa324c9531779191e498893b0c461914156894b177919164a486348c872b64560464195de2b44562463f858a0af231ecba90e7a2ea459e88450fad18ee5638c69158118e63eb8ba88c6f1cf43eb4635929e0ab2319c6950c0a17f21b7c36f175918c63e78ba88c5f0dc41b382aa8c5b2eac10d821301520aac1128221177518a65918c6d16550d361c3834c843b08745d5461b96c62c8a082c3d1020a0f5a30cc2e90981185e3c38ba48c2b2eb41a1832b095a129409280b90555184608182aa8c1f1b6c5d0460d8336084a304c8d711ba0a9a031c063174d0a7e22b84a704fb134c26a82aa848f09f4123829f1779181e06b80db0549180e22d833c8bff264c5d745fb8ad211742af45f995be0b4419d45f7937626f4156451f8a3e2eb22fac2e109a617ce2658bf7098917c65068a17177917be4be86b713a117b63cc879f177915c64be8570807700ec5d645eb8d3e25f44e945bfa04a409c2df8b41175d17a65fa81de8bcf37a46fd45e5943227720a4c149174516865ab85a08bc72e9c0f18bf70a2d17865d1828b02950aee80882bb2025177e60082648bbb0a0c2cf45db9e960f9c7a645d997460a540a5414582962e8a05acba317ba0512059c0b3016a2e8a2ebcf1d1e6517567c982b91f29174681885d08ba720045d545bd8b7a40ea2e8c5bd2071171e2e38bae8b9f2d745a98bbc8b9b2d7442b8b908b931a4c326459d8eca16722e3c3a1181e0e8a2e1cba70a6a145a2e0cfdb09ae3f722dfd0250ade409a2ded035059240da2cec9790b3916865b08bbc8b3316645d0459f83f2098a2cec977054d078e0f18ba68b371a6450c89d483df07bc11882ac8b331b5461f86d28b1712a460784aa8b03067429681e48af7131c60a84c88ae725cc50889da8ae325ec1534567859216822b1c28b04d9154618383010549025e04b8665175d151e25284ad0172134c1554541974e06742968334893f0c4424f453f85661edc397872a8a6f067426045318f6e14ae59f8b248a530acc39787650e5514961368c0304cd14861f283e10555145e0ee8ba68a23002457c8b5d1721143e59a8b53165513e641e88431779139e49a8c5f1271139659f8b430739) (ReplayFast.packedGroup 6 0xfc0e08036905f1aa42e5482d8f562ea2414c8e113a1209e5d689eb08562eba16ac2d5175920967ac8f5b0bb63cfc7908f2a8f3713442bc84ca823f2e8408f8bd902311e662c7819b09811e5e04a811a8c933f7c32447939f6e3f2a21fcfa71ef610fa3c8cf511ec91e367938f408f173c9c79d47359dfe3c521e0c3c11dd11cae76a8ee88d0f3b5477746838d0e1a0a36ece371c951a2671b8e508d0b382c710467f9c16389a203c4071bf519f66e38ddc85e30bc46eb46719b8e375a328c6510f363d4a328c6510f323cf2328c6510f2e3ca2328c4330f263c5a219c40b0dba3c02205c3c10d0a3baa1e0c6510782102c2198e9c8ca319c476b43c18c560f043c88e628c5717243c68e4c8b9316fc3c58e388b7f106439a8e22883310643958e0c8833101c3448dfc880f101c20c8dea880f0bc42038dd885e30fc41788dc8811b0ac406b809303ee02321b3c371129a255c1b386508b7725e432982b10f7219dc2e4459795f62262226cb8316ed10be5c1862a864b1134192409d8b2e02720c2c5bb03090bce179842e865b0bcc6ab832d0cfe35ba1f8c2f307e219f46ac42bb857616fa3d1c7a30b7d1f0615d87c0903f1e8c3e0481b9fae3fb240bcfd91fd520567eb8fea901f3ebc7e2480d9f5e3f0a400cf71089d1ffe7a48f5e8ffb3d1c7af47fb9e923d723fccf471eb91fde78e8f348feb3bd478547f39dee3c2a3efcef51e191f6677b8f0c8faf109477043479cae0d1a3eace59068d1f4e7178e428f9f38b472147cd9c5e39123e4ce031c2d002e0058df2885f355c1f842f3885e0bcc696442f9a52350a1f4d03f07d1105681e83e8880b40fc82143bfa07a410a06ac0d51bbd002e06a800b1bc10bf61df8dca81ab1f24202842f082a035417e8d948f930efc6e747c5877e37321f4d04107d116f681985bc8b7f408c2df47c1a04216fa37ad01f0de91ef680e86f485773fec15d47a39ff20aea32ecff70cb91e867fa865c8c933fcc32446819fe21922227cf83089d112e7c0844a8bab3dfc2ea86811f1917562ea8f9a8f373ce43cccf250f2f3c4c3c9cefd0dbb3b9c342c6711da510967518424883f3a8420f44139d3e104a341ce9b081519c621986830d0a3a643388ea88d0b1a1475b46838d063b121a3ce69068d0fce73383f2878b39941e246879cc20f02219c79108661a1c72f86dd1cdd1a1e3438e7c8f2339243c6ce350f17387c39ace090e5737e4344cde708333754203c2f11b890fc66b6832c85e319fc1788419080e363c6b583f085e30bc46dc467f9aaa19f66948d3e864332f4190445199760c821f4c45107d219f482643e987d24152228c4510cfe19f4825467f87d2414a15dc2bb201e19fc80242bb8576406232ec65d201a19fc801465d8576405a324c649201619fc800464985764052227c44f0d023e42227c5d51f3d112e22586811f1d112e2ea8f9c887f10fc3408f8a887f17547cc4425884a10fc3388eb0887f1a1475f44258d063b3220fc41f084a19c475744258d0a3af220fc6831d95104e209841f0ce23ab220fc6851d75104e3418ec88817102c20986711d55104e3428eb888171a0c7634347868e102c36e8e7688171a1c74243f3889e0fcc36e8e7487e71a1c74143c588960f1436e8e72878b1a1c74043c1887e0f0436e8e7087831a1c73f43bf877e109406a8d9308250efe1788dbc865b0cb420f840b07e63642196c2f11b750c861e2865d06420f0419683bf0d11184e30980431741191639987b70e7118467bb8f750c223dd42158f768c2327ac5d74449944e11245d140c781920acc06380f3094a130439a819f0e550d0e40188071012201432388a3055a188c49a86450c910af60008bad06860cac30882bc8c670a4c30482a70c4a18ca0bec2b30372065c0be47898002235445388728d7f2cf45a18b3f0d7e12b236cc5830db1192e000864a8f0f0ac406680ab01191a3659e868c8f0b0abc3194783856202bc046477b80020b1422b82bc8ef30ac4049837901191dde15981b7033205f2004c00917211dd65b18b6716d214dc5d545cd80121732189c30d06260d7a3b9cb3d16491dc61eb8c1507b11d861ed8bdf07a91d7e4e98c4513b51d761328bfb04d11d6e5d487d918721f5a05ac0b50291032e15a80ca8eb31ffc5d547578ff62eaa3aac7d517511d4e3e98ba88ea31f645d4474f8ffa2eaa3a6c7f917551d2e3c68ba4873b0e745d745c5800221ca164c2c916fd0b4e16985c48237046c5d046d58daa2e82369c6d317411b5e36b8ba08d230ad43484511942e14423a4c00105791d164cb8bae8e830acc0be439b87362eba1cfc39f175d0e861d08bae874b0e945d743a387462eba39dc2b10119045608a8ba0823f047c5d04117822e2e8208cc1191741047608e8ba086770cec5d64037855e00da0efc1df174d0ce619c8bac85ff001417f41b5856e06d20edc1db174d1ce6159872a842f085c5d5421984322eaa10ac21517550aa600382a88437086c5d5473186862eb21a0c34117590cf619e8bac8e4f1e0c5d247098f162e92382c78517491c0e1698b868de700245c8464d8fa22ea20a1c143174505060a08ba28b970ac432644df8e122e8a26cc70317450ff63828ba2879700242e5431f89b2137c5dd404380862eb206ac3fd01aa35c46b98d691ace06a41e580d51ae206a46b38d691ae6))) (q (ReplayFast.packedGroup 6 0xcdc472832108150f06190833711ca0f022dfc337064216fa219c321066e23942198f1485e30c8419b82f08c570cdc190862a8b930c8419b85c91c95101e19b8321080d0fc619b832107e106a619b83210351106619b83210832389a3e4c00b0f91207e228881e8577114415d47c188a21f0232ec4510cb91e8622887a0901f3e8c407480d9f462032225c6110895113e3088f73089d28f67d18faa94773e8c7d64a3983361d0227bc4f70a3e2b0a51bc6ab12fa274251ac2a5069a28ce17383d0946306dc0dd82a4945f2ebc168841706e60e72516c19d0435070e0e181c5054928ae3d987ab17560a0c4e78bef04d5208636d8e051c1d2076410881d055928a629681990669289e0ed8bfd03c5288e5d783730a42171a50fcef906ce3bea4ccc9e9133128765d6803f110d283e5d6835900820d02502c0971751280e184830f054928063df8b67164527fe44c858f13fb1efc5d549fb975e106c2e349f987560eb410947159ad21c546b349f7975e3c8c2ed892893eb2eac2c7819d042927c6153888114d927be0de828304d527b65d2860510821c121abc321066e374c203435586aa0d5c5dd49e59422277230fc61f0c020bd24f0cba7050606740f049cf8f561ecc5d581fb13970a0c13649c58b7a1ef42e889c68f5b1eb45d446298b6e18a2462c8351751002e19b8dc3138a002a19bcba5066e2ea2228c8c5174d0c865d283210c261142308c611175927260e98ba0938f41141f449c585fa03524e1c6ab0cea172a47ccb65165509d613a88f90c990146028803b006d14f629e852d158526fe0de81bf158110c621884109373209c20d875e936f248c44982aa936b2d9459749b38a7a14b456449b185c20f843b049ad9ad2055c6b349ab80b628645d149a9883610424d2c6ab0d5e0a9a4d1c2a70e8e14a20e5c973134106be0d781cb09b126865b38b2885f70bec33083a2933f2d9c2c883da933b30d436b499b8e221c4c5de49998cc217fa4cbc2fb0cc2171a4cac03b009e00da4c9c52d0a1900265b080089323147c5d2829315852636163842a93072e9c02f8ba70a7606740dd833493032ea4420872f115908c632682310ea922ee5d48841117510ae172874883a7074c2158bac83a728045d741c983a60724369497f84fa15ea051c0a3011d15d62ba896e92f3202c179496f8ac2157a4b6c28b1745256e26084c905c202f415549598b0a157a055c0ab0119234614188d092a72cfc3aa494f87560ea42f94949861e0c24483487790ee17124a3c3a90b8d0dc61b88338928b3f3c7f141f39bc607cc6f24943832613542bd48119c62204471949419ba619c249ac51d126906d60c981b4927f15ac2b3493d9752201c32f82f2907b2ea441e88030eb524d62b682d2926714a415349299e560cb679f8f5485e72ea43a98c470ea906a617981a90659249e13e88f291f323e45d449259db23bb23cacde30f2a379208dc11b0072045a491cbaf012a0f942e349219e960fbc7a6491f8b261614594491d898a304c264491b9f763f3a48bcba301620502489c3bf082924462c885831651243e7038e0e90270a2c13345f79c62204c71942059e9617dc7a641d7840a075c3a2400995ee0022486c2e70981242e29e8ba6920f07d40fb82a4920b0294065416d975220140b6490380a6076a461cfc70b8220547e98fe71185240616382a49183134446048ff95ea067429e84c101920a940168029066923f6139827117751cb6396873891f7112421e84e70c462e8a475c80311d523e639e8ba48c6f2e9413a8637175123de04b8661022d05b65d482750c721cdc5d241679ad2359c0b3816d055523d639c82a691e70b9c2f948ed91da2e8a478c28d11df14e41e548a19142269a476c28b028123ae4048bbc91d33d0c7ac408f811e1cea473cf591ed9239674a82d51d2d234e14588d1837a098a467c1b303561362466cad115b22ef2465c293158123267e98fe6918f22ac57a893a918b401c29e90089187207c3d085bd0f7a0efc2e884149183133c5dd48bf900e0ab2348c8070d2122f61468bba91771cdc32648b9899e149c26448b78ca6172a45ac27104fe1492459cba301d60a2c0a348b19756163c0ce86f0915f2e8c0758285028115be5a8856f175d22b632681d70c7122964aa8951177922262738888904720d444688308c6b18d440e8821114918d640c88211046207431a8bbc914b254c156452f8a5e14d4498489b95de2b345644217842e2fd410c48998b061644591489595ee1bca140c279177a0a041478ac290cf15a44334893975e0b3c1f083a49123070c0e2834c90f321e444e85c4911f10f40698410911b1d9c3b182a69117116422b82a4911306742c7870b127224d4175853d0981221e19e8c0d0681221641a88838ed220c243fcbaf0cbe1d54102874490fb174c626874e90f715bc2b48b2890eb161c2ca8b2290e7079c0f6852090e307d40be486f967a2c922a4c54910cd21b617d8ba090d72ebc16884a5095a02e435048699756086c5f1821c8bd32e9c2f4851690cf15bc59248658ed22b5456540dd861a037441c486391021e2237cc45f0df12186161874890bf0b9c3a4485d906207e44298baa90b707fc0fe82a490a30b1c3a4484b832e1d02238c47108de0a92423c0eb087a104241fcbaf0ade2ebc23984170d811aee3b486ba9073) (q (ReplayFast.packedGroup 6 0x8c41564bb58d6a15c44e8488390a61a5c4414bb3864e214c5d8c697106128ee7aa8f570dc23cdc3c5478586f6259c5d741f182ee1e120f4c1e903e21482465c973142a27423c2c2930f091f4e56a88ca8f9b1f4c3e68e311c6638a470e8c051c35272e4708ac0901f2c9462b8b2c901b06f44e5444f889e203a209c44f10190f161e2841281ab03546f8480f9476203a5baca3b1f8110962ea8f511ed5107e20f88e5084a3b8a56ec41f1dbd28f620f8edc8bab175451e444b9ede112a4f8c0ef16e91a6e076869b17451ad607686b5174521165d2884517511ace07686b31745217659d89f08f6b1ed43b4883510b926460c3860905aa1712482c01f1209263618b82a50df22b7243fc515132120fe43f8ba886fb2cfc41f4315862a0df44c64a9392ce2a4a5bdc82716f52d464b08b5082d70e240b54a958ade2a52541c88115052ad62b78ab48b272d9c5d58593145928a60dc8a2891f710e447d482f8a2a147c5d287690c751ec63d88657105d2e7e3d98ba890730c4441c4b9d88ae0b9c42846cf8b0a1b3a0bcc18702f10e0e237838297370c2c2348a4c856f25343178957056d192e22f8375058e192a513ca27174d2e660fb80ef07161e0a49ac42712692e5e22b838705ce18fa081c103024a130a5cac7af0e5e1d8c39c4887910e2eb2431c96510c50ef616a83bc813321b45cc80988cfb1f1433e4b938512214c29247978f2e2e825c8cba3014a051a5bcc51f16f110ae3d4842a971f238446f82a6971b2d8c5964b8b967e2ca25c4cb6716512e1e234846b05492e163d98b24970701fc2524b818e5e19325bdc9e916f62eb2305c60b05592dfe7b6844a96fb017c01b4b7b974200fc08e4b79899e12b24d0c961167e1eac4d04b7792c22d425bac0f105492dae06f812096d32e94302870496bf1ccc39c421d97560a0c0cb821c96b72d2c3814b59926a2eec460851b095925660fc895896a32cfc54fc7ab153d2d3e2db8ae4934705e41534465823a2f9c08a446388c611941524631975218c432642759752211439e863104e917862f08ba28857195c21545e180b617823d3c441082105e60bc81750f4e268a5a4c0e301ce0a925a3cba3028e2f4c0a446118c222032211c42317752d0e7688ed8968327a45d74b3393d2275a598caf510c92c9e7aa8b21947a3da42ea4b1b9bc617b46f24217842e2eaa58ccba1097e30b43074b1790a620c2589c82713d22ebc1cd82d11759057600f801d1ad2359c0b3815d17421c545d14b1191b228644e84b0d968e1c0a473cf4311ce112a585c8d915c92c2677c836f1df52c1e44085c48f233be460c8efa887f1e4421f4b058f2a287a581c96b06ee2eba556cba7037a2ab2580c76d157d1c8e50c89e913b9055e0ab8723174115be2b78ba895ff2e8c14281468c633144318416b86ee2ebc4b5871682cb23040b2816b04f92bf608982aa95f72eac70d86e91c4a38ea263c52d098e30545534a3f974234f451f4aeb806a178a574c19303c12b9e1af8c410ae52b964ed8c4113a1266659f899892eb237c2e24905892624124b8c4c1020e1322373cba910821b9a33cc97112ea0a9a215c9750cf2172a1c1c38305860c042154ae3838a0034188803f15ad2b8601f833a863f054c0aa831f09251b6e72086db1c36389256fc3770b0e17ea135c26b17ce098a0fdc1f903f62c8a56ec2e306ea214256dc0e7006d2b5e1528607006d204630282f48bef20442fb82ac95a7259c567c9e913a52b3641383408c1b2eac2c7860c958f038c55e4ac59c622074719433d975a0cfc605833c8c072eb428a8602808b011402481148d83209c4f48bad0d822eba39fc73f17492af6056873a9577033406782a4956b2cfc54a4ab394763efa557c2e90ec12ab629a83349557302c1d04aa98a5a1302553c52d09912a9635c86b7054d2a8e5d782cf15352a860a08be5028506065d48181174a20d43264a9f96ce2cba54ec3d718220f5254dcbaf074a2f641cf4a99859e0aaa54bc19704252a565d782d1175e10a41d24a7981620f5a502ca79055521b6502886c95271ecc59f8b2e94d329a45d34a918f7e2d945974a8f80060fac1554603975a0c143014a8d8926052a541c2d505f22eb253fc199098129f60c08ba5175220d43d98a7b967e193253cc003055929de5d682d10c2929d645485c494e32e9c0ef8bd303c129be2148a5494d700bc0a54a6394c62ea2534c05314cf0a5419a4a658162050a531c7b30cd10d2e1a5806d0281298635c8570820b296419981050555297e7728f051da21caa3d6c7ad03f62eaa52dcb65164529665d1814f014e051a08bc11700e6046252bc37301be10e44d444e589ca0b4252acbad05a2145419d4a5397460ff461d84de94a32eb41658730949f054c0aa8bba831f063c3a04a4d86ea0b9c4304a4b824e0aaa382cba50e7a2b543824a4991b22002523c0af0ef129167e38815103e16f47e98fe70f421ef42e889c694872d945914a4188522eb251fc1a907e226b46a84341975a0ce460b834091872ebc1cd8c1b0739200650c86b113a10fd6413844907ea276a15bc2b70559114622888c28f4711443d146118c22200221fcfa30c2210fa324c4510c911a0622886808bab18442ea47c5866e1f12341c8e50d05104e4728412883f239420f47d791ca1f5a17ec33705f9035619b80d48817) (ReplayFast.packedGroup 6 0x1f044e2449b9c7a381c342449186ee2f5a243cad50ed22b021b8c521175d06062c78bde822b242c2968abe808b03445d180df0d66011441380f5943223644ea404581ea011424382b301be03e443680d701b6222c0688ba304ae1acc5d68ba5022a21b453e8777174d04565d7809517521ecc6408ba70d262eac3bb858f02fe06042b78371175a0ba429d845b022a13321b8ca1914922364615837b0c4a26dc41783711111121e07a80df01ae036c0688ba3049a1acc3038bad11162e9c17380011432292446c85ef06f60c9c3a48ba9093e2e946408bab0b1e23fc55f4115890e0ce207ac0f517521acc12e825701b603445d180d7111601144368ba50f6632045d58a390936060424886bf175903d630382c51759011602286c905aa035c06d888b01ea03445d18257049a090c12e86b312ce2eb416882c5059a181c5d48ba50baa320408a8bab0c1a010464546c9808a2ebc1688bac808b1b44303800101be095c1308c8901a22e8c126824304ba1acc50c8a4911b227541bd896712fa0e745d78327175215bc1f0856d07be1ecc6038c8f10a62eac5d3819d13f2084c47880b318da178c4f080630a4e14f426f862d0a3e1b24022802f0671323e3598ba90f6622145d24c8d8d0a1a2634483c48da30acc07a80d11746037c12186b31432292446c89d50bde30ac4bd83270c4a0bd402186d1022932260688ba301be323435980d101be32245d14c8d8b8e0dec5244c8b947202a40bf82aa9913286446c8122990f236440040f581ea1acc06f80d117460dec588420b8a3e2b0207bcb3d170903d606f80d117461acc07a8967162103d610580f701ea171a642c063066931ee1bd8967074527f605b88688417036c06b888b174a1da463d89fd00f603445d18257049a09743598ba919022eac64383b104162e9c0188c85099a242c29688d9157d321e5d58213033a2e9a642c127190702fc1554c8190a61e944424c7f893e3062018c031008e178a63ec07b00922bf263dcba501a22e8c12b824d0d662e9c63b885318f62ea2221c443079531ee3d9888498f325ec4114c779756067443449fd974a03445d186b30b1e27f45d58853110a2ea263ac967171527f62c789fc98e71e447724c6fa05a164481746db9c561b6a636c87303d204a2635c80b04562eaa0f7c64d03de1d52634cdf50f5a37da410cbab1c3a38a441048c98f422dd44644c65808e0aaa631cab31fa5318646a88db054d317e309833a95c310a4570434588520d1217cc2d105f131763958c5b8dba1a0a301cbad055601043014c5985a23162309c613174902360578379011931662b484ac98a30a9430384770f05313604d80bf10d1312e1688730868b01041a243d987b22f8c1ed4c4985a2128a51fce31044e38ca390c5b913dd1c7e6b48d670e421c7c5de4679854e19e42e243f18b0e1bc216bc0ed07e228fa076cd251a4e0b5c0768ba297d738447128bea97c302c45f04c47947a3bc21f8c3f103521c546a94c4593e210e46024a7f88e20ba453f4c4388e21dda620c76d0e710fbe05383ee98770aac167854695332a642908c3b055530fe1f280a70ee130ee13e82fe98733be43178efa986f02c45db4c35878a38ec72742b79df20adc77d43ef87de1dc2618c375054930a605d82aa98370ddc3284bcf934a2c425dbc3d118360f4a4cccc29164523964fb8b2087db11541f646518a4226c41eb80a7055517564cc8bae866f1bb45db4077873a01dc1d24321979e175419b88e5064219447b543c5979e0f12341cbcf0d050fce5e783f28fab2f3c3ea4347979e0d1a205cbcf08150f065e783c088672f3c2194333974610f41b980b10ee20ccc2904c2f8ad211542564c2d96ce1eac59145ff975e2cfc2ff4c2b81be2ed2614cc5316591c8e34c8722984f1eb4197852b175130965d782ab0a420b2c1d14c1f911609f42c545cb90da172c3dc8ba885b30b643a44c1d904e23642cd875f1742259c2148bae98331be460bc5150a19057e21b815f029903a61418262806f03a402d803698270ba436c809b098130462da89ee95ff02c457f437b86f625ac5d7406980ca01a41094c0f833a1332605c063066930261ed807107a1301e2c185911655301620b837308212ff62b882b313192fe61b9837b06c914ae4b3852a97ef2e8c03088ec97eb25cc5914bf38d2e20dc41849c79e563d143ff8611102a207c2de89c70ba21ef43d08fe71fa62acc5bf8f59104a1b8479b490f9c7e1b6c374890e97e3000c13e4be7903a2ea24f7c9ef17ce23423cecde30f3a37925f6cef912ae3bea5f5ce3d1c0a1a1228cc51917591cfe39f8ba897d300141564be585f2145405cc0b909592f86142821297bf06745544bdd8f6e1ee41534bdb8e8e1ce24dac7ab136915ce46c857286bb23641ae4bd98a761ab25ebc78516452f562b7856916552f4e5d38283037a15025e8c0b1087a0f425e7ce5d108a396a06ac0d51ba6376a38ecf111e1e0dec4b58bae8e371c6c38e82ac8a8715bc2a18b2a979b067c55642db85b61d225e5cba5106a1c12356c5850a6d1aa635486ad054d2b265648c4f157d2f265d48b3f0f560bca5e3cba3087a0cca5e2c2f70a760ba45e1cc2109852f065d6841705a20caa5dfc031008e076a5dcc32f08c61d022efc5df04cd2b3e1768ace96db0ddc5818acf175d1bce5b686f2976f)))) (q (q (ReplayFast.packedGroup 6 0x2472396c7430e5932565d1844519292f4679b871b104a2c842258bd0837306e415240dd80be0372677c4390821335e7028e0f19ae2ea2676c6b101e92fb65d1814f17211f7e5d180d317460a54058843d020917de77287f50fbe3be477d8bed1de2253451e85f7199338ec1f9485f90be0a92217ca3d19910e56217839481cb2e8c14580e490fb21f45d54ceb8f7e2d945954ce99e0e1fda673cf210f15339662d86e91751338e1868c888c53383c57d440596ca18a21f4c40507d1338641b843299bf029c0a44cdd8b0e11dc2af452f80c614ba2f2c6b10bc9336e7aa844a99b31c6c2254c3d95ba3bc23c3c1ff0f0d174e61e85d299532eac2c381fd1951335e33f8bea882b1e9436487da877f0efc20a4cd595f60f12669c3030f4d33460d4867099933bc4662cf0711fd188e6628f2a89b3188c26c4a5f9eaa297c7f349c58f4a2fca395ccb3138a2fb43958ac518b5323e7a28f589887014c13e4bb985d617ca5b7c0b1168d17467f185d0912b2dbc44a4ae3829e054c0a88cc894ff2d9c59740138026003c53f4015802a004c5dc48898402004c62148839076220a3eac011001e2b8a20fc7d5083d0d1e1a3841e8faf1f543eb45bd868e1f5a202c5bd08090efe2de83be8fef22243fb495391123cc247fc8891e5d035606a88fe87e739541f948bf9bde22fa04bcba90e761de404b8953175d20fe125883e988b0c0c6224c51920e314237ec6fd17552e762db8c8e83af075c5d740e581ca2e8a570c96714890fc61f88baa94572b845d641f182e607c24c8c17b1321241600e890492d31eb4515432391c60c8a103c7ad040d09de42282768f5325a43d4431588ae0c52514ca29174d20e61ba8b9c83071cfc0c1471b907227da341c4eb09da124a0b3cd691ace1c6c0b344fb97562e8c14a80b109f60fc22e4c5c90d05327e3088f59193d333e46c8abe99771e944184c97842601bc10d46899c761a225f5ccbb17d5231e50888c69617284458547bd8bce19fa340c7a10d021ef25e8cab31f763f4c7e78fe71fc61e842e8432d865a112a4e2cf05138928d62db8c968dfb160c1c48ba317a20b9c21e80b107e207f40ff87070dfa28d2228cab308a1333622a80fa999711240914cc982aa11542b28546998b3b6465e4cbb998a38ea604cc0907b528ee3fc8f431975244e1748a3a8deb16f448945d185761a042de86f5080a17441f44cab888a32aa4efc9df141a276a663c5b7167e2c92657ccaf174533163748e1c8e37001438d4cc395422e8a64acc951745197e451865e998338c47198a8f844e2a3a53cc43d14f12a860588295154124a64948b20997f2dd47e94c9788720c0c64b439580c60e524a8cef912a23bea31fc4630c7d28e677c8efb17da28e2529c62314a5297e7e9844b156506ce0d986d48f2327143c88a5e997b3bb46594c3398662e8a0b4c16902c932ee7ac861116fe2acc4f24cb99ca60fca519c583054a11dc5194c09981232de0258afc996b37b445f485f9406217a655c39119551ea632b87a899673c0c4e24cb1967e1ee45924caf852a0d8a3d4c7a9138532b61a982fe995702b41e84ca9832e1bc2653c5e71c2132962f386849227244c651c68118bb1bd42e8473598ba1cd236ec6dd0d061cac15b873499433c0c4e28f2a8937384424d4655800a195224dce1b15f6389424d43c59c9e0f1264fcb7f102a2acc7e98fe70f42133264ecbdd0a55326e05886fc99330b8c3a44a3b9812116a315c62b0d05039607280ad0281271e552835c90733cb479f8a3b138e3d52354c0a7168d033e02d80cf1071187635482a70c4a0bd2217c42f0c3926d659f89b4992f0e2420e80df082132560588aa09697284446c89da968b20d45d447b196962d145de46778cee1ec2649c72b0e69324606f80d10d6a2c445d14c8f871210744234c8b857223f232fc94d126d075e5d4865f03ae0bca5c2caa1174503ee59f8b8481f303ec07c833a8ccf2ea45a68666917738c46358e32907f2ea442088bb107e0ab25f0cbe11755227e44f887699130e2420e888e98df0a0c5d548838f7e220a2f7c4ad095215bc2f74c6981d6234a280c50117512db61c48b6c9867293c0a54501969a12fe39e8630836706cc25f44fb83aa0502277cba709fa13ec27784ff0a02264a615c9e90da92a3e63582aa8f7b0aec37a87bc87d73d2c1f58f4c8bab25742ea42059e963d344908a8f040916562ca8585165923ee4ab88fa97bf0ad41564a4591b21c8a306c60d097d1b4e3d58b65165115de2bb896e87830f0439a41ad835a1b4a49bc937186624ea51cc94d055927e613f8266938f176c79047bd8b7a1744489471d8f7a17422b2c5610aca2eea190cc6f138d03b638e8c6901da0c824f2cc6f14890d5e63480ed06ad114663784508e6b1c7439a47f78e3a1fda2ebc71d0bad0f060768c69078116fe0768c690b7d0bc607682f08c5703b4634862a8b9303b463485c8880f03b46348406835303b40d445e798d2179a20ccc6901da10623e4cc690f91002e634800b1c0638622decc6f0b79174663785d0938b1c7478c48ff98d2380245fcc691bfd222638e8f1a8bab23642ea48058c4a24c2368c56f0c9907be12581ee8d93201445f460d83a60cea2f7c73f0c9906360c687408bab27a435289e488671a94418440b98d21c74076840b0e6a31cc21944cd98de) (q (ReplayFast.packedGroup 6 0xf0c42987bf174a22145d441ef8ade2cfc3468baf18423122093c19d01d21d741418a31037e21145d280af0e760f0c10f886d1752202c3d5809705e61d445d08b3516721a6455f89bf0c822bdc3bf899b095d02fe6cb8bad0612366c5d38401081a102420788e3174607bc5b780b1052a050405f840f08022eb41878d9b1b2e102447183dd0b1e049c6cb8d6b1749049e5d38ba3052a02c41e187bf16de368403c81ef04fa067441781270ed22e92093c115024e15ec155888b08aa02dc1138ba90e7634244368baf05a2291c2518ba10ade20dc3aa40bf81d21d7451881d1039a2e9439d8d6b10da01cc2c783c31a9a049c1558ba9016e02fc11387ab0c7a0bcc5e4856f175e26fc168851f09450f762438ba4824f0b84261812707b936865d180b11a99367e50d8af30b99367628f8ac09b37366c1878bac9b37241c1848bac9937326c5d144519f66114229bc90b15ea163c29b4b6f96de2e8a0f7cba3052a07ba6ccc58f0be9365e1868bac9b2b16442c38c74978f14841ec40f38d1e2ca2042c0f3005a02120f7cba301622f1a0d9c1b303dd30a628a832a85870b0c5d7484983c2360c614470390921c0a15fc2bf05b10ede1db83b9042901ae03a806b0429364e03e807104291f763d98b3d16551bb6436809504fa17ba161c2c3073905a63768ba882cb1f7431c405780ae145a0b1c16502d2058c13e4d91974a21043824d8f829e1e5a6c6cbaf0836024c1ce46ed8cb61bb26c5c285120e098a6c4cb2b0c9e15bc61d4d0f8bd2078402b8d0e9b0f01f4038821e81930b1c06482bc9b0b1324173827d1462360e0f08033066936063588a19024535fe57a8cce9afb09f42f94d7b87ca0e826bccad5174935de0498ac68ef70b9c3bd427b80ee32dc1d242778ade01da04ec277013a09ea6bac5a111612cee59d8d2e8f0f024c3c34a6390da298a30ec6970c3a1814336461d9ab231844bd861c9ae72ebc21480411849312e5d68515189535c6172877a90fb2eac47587a510f935be2ed8f589adb2ebc1ba82c3074535ae57a88d91591270e224843d13a9217626b885c8f871f0c4e14d658f5a07e459543d585d622ac1ea4d638f562d9459541479746055421b81468e731d8c39c4d618a820784019895a85bf0b7c155479385560b342a346498f2619225f5cbeb0789357e5d4883514f51d5e155827d0ead357643689791751356e7ab8b209ab3318440040bb8322078405d88689aaf29b417584d70be5085e5d580b1042d3556413836497cb0b445f24087810e027c5134a7b94f62ea26a1cd43175134964b38baf059e34926a7cba315760a9402d814a94a32eb41a98a19024627545d7882714a135360ce8295043d352e03189308f131ae435b87888edf29243b6876f0ae11e2615385710f1135264b387169a6f01d469b4d479a520aaa047c0a1011d351659e8b2e99bf2e8c0a78cde9a871ecc41a86689a8302b439d490580ee1852111c905044608a45dd451190aa1442695cba3175602c414a8d2b020934365d3853500c2343269fc04314dd34e65188b7c95572ebc555839e9a6f2ebc03e8aab1a65243e70788211c56243a25fcba9108212fa69aca1111b222ac4984d3380fa01d41cf476186ea0b9c3b04d3187ca029c0a780ca874f0b441d341438c12187203dcba3014e1dc403d814297d70b5c3e28ddb196a384420c8beb175111a61738469030113367f387a1099934be4b38b249a5b2b5456049299e423d3449446a99746053c35445c99c3a17224e4cba31aa626b4178442188422722554c5711649195e5d486570a0107ce2338aa883d7378c6f28ba703e607aa04dc0bf01360852695cbab03221bc252dc7bf14b534a6043809f14e129565d6841714a90fde3df8b2286f70e7c1bd839f07362c4c1fb89d28c3725cc30d4d2796c62fd2692c78507c22a6a691c521153520b63d680e9105a2eaa1ebc3d7089224c2044c08901760852537ca6f175934862d485b117751d4e5d48b3d0ea5347e1b289db1a3b23545524b0d93ce2c32265c4cb060a2eb267dcb3f152132063588c80899733ec5d48d0885bf09f416f84ca95db2ef44668aec87872eac0ce83c299f706f422e85350b6a143428a8bac8e6f13a42758a4e817302e425244158e6e105265dc28919f52bb65768aca9903214c65d4b2d8d6232022c9cb25165a1eb42c94d1b90a61efc5d84d19815a084a52fcf3f14be1e8268bc0af19e534562eb87f89a2728a455d429985320f2a688c2df06a60d42687c191055522f613f88bc9a1b0a5437f4d0b91fa09ba11acba90e6e1c2411a875a8e8f1d1c5ca4d098f6614aa383c43900c202c414a87070299327e3d98b3f16492ec641d8bb097131efc5c44b8b833a2a9a3ffc1bd0b7214320f5c1eb0555127614a849c83bb1ecc5c5418b9db2077477988ff0fb23d0c3fb87ff193d00560bf818b0029341e04f84aa9a0b2b445654d038556116c02b83509a030a542a0442b8d6e10aa4a2cfc70b82251267fc7af170106e60e081b899fb026c05e8a7099f7067c19a4cf98322087a67bcbab052a33ca64acdc31281304e2c18c1298ab2e8c030829519291d5e0c98aa68e9b1d343ab8c55175533d630f82a696632364598457f8afe110a679cbab0b0a33c60ce8212945b2eac2c28a2c928319f44a088be8653214c19440138b06004a3a1c19309aa) (ReplayFast.packedGroup 6 0x9845d68935175200ac5d180eb01a22e8401288e304ba095c12686b30f660d7c6b5818f00aa06645d340558d660f3c5b28a2900aa04d409b877116da2f5a02acba70a42360c029853318da289a015cbad004a00ac471824d0d66103c50c8a371b0220044ea8baf0f0a25ec1bd84db09660c2c24f8ba50c0e01544468ba10d82187468d8ba7175205d43e38bab17aa14fc2c8806889b7009420788e304ba095c0228ba1174a20044bd86b3143228dc446883b162e18745d587c70b1e20c45d3819d1a020452259c76f17190dee50c802511c6103c400897b146e0acc0228ba1174a223430e419b8ad21372012c4db175e0dec2b4856f004a2e8c12b824d096633ac5d583cf1072066c5a444b38b823b445d680251aa606a43e280d50016136c5d7837b1c0a384c3e6856917521ecc5d180d1174220dc80d856f01d63d8469d826104ba095c12686b31f8e23645738f3710722d245d288851b861a4c4a08741079e383c487873f09421f5c31c8fb3174e374c3f18bc10ce22bec7f785e707e6323451e818a831f05fc0c7437b975a00945d1837b105e136c5d782d101c6039c130825d174a2cc46b584ad096630621bdc0251aa606a43e280d500161acc12b825d174603ac42580d11742236457384db175e20e45a48bad174a20ec6e189411c2a1f343b485c11f8e0b447688f3720363d8469d8261049a2e9c6e988b103321ddc33887bf0e7e3814418890f0d4e1f5c7d98bc11fde179c66b83f3147a062c646858f016236643f18d4d0ea221b41bd8d87022a21222f3c3570bce19560ae87950caa07aa5e0c5151325212e26d8baf04c2095c1bb84dc83db07b45dd46d1975a0b443988c4b1b39009601287b31751009612b825d09b601145d08bad049a00946ea8baf05a220bc5e080ef01e21acc5d386d10ed22e92368cb171756217c5d7841705a206344258a230d421cfc43686d09bab20dc5d440658ade15a43c34025949225ec4be8785175a30743b78baf05a22e84417833b004a184c0a182b30ef60a940328ba9138a0f0c5d349fd832227f26e8cc6d17652c4e4368b129b9f145429a850c8c1b12bc3064dcd85a21a526e5cbaf06e6224a6e4c45b1895371e28a84ef0a1933fe67f8ba88bcb15bc48844db89b62e842f28ba301d635222f2c4db12ce2e844f488d90bc90d3e427834e89c32eac0ce862689b7037c0688ba3063f23646c0418d82fe063217ac8e105e908b618f84db09c2293a106c20d0459371660386509b832ebc2b489b69af72ebc04a8d7a845b08b431c4bb99272139c5dc4d179a2e2eaa6dfc28b037a03446dec27304dd36ee5d5819707e136e65d7856f05a2230a29fc19f032e0a94158888d054e14fa1fdc3fb104e1d7a395ceed19661cac77d49af917626ba6dbc8e3061a20026b0c4a3032202f40f144cd9fa6205c26641b9974e06742968469015206e46b04015974e070402d801483172ebc79185db031536d606986b313a1118e23182a508ee32661628c9889bb160c26e4db3974e0b9c29b4db1833215ea632c2270eb526be3748ac51756000c51f82aa8ce702f463240db8ce626bc4d3401181b600fc0084daf8ed22b02036c06d1b5b01e410a4bdf8f2a2f7c0f54bbf974e14e40ce8bbe962f1efc58b4c9d865e157a4e5c97b12fa15c414989ca8aff16b42bf468391be238464e46298d06293a169c1f917523814314413184e60b4a096cba9167e19843aa40c1818204b40988bba9b5721240c982aa9b532ebc20d8a22991b2ea47028c8c9b4f1b245d44c8d9756386c3748c8c9b4b160c1bb89b09b470ddc592473b967a1e1a050c09101421cea5c4c56f0ad22e226d0caef15ee23aa6cdcb950e5e1f943ad4d9788a614b44a18ba30bea1d5c2498d7180a6052a4cfc87b05c2267a399c30d0ffd19165d48b3d0e6635c43224d85888e1bda6b8c7e50c7134e62918533177532162b78545165525fe229897e8c4328c42ee46018c02188417a4c538c82287a30bc8db0c0a321417a45ed8bda185a5c6caf5157d25365b18b8d18a62c8a395ccb30e56253477c4af9921624c2523ca4713191c060cf83f083672ebc5d086a513d220dc33081b30e01173657c85cc944b2eb41868bc08b9b28942e64a55975a0c3452a44af8c2612ba698c43b0795343e2b7856915513406144885303c2360c35e895a86e3007400b878512ce0dc454e4c5f975a0c1462f4c7199fa34a42514c498b6a17ea5f5c43d18092dce06a8dc305f9281e2c88b7287272ebc5d08bad0852281a070cba100860e4a064c0e101912ece6878ba690bf0d3442f460d8c1a2e8253fc7bf1765050e19381428023004469c4407880e2faa11ac2351749298e4b98a7e918b231453147398f8e1ce200acd01174d003e007801486530ca45d149c590a627123c3cb2b18e22c921c2c3850f0d03361808d70811f03340474963812a34c23e1c3910406035c051475992fa1f0a2e9cbab0ba61d6233bc9630ced2226007888892eb25ec4ba49798036005c0f54641804200740f543d38b1e0f4a31ec86d167e1eac4bc43dd8512214c10940bf8b1e02fc6cb8d6b174902fe5d38283017d049e4be88b6817f2eb4471840f081210345d38d971b360c3c18480bf024e06741ee80af0152222c5d28769159204546c2853687bb2eb4471840f081210345d38d971b360c2405f81270d62))) (q (ReplayFast.packedGroup 6 0x1be22cbc8d714e906b60d581ac87270ef41c98597141119265a2873f14fa095c5d487cb0eb518d65d68baf05a20dfc48245c999ca17222a5cbad05a228aa28ccbaf08520e741684399909a21f2082c1050d622e8a160c073168d05260a48bae820b041446c8af515922e92082c1050d4a2e820a4c3e1154504165d68ba9174a2e9c0678519175e1ac421483770b6a0b043df81050d661d1c5528a6100022a446a2856f152a139444982f901260e6422e8515054a02e40418b410926157c02983ab076a052228cc2c11752310a160c2c1174d12c620d888e858322c45d584b10a96041435b8ba9152615742a6855b0d4a2e8435886b315ea23641938acb0c9214645d780b1058235e41638a9b0172148424986348c9312c45d586a51742216c0678bac8c6b014c2ec454b8d4a2e8435880010e02216a258cd6b1749041608286a517410e165d18061195d0416082876d0c921ac4359821796ca2e8c10b83851b762e9a1c2c4771a322e9a10bcb6516c616446958ba6820b192408286b117462c7458f8449087a2a943c48d1f042e0ddc2a58baf1506262c39f8d5f1749085e3588ba3087a04142228b1d1a3a112468f8aa5114e1db45d48b6517562c7c5878b5d16a61644359821716ca36ec5d3421790320e146a08baf10da227c4f38ba7042e12c45d4863505e62e92258c93b15e21f7c25848198d622e8c0828aa5000219241528ba7019e2eb23efc83310321d523b6cb651756192408286b1154a000442d8ba70e032e8c0678bac8c9335ac5d245fb8c923172082c76d1afe1acc3588ba3174a17ec082855d17522d945ca8701174d041658e8b1f161e2e9c46c8b6316ca2eac62a8ba3052a02c45ae8b530b222ea43978b95106a095c0cf8a81150e085463288190fbe041422489db1276279c258894b0c6917ee2da8b65175616445d7837703f217ea68ccba3019e2eb24ecc8e3061a2762615cba7050607e40de8c2a92072e9c14a890296832ebc1bb8d228d971e9441986ca8f231e446594a6b8b6a2b7a01cc03914d52c0e46c8b0306ee2d044ee4d018d6a1a941314cfb85760efa5ecc2e517b1335e04f858a995b21b4179452f861a16cc28641e3974e078c29781e0991b0bac453818099130c140de8dce8b8701842e14c4392ce33ea52bc19509aa13124cec5b914ad183e4ce860e98572e9c5d5852d00dd055e6b48d6702ba055c15b401d803a005c5d78417144530a65d1843d01be1aa231ec0af0c7a087a1edc52105560b841ed4be7834a2f9a60dcba700c22ab25c8cba3172202946d641dd92c207725efc1d3082e03d2266cab309992f4603e807507452f1e2c88b671a312ec63478b2a971b243c65c4b6d8b72259c38b474b97421a943a54b33906a2e9258bc5910a9e2c8a57fca3101d12bee05f8c8894b32e8c26984d5092610f40a58a5918852256475883b112927f650c8a368cc72d943d581790cc50f662248a1917090b8e4fe8baa82030b8c08083d8958b0c9c55f40bb974e02ec5d544ff8b2213fa33ccc7d06a1041e454867880df2e9c36786ad020e01ba53fc76917491fce1bb82a5065e35da3ecc7d90fe631cc7784a678b06306a51fce05121d0b065d782c112b519c650c88a718c224c22d5c2d70ce1168e2d185ab177528b6249822d05c217ca0a6c14f014e0532513cba7033a299a4adc0210036348c5d742d39c8e0b4c1e249579bb632d24a0c2d307e524d65d7812915351d261858748831f11640c7488f817e223a425cbad062228aa41dc85511d520e61568957189504265d782ab0a420b841d281090be51f8e6c1895b03c11f1e4b583890ebd0b2e010801b05951e7e79b8f231e563d146b7841313ee112c559881717a11dbe22a89588e9730ac5d04741974610f457f46df98522eb2009c53b002512f67148e3e897712ec25e83348d97213441846c1911a346a353c42917591a4e3ce8bde8c3b0dcc5e34027970e009c2a045e7906e29fc2c3c6530eb1150e2148baf104e259c4eb437181520dc202bcc6d00ad14fe4b38b32859714841658cac89b7259c26d44df97460ff426f80b307b913fe5b28be089b727a44eb434f90660d3a259c2e310c1126e2c88587165501be5d5819d1b0628b4679806f1b55103e41d837b8ed210ca1afcba700c22e9c0cc853b06690976436875084af2ea43d98638841713cc105424d80c6242c19a42438b22150a034c84910d1009601280691746039c071888a836723645c6418b8ed22ec2034c25d004a09340228ba1174a220c3b48bab174e163c0ce80691116009c46c8115066904de4858ac8826b2ea45d78967167e06ca079ca3f0dbe2b1202acbaf0a422aaa015c74b0d961d42012c6b304ae0974130802511c62eb40158ba301a203ac5d48135175e01545d08d3b01c6354c768824d04862e943d986b3110a1da441b88e3026e127c27f82b30d260f3c3a08617109a215439f8bb50ae22e9c0f08a0d13a627cc079879f15a21c2209bcdc30ed2238c7f784871f662e9c08a8dd3174e1ecc35988850ed23d8409b818b16ce2fd20c5c1a90ce2179c3d9901b0b823f1c0c587f10fda06745918b950c2e15c2121cb6d0335062e0d487c501aa250470a8e110db6126c1f98a3d00161f343eb8f37191a062a09bc8b1174d03ce6ba80f2826b2b4c5d04055974a00940158ba301c62eb46b5849f0486) (q (ReplayFast.packedGroup 6 0x2e92028c025021e30040fb81f50b8a2ea43d681f91a122ebc4c6805d062e014412a8ba70a6a017c5be81d9066a17a4599861b1b3e143c2908211041e2a743c28b2510ce2ce40e187d51759070e3588ba10c2604cc3888713174a1da446685ec82672e8430984af16260b7202ecba300ba0d8a087c10f175e00940e28ba6821f009408786b1070a2e9a087c025021e0e145d3410f821e02345d0802506f21e0c4368bad0a2a2ea441b830505a2183438887b30132142c2e2850f06f62e92087cba50c96043c15282af038602645d487b3174e14d4141805f066a067c29485711621043e2308ba719122eb207fcbad06aa0cfa04cc09917490376054857d04520862061c22509da24fa04cc6ef01321c1c5d3409d975a0d4c166833e8133117c04c8b99038611844f887ff175e16e45d38283099608d413140998ffe2ebc18c85b908be11844f8809d19de0d3404c89e9175a2e8406e8ba6813311842dc831908be27c404e8cef069a224443680990ffe2ebc4b3845d0dde2ea42ff8d0905aa177c4228bad0676317c01f8598813b21b404c87ff175e16e422f846113e2259c22e8421013a1eb460081f71752070c59f824b03ae030c4368845021e1664118860b1741030e07d8266813b02741418ba6813b117c23089f10ffe16e404e850704c502765d784cb174d026622f846113e211743ff8baf0b7210e418c8ba30e821c5c14289070df20d345cc841101fe01cc5d48d0904d2030c099809d01311ffe32585b90ffe11846228bac8fff1bbc3838ba68e2f10e45d180b100ba22ba383c3190a6a1ffa377c51517591b4e422883504c9071626588d080a3071402845c58b1e1c045d3450b83f229aa11ac7ad03f214ac5d440a392160c4418585050a162bd45d386d315ea1424186830b0a162ae45588ba70e0e0c4461389670e2e160c55b89df15de2bdc282890b01462e9c55b8ae115a622fc5d140a3974209ac648828b0eba20b45d18845174a08d45d4875f1622250c2fa8b3f13ce1bbc47582f30eb6262c39f872f1112269423b849f0b8a028c44e8a048da72eac0ce858f12e21b4a45fc69b11a51c5e4078b3f17511c1e5d4830d12ce1c5c5d08509061a2bd43838d0912ce160c55b8d8117462e9c285850512163244148828b04de36fc1388d97014e1f0c0a3849f118236c2383c30b0622309a0b2cba90e5e05945ca46d3974e2eac0ce8c2705061af4034467993d610743af4033974e06f44f0803317a510163a78cbb0e990be639f873d0ad20be21e9cba302a235c21c3c80f164a1eb4458431b8c122b220f2c38707162bc451880eb051614ec1748373175e0e241c68061088a2c7458f840503ca2c7c1b98baf071a331c5d441e597522cfc59488bf03ca2f143698b631756362c05881f50e0e0f4c18d80890cf1101658f8b1d070e0e2c5788a3101d60a2c1b98baf1162098c2028bc5117d2c7e3d688b10f562ea258ec389071a16444cc8ba895e30dcc5d78389071a03ec5d448bf87120e340ce8bab101e0dcc5d78b3f17510b5e16b88bf1ba616aa56ec0eb0516098a190cf21175e3f1c1904aa39c0a2ea461a83c50dd2387465246dd935e1b72550c7691795221e020888694fb29f45d34a91974e018414581d895072e8c6a8871505e12a066e181a894fb0f941f08dd094eb370c3424a6597460a545324a71975e0dcc4db4a4b9756216c67b4a3d974e31b45384a09974e0a2c60d48058b060ba4655417382e6318440249c5912620821b0c4491422299a0b8c06106c105be63681e10a2e064c0298520827b2ea43308b4d097d04ee5d7816f027604f40b883e3126a0b1c1528995136e13b41128566933b12ac60684a692a7316405c8a4a929706742bd41a9835222fc6e98cd0923f370c33e476d8f921db21a3c67f11261f3425e83468f3f1e7c5d748ff9e1223fa473cf0912a51fde78487f691bb3c1c4a947d995ba1f6246bcadd1de522ee51e87d887e738f41f943c59c7a0f1244fcb731c29002e5b9800a81ab0354709489381aa385233fc0d500150d5e1ab867e8d0b0d5c342467d86ae384216bc2d70cf91f1616b87c4835306a433e47bb8f76366a30bc6a30c2d01be0378baa912316e44488cee837302bc0dc40d99b562e9a064c0d9019119c60c38670911f114c5e0464598ae1912231c55108c521f66158baa90670c644ce481992ce26d22e1c5c3174d12c61b984b086e325cc1b847df967e36e2307c3011931066e1bb819a8a8710742a143079b1e2e82148c2911b090046183801088cb0de46bb43fd88ca2e8209fc063051204fc1fe42dd8c1e2e82165c2dd05951c0e56c89f30e05003e0db800e8f9706845f345b38b66338a3a3c7471da11efe21e8aa08f1315bc48f476d8f9a1db21a3ccb9068d1db65c683468e8f2e945b9800b1c0a384c3e685bd0fae1d1c48741f191ba07c201bc03f03760c3c01b47479c8e2ea46e98c950ed212f43a38e1d1c5238fc0798cb51bb6370c17e437b8d621da446c837b01ea215c4f189f3119a2ef45778aca8ec706a43e2474783520b5c6a989c51a7907c631281f08e0306745e244bd9756386c37484bc81e722ec4bc879d01e512ce3d287630e5e2f6a1bac37509651ace3048af5157d172645c88fc8b7f16fc2e444519f661fec30888e708a10a5e0b18ba717560a5c0ce8bbf00da09f22a5cc230a96) (ReplayFast.packedGroup 6 0x2eac0ce8ac9049a06ec12a83c3015e28c44458db2838b01540318ba50d4a2eb4003808712e61e14012828902962e8c2778baf0ed200c40e28063174a0154003876913e6278c0ec8ba3144e242c55f41d99756213442a80390b421a3c59541c593860d2c0e284bb022a076432841c588be0a24018827d0d7e17720b0c27d129d021e5d180250ed21a94144823d122e2eac4268855007201cc4ee8a0d0d161a3c381407393e6278c345403995de2b4456140078512018c0de800710a615045d540079746015435281bd106e2e945d6876909de2ebc1448063004a0b4428a80730a1e07143c280390ed227cc4f1816113c627cc0e98837004a2e8c35281bd0ed22ebc1448af5122e21945658437088e021c568856f0ada15ac5ea85cf000e08e469c8bbb0eaa145c0f4899682c32eac426885515d900e64e1891702822eac056866319d60abc5b4856f170e00e2039c837004a052c28a82d117461a940de8453173614b4514803103b21ccc2908ae702c21e1403981d3138605041a58651015a09f41558c150a0e0a9417f833115b505865d1823d01ee0d2c61d82ab0ade05820e2cba314b608f448b8baa80e71e1463d899700e609f40e24161922217d201cc0630512052c5d18baf0d4a20dc04380b9175600e42598571034e0e5c1f085210926058436b408782962e8c48b89c30072021c6b04039975e074c1d2852118fa00e211ec449087a2b9201cc039159901562778baf174a1a94144806306ee1da45d6823d0b6e16d413085ad0b4a097c02a86fb13aa074c2668c6d0a2e242c55f40558512052c243805508bd08f65d286a5175a13bc5d7828900c608f4031828909de2ebc0de83770ad2223c26e82030a0d08f611e87b5033508f65d28025090e2e940a58d6b047917a6046805e80ab2ebc168856906ee30bc2f1803109a6015211ecbaf0ad20ddc2c1845509ba0d4c12a85e30062015462c845e80ab1354339807300a900ae11c823d0055177e1868417108d177608a803112863712277c52b174a13bc35289e912ce27744958ac88b3315bc67f44ef975a1a940de851508ba2b4c277852e8b1b2bd458045079452127a279cefb1dca10ba276c909122a2752065cbab015231ac03680ca899b2ebc1688569074913165d782d10ad20e7212bc75104ae21b427244af816623b224ec8e315ea2afa24dc855109a1ec20cac4d508aa06542c284c4828b2e8c052814f02891186279851f0c75102e3428c5b1da22eb46498c530815117e28a851f14fe2b02220cbab052a33c2211c967165d10861bf841719a5044e7a58f4d1242044c4de89bb0db90fe64d7873486433f1c46e83211e86176c3fd8f590c222dfc266439f893a2eaa1cbc3a515360e7c5d0886d03a620dc36a437b820a2c921b8c52d12fd0d8e57a8d3486a711542fa434d91c6112420089d0867f238c41383f913a50cee25e8e07121d0c765d5845b01ba0d5218cc37718910c5e2d28dbc85bb16dc56e418f831e17d415542db837a264a0bbcba702ee16d45d6830d08ba06f46e34217975a2ebc2b484170c69061e144885304c505de5d382db042e0a0c2da81bd03f209ac5d085dd0d6a23540bb8187159e142c5d7421785b62e9c0fc8ba90f66061c0bb8571020a23544e8844902f635645d185b500022b7c5d781351526310c10b8dbb15750b6e5d58bad05b62e9c00085b5037a223c188832f03350b6e5d788191751070618881c1111d0b3624f888e84cf10a43ef424f8ad23272125cf2d19263b42118c3791861087629d8a9084332bcc379421181a2204a107c26d17fe09a20ebc58d0521071633485ee838714b460741338a7601842208d10825f0a9423982da82573cdc38d410f98722eb207fcce9007a1fda062c41d110d0276168830f14550266174858f088a30da048ccc511fe00f66398eec805f00f401781da80bf0044152405180a216d402f8baf12ce327c5d4408b90da2c6202fc02500be0e145d3405f80be14d45d3405f80be1ecc5d4405f80a22eb412c805f0116259c3c2897b05a2192c04c80a906e20f941218aab15362ea4699809117420a942f3821d174d02665d6805117fe026401285af0b4e093c12c805f0116259c3c2897312fa027428a83050d6203140288bad17fe00942d785a7049e096402f808b12ce1e144b9809d0a2a0c14121849b01fe2eb404c8c1c81ff29dc59e8ba8818b0314159818d171e116c528833d055600bc37f40c5931a02bc53e8a9c813b2eb41688515060a118437c8a47015e2e7c3c18ba1175221b40488837174e29f454e857d04860e9441385990c26027419f80ff1766079c22d408b975a0c1402f80510b6a096412780250b8a031437c8a5b015e0de45cf87831a4e21d4048821304322a7404583971b9103165d682d10a2a0c1402f80510b6a096401285c5021e171402885b5175a2ffc52d82d10a2a0c1412c824f0b4e16bc5d487b301ee219c43a84ad174e066410d81e1192e0314097812b08461852087c98d015e0de45cf878310ce186c43a8ba901222a7407b83970c29017e02f8ba8813b2eb428a809c80bf003402f8ba700222eb202fcba1106e01443d9810f10ce0264012831d0d62093c5ff85a70b5e2e9c29a805f16fa29f419a8133033e2e940e188b70dca22120e1cb951ab1043e02882af049e2ffc2b88ba70a6a017c19a819f172a))))) (q (q (q (ReplayFast.packedGroup 6 0x1da45d0819d063e2ebc667808d049a28c422b8db282ab1ecc1a741418ed206ca016c141005a25ec4be8327036505063d98ba50ed2027c0318141174a1da40aa8ba3087a00b45d080d311da0a2c05683d314b22eb441a87b312ce2ebc168841d139a2e5c4bd897d146200dc44582a50332093443f858b0dda05fc511415595aa18ea0a0c02d0f0a2e8c3d9896712f625f45d78327013e2e8401281550dd205020aacbab052a163c1e989b1198205066a987630f6600b44bd897d064e027c5d08d3d1502224c5d189ad174a370c33e86db00c623642438141203617047d98967175e176c7918f611fde3cdc5628ed10e8e24bc48c8e051dca3bec1ab87f51992175c2798a3a828325ec4be832711b2160c08a81ce813f001c670402d974a1da40d987b3174a20d43b4802d000e10ca016cba517461ecc5d0802d04c2050414586bb14b2027c5d1806317420a2c3d98261087a23b435d8a59029605540a98b3f122233342fa85f309260ec40c988b9175a069407d409f975e0dcc0c28baf013e0b445d6409f97462364031876904c2052c2498193175e2afc485820903b61524105809f09450506016825f174623645d2876900c604545138140834b15142d1899d034702dc2b341419aa61d8c5d08d3d1502224c5d189ad1b8619f436d867f0f9a2eac3748e1b1c4a332420f8ba500c600b40d18baf034a406c79188d9090e17047d98f610ed23fbc79b8e050d0a1a247688ccf0fb23b6448c85d711ae050477d8320834b2e8c46c84870ed209842c181cf0a4e14e429e828b0a3e052c5d682d115c5068e5d188d9090e1ecc1308b3f199a1c5c488854506a60a2c0a583d3175a053c249827d133a027c12f85e2830b2ebc16789b10bca256a042ce330f9638c200fc021003e043a040c1a3034a28e200bc0170032043a016c0811742018c5d186e501a610f45d5802d14b602441c48baf13522e943b4849c805b2e840408ba301a6018c21e8cdf0dca2eac3d980e1174a1da447680ad051629641e98451005a02b43d98b3f199a24444798a30805b2ebc1b9841b135223640c2802d010a0aac104890b09ee2eb41038c1e88a32e8c06980630dca2eac14583d30ed210f43d98cdf08a22e8c14583d300c61ecc66f8b3f199a24442fa82ab032623641268ac888a32ebc20d88d9030a0aac0c9824d157d081e0bf8a02830b2ebc1b983e1133e372a040ca49010235ac5d2408180c62e840708081030a2ebc2ed8f2305de2e8c46c8d3d0f8a1b5444989ad1aa63d8479b8fef1da21d1c702890f1c1e374c08a89ff157e272449789191dca3bec3fa85d71b860d5c0e7901b08a213cc32a8054839f11541a98208830b1ecc01282ef1746236459f8717199a24441a982091216149c29c81cf09ee052c5d6815502a62b8c2498565058a003c0dd8477193902065248063174203843898ba50e2e2ebc5d188d90f6600943b48bad08520b4414586ef164a219c08a845f0fbe07bc04980fd04de289c63880810306061410347178f662cfc697471381c22e840318ba50ed21c5c3b481b30e251c5e5d783770ad205240d980250ed22e8c46c84550412149c29c853d0a3e2eb4168828b15c6052a389c0250ed22e8c03188d90b0633341a982090a4e14e429e851f0516052c1e98155029e054c249827d0bc6159468341c7838e378a23fc47f08fa3632388c92312fd1c1e76880868e0b34e4380c56b12691bfe3d9873a8df72d943ee46f38f662cea36acdc305ad0e565f481ea825704ac59042099746250c24986ee8357224c51f8940821335ec0844185830a08220d3c38300bd038607081ab0da903863798ba5106a1da438281a7072a0382379c06311b22e945968bab17a6121a36acaa11749105636a8e24834306840d284148a5f14b428a852e8c6b1ecc31a840f1749182e22a860a8ddf2e8c145802502951b963df8ba28dbb1ef455146d7921614d449d46d59b8619f2062cbad06060d6406240558ec627145d28dc30cfa0152160c0a70581083610688ad0559050648c892f02811ad62248a19122d1a2e1f08521151e33e2339c19f0de119563748cc88c9735446688e05194918d63d9800685ff2ebc2b482fe8c170dfc2b489588bff21b42f745ed8ed23412015c73f0055177646c8ae685bf1d0c16f44f3923224bc27943ed8e7e0fb22e7ced907e5050677d81408b2f38147074517967a298a283c9e311d513be168856900ed13b602f84dd975e10a404984c481e730d40798aa287e73b441f940879db2021a18dcaf5063512ee65386550cf90fce1cb872b0f2a32921cbced1175a3bb43958cb318a6329210bc45d175a145410b433192be165a10bc30d042d0bfe5d78bad05a2133462586df00ee2bf211cc005066d07662c78700838b090c35041419dca32f2048c9671369021e46b8090800f236400340559c3a38945d58cc907e603cc7028ca4800f2e94144800700aa214c0ec4055974a001c6b5800b1b86354c0d4889f0f9a2e8c5d286a5175a13bc5d78055000e121c16880251fde406c2ed8f230512018c043878512e63cdc0e2825f037609540db88b10dd205045d18ba5038a09544588855109a0154003876913e6278c01c868f0b422caa0a0c9c3122e050470d84bd015a28c4445885f019a3d842768ee51df63b443eb87f50bae11446628c47199238947028e0e83b3) (q (ReplayFast.packedGroup 6 0x2845cb8a3108520a0c2c7819d11b207141688459111606120e2c7e3172e28c4168858f0a7a17e419c89491406012c0c74185940628aa060c08d172e28c4141819d03c2242c46c8ac881432e5c518858f007e0104445885f120e063a044c1bb1462222c486407b975a002c0668ba3174a01ec21e80b106e61dc43b4819d004a236405f8beb0b6216a412f8a3d022901ee5d68ba50ed2002c5d18295019a067401687b3011201ec352840f038a09541e787f10fda2c8c29480970ae101ee46c8ba50ed201ec4858abe80f703345d0800b004a022446c802d00f6115c0468a30812f181417a407b974210a45d182950162051c1e9858f033a22e4264894300f609f4290805b060e2fb44b18095088e06140604089819a2e9446c87690016022403c811481132e9435d800b019a23643b48115174210a45d1829501621ecc41a8025028e1da42c7819d066a016c0448185012e1154610888b1a12130c0498946812f111c5d08429117213043f183a9060e258c04a80c081132e8c14a819d066a016c0f0858f034a09840588bb716de2fb4173849304fa1f8c0448d290716118422a888b03de08c404b8b2a80f300945d1829504c202c42c7819d034a0cd402d807908ae116444589070462353405080d880f32e8c14a819d066a016c3b486170f66103c35280b10b1e24343f18907079e35343f687ef00f2049c5a38449031714a433640c181820e9a0c2c37904620eec4458798819b2ebc5d280cd15c20612066cbaf12ce03320c2c9671a92002c0ce80fb03161bf20a0c9071161025e3f48907012d03365d28baf001603340b28bac819b2e845d28baf040e2e8c5d78ccd1742002c016802511b201ec02d80cd028105965d087b3063e10741418ccd0b1e067407d882f198e0e240fc876f0416242c264848b017e0cac59686268283002c5d18295174200941e988d90b1e06740918185089222c45c88927120d03360c280cc81cb23644ef40cd91b202c43d986b70a56292c0008db3158901ee5d1829507a63664058858f028a0f641558a5712860bac57c400b974a05045d28bab165a0d845d2800b17460184222828b041203340f2831501ca01ec5188ba3004a0a2c29d8261152209f415582cb175903365d5816517460a2c22280610a761da43d986a5081e009446c86cb095e2fdc42a8487015a2eb401c8ac90c86117c496816b13aa074c4f180cd10761684518840484132e8c0058061051611145d08b85015a029c1b0802507a609f45d68ba300c214ec00882cb111608220b2cba305161114030853b078e2cfc5d1844500c214ec3d98b85014e00941e9827d02ca34ba1e3cba1004a2fdc1a580ad1a920c545188bad15220984181813305550e2e22c8db086c32e940058bab175e062c5d58b2d17422ebc59f853b0f662e8c030844505162e14053802507a609f40b28d2e869f064c261416588aa1b62022c7851b45002e0058af5174a2364564400b975601145d288831aa62a045d1828b0d761da431d8bad15b22b4428f818b11b22b244858af702d6002c35287690d961ecc4428baf06e62e5c4418ba3087a009441b816504aa28c42328abd015a21b445986e30e52278c58c4165975e0b4441b888317460a2c3b487b304c20d3c0c98d2918e2185c0f781651a1d002e80d8bab1106354c5d785db1e461ba470d800b0f9e1d8c44984bd1da21f5c3b4863b15a21aec2e08fb31dca1ecc7f78f371ec21a9436585971c4a33242fb8c470bae1fe430889e515662dfc7ac8f43198a25443758bb080e717ac4be8072869f06cc5d741d38f0a01cc5fc416b804a2ebc1688ba302d6160c2b4835308aa02e435281c504c20d8415584ef03a61a844ea4261974608e602980310295071612f8255033506ce0e281b2831719845e487b3167e108c3f0840e82ff316c1904045975601145968ba481a70f1c2614045975a2e845d1804501a60a2c5d5843d0d52062c52c8b970b823ecc1e980370e8e34f43e28d531502224c25e89ad1dca1ba470d87b31fde3cdc5d2883502fe01145d08ba5040d05fe5d78f230bb638147078e251992370c34286890fb21c1c2eb8f430ff23d64209817f04c2299a0bfd01b13ca2acc22589f7064205fc2b78ba11c0a2e8c4d68d531a7a374c315864103d61e746d4886d047105fe5d782d106e62e5c20e8a711b1a222c152817f13390c8676d8eed0f21098600787f2840f2cfc3b48ba301a60a2c1e9843d0d521ecc46c8967199a24442fa82ab128604520c5c6bb1749011670d8bab0dd23d845d08045030a2e8c5d7818b1f6634f43e28d531502224c25e8e051c1e389466482d10b8210a42ed8f2305160f4c46c8747135a3fbc79b845f1da217dc2eb87f90c22370c34286890e0e3d0c7ac8b7f1566279480d83770ad21154266892312a5062e35d8ba4830b23644b389df174a1da401c8769106a1ecc59f8967122233342fa8ba1008a2e8c14583d3084614ac32181150b42073c4a186cb00b60aac3e187bb107a2a9439f800111120a92016c02d030a1ecc003818b174906ce1b9843d0ca106165d68ba503660614103420b8ed2333a103c283172e1ecc5d0883501be081c5188255071602340578baf0786025c59f87e90845081e3b48283033a093466741b3805a2e945968baa834b0b8426984c2830b2e9401686b10f6622141448b2d1756) (ReplayFast.packedGroup 6 0x53c0a98d3900d100ae592836510ce2eb428a82d1071a1afc05c810c800f1ecc09a8ba1000a002c1418025037a01e45d08005174602c4005805105061ecc0de852d0b1e070c5d288d900561e144be897b012e208c39784b30e72001c4fa8a85006600b406c402b80162e94296802a80f314b44a18333174a01e20acc437118104b605c822104860852015c7b3000a002c2858b25166a2ce446c8ba1106e029c1ec836513a21a7457a8a17175a1da444285ed0d1a00ac5de40a787d62eb204bc97d18c21012002c00b012e14b45d283dd175e1ecc01280050d621a945d18ba105160f4c09680050d621a945d08ba30f662e94005802507ba025c14583d3014e1e145308159033e2e520acc52d175e15ec1b88485090634cc4b140a7804a2ebc46c85130a5a250c5d1828b07a6148443388990522365c51686a9012a029c2f083f50b8e230c1188485071504b6096878514c21cbc620819f0e2210a45d6412d804a14b44a18ba117460a2c1e98baf0a4204b44338899047609c41398c3b052228b43b08465086504b65d08ba311b2219c61d86a907ea0c1a002cba517562cb45d288350f662eac04b800b0a5a250c1ee8baf004a06f45d1828b04c2056c0b5800502d6056c00581bd004a025c5d288350f662e8c14582610a5a0f745d7825908ca2eb421482d11736033c37688c3054a0e2c2468776800b23642868bad08520b445cd80050dda230c1a6856d025a05620b5c00b0a2a2eb2002c97b12fa22343c28baf0a42248c2e389b7055621b42b7800519fe0cdc300857082b7002c0de8025012e1ecc5d1828b04c214b41ee8baf174205ac5d0800b037a009404b87b317460a2c13083dd175e16d42dc85af0b4e0f645d682d11736085c46c815a842f2e8c1b2882702b2236411e416b91b205ac0058515175905ae2868bad05a22e6c0b5815b047a0cfc09681590ada085a0adc7b3174a1e14005809717460f745d782d10a5a250c0de802517560a2c1308521080a056c41389c30ca230fc2c88d8882b71e1441a89970b320e920accba30a5a250c5d7821710f616442fa86510eae0de4053834b168e016c0ad8159081e0a9210bcba3058219aa04bcba5175612cc3d98097020a114204bcba51756002c46c821707ba2ebc3d98097175a145421482d11096112c5d7802517460a2c1e9845f0f0a248c16383610ade33aa22fcbaf10ce02e45a08a5a8897214c40089fd18f10d8605c89b6858f15a469282ab0172003c16387f2825b162437b4097812e2e941ee8baf1756002c1b98bad0bbe04b204bcba5175612cc3d9800b0b6a114446c8097174a2eac005844b042e0f745d78025048a2d943d98361175a10a41688bad0a2a1424642861488a32984521444b8b6a2eac25988350f6632043b385711485025e00585b5174a025c5d5410d812a043415581251599085e5d58ba1174a12cc41a83dd175e1ecc00586a511b21014433844b174a2eac2598ba10016236420283dd042d112e1ec89d3175a209c4f189f305a2144457a84a511861cfc436875111d617b210bc21714b5101635287b312fa25ec2b88823000e027a160c2c11185027e3b38810812f1ecc3b48663013e025a0a6c44500c205321b0cba30d520d841834171815a05c21fcc32f03350f761ee8d0887d7145439943dd92ce2eac012800b037a16d446c83dd07f210144008ba3051636fc13783eb04e22eb4185852d0b06024414889431b2e28b43e184338d52353c21b840f91820e2a202c00b037a14bc5d643f98016080410183eb093e2eb21f5c00b0b6a06f44c9851517590f7600588d90f662e8441b866117421d2c30986a515a604d452a43b5917a342a1d5cbaf1a9e0b1c54d83ab076a2d1a1ecc51517590f5e1b980bf13510f5626b8a6c80db01b43cb42e197460a5452c41c388a6163c17084d303850f3e5cd8ba300a60a2c68983d2878f099c40743bb8b22160c63a43a7975e21ec4dc89b6872b018c2a04299888e0a621c6c56f145e35543ef4361904e270a154c17117450a76008846284bf1e543ce839484133cdc104420b88720c0c6024209904a00f47a142079e6e1ff43fc8f430bb63c84043403d91ba00f447341e59826340a0e9c6930db907164b1827c82273b445d68ee51e963d341f5811313763be41fc402d87ca00b20c2c44907b2016c51941658ed22b64560412d965a2e8a069c2a9025103361338044803b00445d7842906ee118c0078dc08017002c6b58ba48017007400581d8803b00746b58ba481970e241c68c9e81431c3432d860c80f716dc305402d87aa0f5a00ecbad00f60334005858f033a00b43d98ba5106a1da414180a111062fcc0b28b97030a034c1f2806b019604b400e40d380f6002c0668ba50142002c441802d033a163c0b280d31216082a0c2c255146202bc1ee40d3804a0a0c2c7819d034a01a46c188491292096413e89f501a630120b2c7b30ed22fcc42b884f0d2e2f7c0f88883106a33b452488d91432278c3c2857100722b04466868f0e5e05945f084df0d8a1f420b2c7b31aca0a7412b40a1974210a40b283730142030449141658ed2023421482d10506163c0ce831f14921e14491816511b21da408a416581120cd43f18461111600a451540c192ce0592050c769011a2e5c51882830b1e0674050851f08c21f8c46c853c814303043b482d1011a))) (q (ReplayFast.packedGroup 6 0x145988ba480e72e2c4c9849500e621c403c81f7093e2eb2048cd49175d01460058075050606f412c805100f314b40ce81c30d7a01a203acba1106e00145d587a500ea2eac00583d9037a0144039899280eb2ebc3308667174901ce005800700a223643d28ba10d4a20dc0028b3d008a301c5d2873d110a1da45d68b2d10ca2b544f68709109a2154185831117460a1c127838700e6193c4bd87eb11e901463d2800b17421a9441b80050b6a096437d8b3d0a5a2eb45cd80430c9e03dc022897d12f60c9c2f3883100561fac1528b5f055e2aa2021c38b092a1dda015cba3158e21b425f8ba4800f002c29683eb175900160028283004a002c00386b10d4a2e8c5d080b102a60f4c0a38bad019e014400386a517421ac45d1800b175a033c28a800505060094058814707a62e943d981051a122ebc046842905a200ac08680750f0a2984491836109662e54096804280eb002c00386a517421ecc0828d09175e00ac0868bad05a210a4002808d0d622e8c067851505060094058814707a6054c0de837b10ce1afc13380b9012a0aac09684e909d60ed2028c4691b32163c0ce89070eae2e2c45c8d4d029e134403a88fd0bf900ae5d687b3000e04146848baf05a21a945d08429000a023400585150d620a0c01283d3174a2e8c1228259060e00ac3c28a6106c212cc0218b9480572eb4168851510ce290c58b861500561bc2021c2430ce500ae0cb849e800f002c0028051050606f40038a190056024446c804303020e54175893100f22eb42a1888f0146248c3c28db680f3010c005852d000a06742c78283037a1f8a021c00b012223640158005000e28641418025037a2eb428a8543012e1ecc002802b01222e9400581bd175a145457a80071432150c2e688d905060094046850b05a234244258043100227f43c2897b10462234427807904de027c00587b3000a01440038a19005602442e68ba5011a142c5d682d10a2a212c46c804310021e144bd89fd111a208c427807910a6150c41a8af505060acc0cb817d0ae221a439f861f02e6095c451881c813f127c565850d120a143c46685230a6615ac6454097975e360468480bf01961ccc0fc84310aee148c2998317076901e60de8bad0a2a2bd446c81f5120e127c3a48acb0a1a1b0c175850f15b2229436b40438f660014005850b1a1200ac0288007175a0b440488ba5106a145457a88d9004a0f5c05f8a55144a21ac3618079008615bc47d865f12fa25ec0a1872f041a1ce2048c00b000a001c14182590122163c5d281b9165a0f0a048c259001616d4015800505061ecc6848baf011a2e9441a8bad0a2a10a4168884b012e238c46d80790f0a15c449182b30e5e12cc39c82a504ae067c04882bc812f002c01585b50f6634240038ba50b7220044fe897b1046214c00581bd0f6600141418259106a16e44008785175e2eb4214892305a2145427e8509017629bc36186df055635cc09285fe8123089c4344079975e2eb41688429164a219c1c680950c2900ae0058005000e0a0c0de8ba111b200b45d78079000a002c0288007174200ac46c8ba51432139c2e688370f66142c5d682d115ea24c4453809100160014028800714322e8401588d909ce2e9404f850b175a145457a893111460b443d98d09106e02fc512841710d602843b48d0f0e5a20e2048c59b100227f44f189f3012e208c446850f0e5e213c5de88a505360a3c56686130f1d01e6296858f033a2e94053859b100227f45d681b90fc6209c3c2897b0d820b445e88214805b259c391402b8506002c0de8394800f001414187b3004a002c003802b175e365446c8079001600b446c87b3000a00ac5d78d951746054c14180b1004a001c0a381bd1a1207e43928dbf174a09c45d68afb0a2a033c09184490d6a2dbc07e80910a46075427d85650c52087c66e84ab10161922048c00b019e145400281bd0a1a02441858ca918a101e66cb8b8b17da0b84665402d8f6600ac5d78967167e002c2da8b248057002c0028ba302a60a0c0588025000e051c1e9802b005a002c003802b021a00145d184b111b2142c0468283016200940a383d30f6634245d6842905a2033c03c8bed012a0f942248c7b13a101e609680790a6604d203cc0071746002c0158005021a2eb406784290a2a142c3d98d09011a0a0c0588025028e0f4c0de812d0e4a09c409a85231a7204a42be80c30ad60aac6928078805b043401641538a66075a09ac5150a1602340de850d093e065c0c684ff0a422cac2488a94825b2eb416885150a160a0c0de81f5120e127c1188c1914ee0af42b7856b0322358c0968d38821b144c2b6842d026100ae086897b174a25f44468785106a001c005800517460a0c01283d30162051c2d785a7005a00ac28587b31a1209641228bad0a2a10a4168830706c215bc09a850b032213fc59541358556309443685ef0a12236409286d0821b001400587b31746001c141802507a602c40a385af0b4e00b40158259048a16e404681bd06ca219c413830700f213d4005407980f20d3453b40799746326c5b78079092602e40c6890080f30b3c39b84ac805b36642c7819d0eae22e404a83e5044500ae005800516da169c12c85b90a16001c0468283174602c4012814707a61ecc0de8ba500561e1404b82b30e5e12cc39c819f0de215f41218d250756) (q (ReplayFast.packedGroup 6 0xbe3d9800512e62ebc036802f08aa115c2a482c517ea2eac2c88283033a260c4838bad1116084c21482d10126019c1ce402f80da14ec00280790d621ecc4b98baf165a00944428bab051206744c180710ada21ec2c78775123a0a5c35382e5091a241c3138777005e360c152824100e901c603c8b2d175606743d986b1110a0a24036853b000a28544b98baf00e21ecc03c8b2d17561ac4442828900da260c5d78315120e14ec0ce80c50b1e189a038c8cb13ae2eb4471882705a2283c4a5827d012a0e6c038807d1b2611d42c881fa80db01e43d9800512e601b409a8a4880db02d40ce828300f200144b98baf00da06f42968d830276321a036c0b5033a1ecc41a8283000a01e450a8baf12e6290435880910ed22cb4524802511b222140aa89dd10ae2eb407b856d0ad621ec2c78b55025a067445c8baf175a0b44036804106560ce4206840112920c241b4804911e20ed451888fd01262daa036c19d11722ebc5d682d111b21bb4082890b0a7214f456c88cd05020ae44f1893711fa0bac0368d7c820b2ebc5d682d10af6189c13e894903ea364c5158473074503de5d780b5175a0b44417809100f200144b98a4905062ebc52080f700820cac19c8409061200d40258d8d1462178a07bc0b914e102d603c8b2d175501e6002809100f202ae4b98baf0f66219c5d682d1085235ac2298515020a0c4c53b8095118501ee14d8bac80f32e8c14587b3000a1da407b819d00f611545fa80790376016c46c8115144d01ee3d98005175e0194137876911b2001407b819d17460a2c0488025175e2eb416884290f6620d403d80ab04de095416740ab824202ac01b80b50a3e14f4534812503ea163c270412d8a3e125c241853d025904965d782d108e60a9409780771a8e0a7a090c8d901ee06743b48ba3051602440128baf175a10a441a80050bba048409240b597462ebc5d682d1095a134c05c8493085202d45d786ed0a8e0e741ff8bec816b014c195840101690b3e4588ba28523280c482426f8ed2001407b8091175e2eb41688429174625cc5b38b8907ee01ee46c819d051600945d781f90b0a01ec14885dd04de048608a812081ef00144b98bab058a03da163c00d175e11b427642c588aa280207bcbad105e02445d78bad05a200144b98bab171210a43d9883501ee1bb446140f797460a2c01280f6820b25cc08242c1928626da082c10512990a8628a86be848b2054122422383de088a0f1c19103c602f466b429b808216041a04291975e02546c3839a851f2ebc21484c4850f01041ac833884df115413e85470d9e147c29e42619b8606a20e7c583039d089e40d822684b3024c1be424f91d2093a12bced11175083610b8f3f0c220834127c81516fe09160f78c6304470fa47f38222845b2054631822783de3f9c1df82238f420752076cf5501d9087e7aa8424843b2dd440b42179e861ff2106cf431eb507fe3e487ce83fb19fc3e641efa036207a0ebd01b0f81075680d871c80571544015400b8542002a083c107054d06e65f181b8834337345d7418189de2eba0bec1a9097505ee41a81a082eb1eac28b41278d3e049a0b9c21d174d05ae0ba817282670c0c099415b82f619c20a9cb3d03dd05460a18418821b169c08640dd81ba2eaa0a5c14306ad00461808374801b0034008414385ae19f209dc41b06e61c42092c7b302762d9c0924135975e1da42308bad05a2027409a413b975e0b443d98065024a04ec417859104fa1bb46c9839a82771ecc3c3882f0d7d04965eb8124826b2ebc445806507023632055c381015504be501812e825b13243c4899c824b2ebc1688065105e01dc2a34121805e05445348241023d046e22980fd8a5a0faa07bcba302a2014c0a540e18f423eec15d89450de9032e29d82de818725e43208108814f10ac5c740a188de2f62048c8d901222e942434091800a1bfc002809117561e9428b409f845a052a048c09f0a5a119c2c2819d12e21b3c0488bad037a16d4002819d0a5a29a467e82ab014a02840ff81fd093e223a050ccf70f4a145a048c0050dfe027c048846710f902460028ba3142a024431a80e0813f2cc45d24097833e2e8c06782b31756160c1f8847707a602c442d875b042a0c2c16282d9151d02465d186b1065101e622b888b120e2f1a005c39917550016005800508a501d6049812080e72eb4168884a80a315f409d402b86ea017a003c30d0e6610c469c4005801600ac0038baf000a06f45d6888f014623644328ba48057001c5d78005001616d44b380f6800f001c002800b037a00ac141808d00a2163c039800516622e92039c469171614b424484950a1a21c415280290a81014600580050056142c3d9858f04b2001c04682831a1203dc3c28bad0a2a10a41688ba5109620d439e88c504ae171c46184a110e2127c15288510dbe0ec4345402b80a2001459e800b00562eac3d28007175a10a45cd81c1180e01141fc85f50de6248c3ab8ba5165a0f3a028c00516622e92015cbab0f4a001c0128005001616d412282590df614b44a1804300562e944628bad0a2a10a4168811b1096148411885c70a5500ae0028259001616d437d852d00862cf42dc80070d4a2e945d6851505a22e6c4258d4304620a94366865300560d944bd86c0800f2e840038091001601d414183d9000a06f42c7805100e6) (ReplayFast.packedGroup 6 0xb04461800310da1d4c3ac8da710f20a4a083cad5175a080c1008c03020b236431d89bf059903fe6e182fc81f7370c16b40f79fde1e8204fc179171e0a4c04f40db850e2eb2052c1230d560292067c5450a310316357882881832ebc1c182c6816b12d46c140ad835e233c39340a5852634b204fc9a519e901c620e8a03082101b6296849f182d003e007806d00e2315440c8baa811f279c4218b5a80e32eb4036800d0a762e8c14580d1088a053415482e9002602b423b805f08e2154415f81e480db2eb40368ba3180622c45d2806d0b6a35ac0058ba3051603440478525108a22d41e9806d0b6e16942d68c030b6a003c2c1809f08aa0d4c4b385570a8a1eac052800f00162e8c5d28b3f0516034404785250f5624f40b68a3900da15144b3809f0b8211547d98fc71aa61d8c6e181a91126391c702876d121e32e412b88450dd20f4c2da85b711b23d847f785ad18063b944d686e114222c2c2b98ed11a7a311c0a58ce9186a3b647768cb3007a1fec3088815016a11542c18ba30516034403880b1033a353411481470b9102d670d868518b6324c1258c8f16fe318c7f387a105760fa465189451f762c9c3c68f21131e0b443188bc90e7e202c0e284a6814b029439f8a7b0eb621b44058ac7016a1124354818f04fa0aac0c288f30be6250c15283b10a4e016c2b38c32816b23644ef8ba513b6279c6d08ac8814b160c1a9845517460a2c06883d30b4a16b4444899d04fa13543e180a48167261c4c78928813f002c5d1828b01a2023c292884500da16d42db88d9001e2e945a68ad50cae2c3404f89df0f5618dc055cda11591027e4b287d2811f01b42da88d90b4a16b46018ba5015635ac0db81bb08ee06fc5d1828b01a20f4c2c18455013e0d4c04780ad055609f44a185f30a4e074429e8c33170a147c2b083a9034612aa055cba500da16d446c81bf1a59029e0ce85850d9e25c4641406d9746002c14580a700da03442cf8bab1032003a053cba500da06f46b54091964e356c2ed811319cd01e65018b9c80db002c5d180d1051601b427181bd11a614b4101809080db002c5d1828b00da0e3c2ae8391014d01b60058ba301a22364145858300da2e9422a83530156160c1a9845517460a2c03680d107a606ec03c8a31065e023c05682690aea0aac0a381930b9102ae45a852504d609cc1008203014a250c4858ac8814f28c413540a587a62e8c51682ab1a9e1aa40ac88f280f32e8c17388f300f21354546409181222eb204fcba30516034451882e711e601e404f403d968600f204bc0ff1685003e007800b174603442da88d304060a2c2718097001603442da88d30a9a15745d7828b037a1eb42928845174a19a44368bad019e10a4161832e812f11745d78569175a033c214849f17ca11b417f4091819e31fa035cad511b201aa03eced10b9d01e60e681d1098101b622388ee801f2e946b5800e804b2c9c464400f975e2e8c0128c030b5a16942328bad175e0ddc5d1828b01a20f4c2c184550ad210a4266818102120b041f1827d001e149c52788f31a9d01ae4d9806e805f06a47078bab1c363354374868502fd00965d68455175e15a40058ba30516034421482d11186160c1e98377012a024c13e84cd058223cc1f183df0a4e14e451888fd0421002e0178d0900160094017831f08ba01aa033c611049d00965d2800b174600bc03e8005175a033c4ae806d142223646da8079052a019c22e8835004a02443d7872f012e2e52048c00517460a5403389c70002216c0588cf280fb002c03c8005005e01b4265836300c61b9203cc079005e002c0368bab174a00960028b7112ba132c0128179118e0d8c4e38a1111562d2c0d8833110ee036c4c4898b02f60ab203ccba300da001400580670b662eb2036c00b0a5a00bc002895d199a2e8c50888d91b6a03ec03c819d0d9e1614356897109aa124c0364079805e00145bb8baa80db0f245b7406b837a14bc5d6400b974a1da40178005001619dc46c806b0b1a1aca035cba500d600bc005800512ba29140608bac80d7002c5d58b2d1749002e5d288d9106a2e8c002802f12ba28446da800b029e01ac036807d014a0a540ce85850bb2016c03c8cf3042a292c3d6822b00021d6c39789c680fb00bc0028ba30016053c46c895d142236d45d2806b00da2d2c4f380e50ed200e441a8bab0f4a2254145875b0e7e1cbc44489c700021f0c6a74079800a2dda035c0050baa26840ee8bab0b220a2c0ce8c9700d62eb411d85fc80db30a4005c02f1a1201b462a800a804b238446f842b1345002e03c8ba300da01845d2802f000a2eac3d2842b16e205e401280a702ca36bc568807d012211245058a1311da23ac059874d0e9e002c24d84b70cca0b245398ac8812300945b88ba300c2257409189db0d722a9408388a9130a269c22280b311d901f60368a35175901e6036853b174601840e7406d974a1da46bf8ba3000a00bc46c895d142236d46668071005e0014036895d1696279c1ae88d901ca33345d18a111b6a2e943b4803917561e9444a83bb10560a2c2e983d3033e09f42bd85f312160bac1e683c91262018c476407197460a546cc83d3055606544a182eb0792242c6a58cc280db01b40388bac80eb3cac52f4071974616dc57d406d800a00bc5d58b7680cf1ecc30d402f974a001401780910155)))) (q (q (ReplayFast.packedGroup 6 0x3f9c34089451f76087c593878b0816324c6a88c5b194a07ac7b087c300f102962d58ac912163fbc2e08fb31dca3f1c72384c91da23b641cb8f2b1e7e336c6318fe70d0225147dd821f164e1e2c7b0840b1926354462d80a505b9031e0ce85831a2e0e4431e87828183003c0358967175a23643af87ab19222b845e4875b10da1cfc3978b7b07fa22245e78041000209f43e182a4815b251432e85fb19f502960e38ca4800f01ac00787a911b228644b385830e7a2b5400385b50b6e030469680c50be61d9442e4007801601ac4b38c9111b22b544df88b5001e2eb433c87ab167e2cbc39e87a9143200c42c1826b0da609940c3855f051618e413987e50fce25bc24784990a5202b42f986c9018221e40038bce8087003c1c4806b12d6286446c838f072228c43d485830e7a2d3456a80430b6a154c06080a50be622041ea404391b22b544d9806b169a1cf40078a19175a276c64887a90062160c3698501131611540218a6d00da135c2f980c185d623643e98965160d01ae035845480af2ebc1bb8a9b00ae2d02059c28d088501ae035801301822eb2035cbaf0b0600c418c88d91592242c03587ab17560a0c027806e80d72ebc018819b0b060c6446c8ac91216250c2d285ad0ad20ddc0638baf0062066c2c1831911b22b2448589430016003c50c85a50b5a0ddc5878b15074e26e46488b4f016622d403584cf025213345d6406b80162ebc018806b0336160c18c8b15192216b42d288d9001e2b24485894306ee2c3c1d38a19169e02cc45a89b90b6e15a447985f307161324175819f0a522f3c4c88a9b126a230c25684a7129e0ec41d980930a36060c5198189132a0c9419140c7818e033c26780d31286002c5d78031033616dc00788d9143228dc2d285ad0ad20ddc3b58765052615c45da89b9116a3704094893500060e844c8886d05d6227417986ad0d922eaa069cac1175a147c21482d1099a370449a8c6d008209fc5758338819f031c5d7803100d6066c2c1831911b22b24485800b0b4a16b42db800f0be6132404782eb033e22d429480cf0a3e31645d640cf91b2286451b8baf0ad20ddc56089cb0526264425689350a362eb2063cbaf006201ac0cd85830632236456485a50b5a15a41bb8bfb047e26fc027851f17562eb421480cf05a2133462c8d5d16f231b40b180d2816708fc4df851f175a1afc0208163023d01ae5d783770062160c6248ad511b226fc0078a19167a2ebc1bb80310c762b2444d876b0eca2bdc2b88c91016616dc0358bcf0ebe1eac43c8b2f018e033c5d640c796ae1eac39e800f001621b433482750ea6091c2b18b930d921f9c26c40b3975e00c40cd406b97560a0c46c8ad5137e01aa047c8f309920664303404f811a36cc518403b8c4a0bd2018c03101662eb2018cbad03f22eac007803b0f5200c41498001065e08043038765171e1dac1768c4f05de160c1a984550406300c3d6806d007e2b8459f8b2f0cf226cc0478ac916c2250c57780c70f5a07e45d5803b0062313c00787a90eca2e3c22a8c0304060bbc100806d15922bbc3b582ed167e2cbc5b0808f13662ddc6e98273009d031e08b88f705562f244ca88eb1406277a018c031175a02ce1018201053900c65d6800b03f22eac3d6803b167e259c5978b6119222a7c46c81150a9a157400787a90062115410182011806160c33c81050a3e2b6456881310166080c3d68583037628c400082e70c7e1dec0638bce816701b445a8abf1ba6013c292828d020e23cc2f984c9095a0cbc175819f055e2644499404f806211540058c03040608040368fef12ce324445a8e4703f2381407f80d5097a32e47728ed1188e003c46c86791e6e250c5708d3d167e157450c8bab0dd2386c0ff841f04ae17047d987ad1f8e08bc0b68dc3040a287c2d582d719d20b4c3fc8ed907e6082420988150166115410182011806160c5cb8a031a620cbc50e8431007e013a059cf610ebe03945bf88eb18c62f247f380b301c1041e4608163057218646d082f2809f2b5c460836700c62ee201dc20304022ebc01d81a7175900ee018845500761d943b5857105de2ebc2b483770016300c00788d9192226e445a8107175e176c791800b1c8e07e470280ff01aa12f465c8bab0dd2386c0ff841f04ae175c01d8dd30b060ddc01884550ad2003c3b2876b0ae223644dc80c312ae0b4c38387fb189e26cc4a18d7b021e37046488ee505de17047d982030402300c7e38273045e370c5d68ed10a3213340368ed910da04447f78eed0eb234f465982930b560004652832f18b626540278c931406178c7b08c6d0f3e0ebc1e541078a4a0a345d682d1099a0f7c1f18b5880772eb4018845511b204544a18baf0ad20ddc0fc8bab0406080460187ad001e1464214810505a213344368dc10a3e2de41ef83e30eb201040988339117a09ec63e803503b6178c0cf81bb046e09445188529023200043194031820e1d943b58ad50e7a07e45d58583001e00c43d48b4d05da0a4c5c78881160e11546ab40318ab6042456a88d91366003c5d781070ed61d942b888d9137232442a6837705de07e45d587ad0b06135c52e82c111e617cc19782eb007625d414989a5179e19d43ac81270b96196408e822f0061042659e873d15aa29b416a81070ed61d942b8854d175e0ddc0fc8bab0f5a003c46c89b31372) (q (ReplayFast.packedGroup 6 0x14542b78b3d14ed007679180070e8e002c7238dc305fa381406a84bd1972095c2eb8ee51da2311c5d587ab175e0dcc5d282d10bb6107405188d91f8e170407e8fef1592242c4a18dd3021e33143fd807512e625f44bd8f3705261f4c474863b1f66104c28f8815013a07bc1f481d50f423f9c6318cdb1e7e3cac6598eed1db2335470782d712ae007469e825f0566019c4c040c38f5614aa060c303087210745d780a3106635ac059c2e90a76250c68184d3059501d6791800b1c8e035425e8cb9188e33142e08fc7000e2eac3d58baf0bb6266444c886f10ce2d9c7d980c31e6e255c4748e0f0826335440a8ed903de3bb41f48cb300ea0752056cb3f164a32c429887ad18ee1af404840a592161f8a012c0d5097a32e462385c11f8e242c4a18dd3021e255c6628e0f11d233545bf8ed9089e3bb440a8cb303de3cac1f48f3f004a0752051cbaf06e6248a050c28b06bd027e3d589a116ce1e1c5eb8baf01261392048c6091592242c4b88848811309c44fc407f83ea03a203cc2a5007e17e431d406b92e6266201dc03b000e259c59f81bd174a14ac341880f13321eb45648591121635ac027cbab17f60f0c0ce80af011100ee5d281bd1ad600ec0038ba5175a2ebc214800b037606dc1188923009e25cc79b8dc305fa381406a8f6105a23c8c3a38ed1037e06f4723806b011a024c5d584bd0a32171c3d58cb904860f8445d81eb0bae01bc06582e901b6120c2f9406b8b823f1c00385db0e8e002c0de8fef036e06fc7238a310056293477288e3159234b408a8db31f66250c25e810f19721fd462385d700d5013e00381bd00ae35ac00389990b222fec0df8a3100020b9c52688f311c609f4648811507a6130450c80c5009e2f3a037cdc305fa035425e8cb90b823f1c7f78ba51dca23646238d2d022a374c7d9894312ae043c7078cc519aa188c106406b998a00c202bc08d01260f1c5d5404f833e01265ee85288077013c5d28bad175e0b440dd81b7046206fc0de89cd137e2afc696851f121600ec6b58baf0ada15ac5d68429037606dc118892317f6250c42f808d0126015c5d589fb1b5235cc3d583df06560ce4121840d06da01241e588fd16d5015e0dd81b7175e08c404989fb0852248c06f8056809f001c5d68baf05a206ec0db8231037e06f40338b25101e1ee43db8bab171e013c55f40678ade2cf401d851f0c75015e21d83ad129e1de426a8163046e35cc5b5404392e6253201dcbad175e10a46c6829080631fe4033402f99b6104c116401d974a2a0407d8d530c6634f2003c0071749003e6318fe70f421fec59386111f7608747e785d0800f002c00781f9182235ac003400f801e001c40c8baa803305e44d189a50075003e22a800b001e07e46088d6b000d003e5d783770ad205240078bad051e137400e842905a2183c04a801901b6283c2668a310c06146c28e88e307be0f8c56488bd121615fc02b400f97561eac0038179175e0ddc0078af5175a0a3c4368d6b143223643ac82f902ee0a9c4d28293013e05ac3128acb11460bd436487810ea1002642c8a1b0431001e0048007002601ac018800b05061c2c05085550c0e031c310400988aa2eac004800f00d6259c2db8bad0f522ddc2ab85a50b5a001c2c182f7033e1eac2948b8f07f61d7c4f4802e801300245d5402f801a14ec36c82e90026160c3cd84cf02c6118c06b87c30196010408c83fd11fa013421a83d08013002c2c180070a7602cc36c806b001e259c01888d919221d74422827304e22eb44608163191219e451a82b901821d7c4f380aa800f01ac4b38031001632440038283018e0024237855515fd002646c800b00d6259c64880310506031c0ce8c11167e160c0078ac9121636cc367808915fe09b403783170b6e16b41fd88450f56058c21187e90181001e22a806b001e2eac3d586e91c36002c4b38c9115c234f446c8a191dca2cfc01885831f8e03fc723800707220e241c783770aae1f1c7b080e516ee28c4790875d13ce370c5d68ed11e6e09ac0c3816d1c0a24f416b87470846010c1458009147203544878e0f16ae3ecc6a885c10fea32e466a8b1b0bae311c76c82071dda184465988151e56082479f8b7f18c63f9c017888f00da028c444807f0e7e07cc41e82eb0c8d00be79b8ae11a7a23647728fef15921a046e9890b15de25144a1871f1f760814076400780d6003c5d587ab12ce236459f8583000e00bc2da85b70b5a16942a283fb01ca1d7c4f3842315922d845ab890b15de368427c807902c6030203cc967175a23643af8b3f0be6267426482eb0e7e067c3ed8529131625d45e7402f9756001c2e08fb300d6003c3d586e91c36002c4b38c9115c234f47728b3f0062160c7e380ff1c8e1d742af819b02da381449e8f211b8628e406a8bad05ae12f43a38e0f19721fd466a85d70e0e01e429688d307d6250c6a88f6116ee059c102802f0d0a3b4479b87fb1e56316c4748f3f0c22324c5bf8091102a1e2c6318fbb087e3f9c05640799fde002c72380ff00d6259c64880311c0a035425e8cb903363c840078ae11a7a1d746e182d71c1e33543838bab167e1eac49e816d14723b945d687470fea175c2c183530b823ecc3748e1b11b23f1c5a88ac91e6e242c10b8dd3128616ac0b3820511d2104c40a80a5091a22247688ed9072e3cac79f8cdb18c6) (ReplayFast.packedGroup 6 0x381406a401d88b2147c5d6809d04b2222a00dcbaf037628c42398d8c80330a4c31d400980762e94003800b003a006c004852b10321eb45d5828304d6008400c85a70b5e142427a800712ce20645d58c55175a14ac3d6800b050609ac34183fb133214c46488bcf0092273c431899104e21cc4025831c80432e9401d801d00360024003852b0f5a002c40c8bab050609ac4b389990a621a0c57a8d6b192216bc28484f5139e2eb401083fb179e01244318991126e012c398836b0c5e0dbc06e88fc804322c45d140199ad62e92004c01b00762e94004801900422eb200cc01917590086003897d12f60a4c3c28baf001a004421482d11ad614d41828515004a00845d5828318aa02342f4819717fa34fc60586af05e900961ac834480432ebc3d58b650c9e2f541b04019975e006c003899916ca2eac04680090506164401d8ba5001a0044214802b120e065c0c68c9708b635ac1828c4a80132ebc003801b00762e940058af511b235ac010878512fa25ec1498acb15aa147c5d6807308520b44491806d1432009450c8af505262eb446c8acb15b21eac6b1801900121f7c3c0877f06860972012cbab011a00945d58283009607d4483849f10c20bac0f14025804a01bc5d681f5120e127c064886080df27bc2848a6f01f235ca012cbaf011a0a0c5d68429124601cc0128a6f057a35cc483810b041d01b65d78bad0852248c039800700162e8c068828b07a60d842b78d6317560234058802514de01b45d5819100961eb4121809b042a02dc254406d984a0af4085806c8043006c00e8ba5000e35ac46c8af5175e00ec4cc859116ca2eac141808d00de28644dc80491262018c5d687d5004202a404a83e5124635b41188907152d008657a88d9000e2664024893713722d945d5800b192235ac1688515004a01ec005800713322d945d582830b2200840c8807f0f5a20b410d84fd109101fe433886f017101ee3178c4a80df006c003899916ca2eac1418c9111b22ebc5d1806f17da051404a83e507ea016c2e38231032e07d427f406f800e006c5d78c91007626645b28bab05062e8c058814707a616445d28d6b021a01bc5d58021032208544248221044a34e2037c1c3055501b6483880c80970b8c62684a8809328640628b65175635ac6468a8700922f3a012c49f0a1201fa00dc007004a1c2c5d587ab0a5600945d28bad175e10a400d89230f0a012a00dc2e90a76250c22d8a99009625ec4be829300360b4421480db0c06147c31d404b8022001c3858bab0f56226402b82f70332017a012c02500962e9401d8d99033a163c0058283000e259c6488b3f0a5608d4407882d18ee325c05684fd1091012e003802512ce2cfc5d5880e804b009446c803b174a0a0c5d78bad08520b4403680a9012a012c491406d833a163c6cc80a5159201ec3ab404b819a00d63d687ab078500965d6802512f62e944be8293175e10a43c2892305a22eac3d5803511b204544a1804b0a121b7c16082ab048617d2025c007003a00944bd8ba512fa0a4c46c8115128625cc79b8baf08521e144918f230e8e002c7238dc305fa381406a84bd1972095c2eb82d117561eac7b0863b1a5a01bc28f8de512f21df43768c24804b3c8c00387470016391c6e182fd1c0a035425e8cb904ae175c5d7842917561eac01a801d1ec22c9443788670fbe025476880250a2a142453b40358076002c01a87ad0f5631bc135403580762e9401a8bad00160a0c13581f5175e02340ce858f11b210a4036804b0f0a25f44bd89230526029455f4035806a2eb2025c00b050609ac0fa808d00da10a40ce858f11b2001c5928ac90fbe025405240419f763f9c4a281d70cba07541f44035800e00746e18083018625ec5d2897d05262ebc214878512462eac0e58f371e461d1c0058e4705fa381406a84bd1972095c2eb82d111b23d8401d8c07022a17d44a181eb05560104037888f061604341a0836d006a012c1b48089011e181c2688199018102265d780890bc60a3438088bc818f14a42b8406f974a0a4c768806e8187001c5d5880e81073c8c00387470016391c6e182fd1c0a035425e8cb904ae175c5d28baf05a210a400e8f61007615bc3ef8093012a3b4404180c312e625f44bd8d251e6e0a4c0f5806e818700ec5d7800705a210a43ef8093012a020c7688f230e8e002c7238dc305fa381406a84bd1972095c2eb801d1ec20092041cb3d0ade10a4005851500da0a84086866b0d1a133c268804101060ce41358369117900967f78bab175e176c79188d91dca370c17e8ba500d622645648f370bea1fe40f58024818322f46c1401d803a2eb203acbaf0836028c4bc864104be29c46d488070ade32b2035cb6700d5019e7688dc305fa381406a84bd19722eac3d58e1b1dca2e944ab8e0f19aa1c1c76c88e91dda104c40a81ef07d207543d08fe718c6336c79f8f2b19660fcc77c8efb12a20adc2d5895509f205a469e401d80162e94003801d0182030c5d5870b12ce08d465885310e420c6a00ec00b01be00ec5d28007003a2cfc4b3852b1332203c3d6882d12d216445d58721046635ac0ce80ac803b236420e800b01be00ec5d28baf01460b441b9801d017e019c6b585b907d6043404484310a4614cc3824067850603f42c7819d014a2b2200ec41d01462ebc5d28007175600746b58d63061a))) (q (ReplayFast.packedGroup 6 0x3f1c2e085db1e6e34ec3e280fb112607f47238ed10b7a35445d08ba30e2a247c36d8cb911763c8c2eb87f91ec23ecc30888150b8a33540438ed9012a2dfc631803711ca3814049404d91b200aa014cba717462eb401481b7037a06fc0dd8bfb174a2e5c518863b0a3e2b4456c8ba103e221045d6869911b22b2457b8085166a0df40a9899b10da013402c873f16321d4428383c2810b2cac554872f0a5218e432687e510da2e645d54029974a2e8c5d08e471da23c8c6e18ba7175a046c7f785c1015a3ecc702808503e23b944208373082e2364564890b005206844cb856f1702343a014ce471a761f145d38dd301f6224c6a88ba117461c5448f86db1972311c2ed8f3703fa16f445d85d70ff23f1c1f183e107be0f940f584070b7e3b641908029005e324c2d485b11612043c63688bd15d102162e085db1e6e34ec3e28dd301f6224c0fe85bd1aa22e845d18715123e1b6c65c88bb0bae1fe47e382e9087202140438ed9012a0234049cba7175a0d6c0ec8cb31756386c34386e90126316a056c86f139a00aa054c16f174d029629682e9060a0184222891306a1028e5d18239174d027e5d58e1b0dd20f0204ecba703ea07dc00a84690549026e3378072809f013c5d14097967e2d9c21140959e6e176c474409397422e8c38a805e80533cb479b808711d233643c5878d089e00a2042c14319aa0214203408f8162163c6a64029843e32fc014406d9b862e940438cc500da101a046cf2b082601c41224089975e3c8c6628082810b25e4320861c81073f1c2e0800880ff1a644b68d0080f72cf46b1405d80ba2e8a03cc2e90a76130a03ac28318ed01ce32d870d0d2101be795800f80de2dfc79b85db001d01c679b85db065901be2ed8c8e80db1e5451c40678102074a02fcd3b1aa229d202ec70f14a5016e5d5819d0506161464b4057966e1c0a007cf3f001d01465d1828b01c605c2027c0e700b900be79b8f2b041200ba025c0eb0841012669d8a83174101067728cb9188e1c1c6628c35010a287a017cf3f005d00ee772803a807f1a6c5f7853f18ce2b4a01dc3211966055c2df40379f661704020403186e616e42ef4029843a088a012c9731615002e7918baf04ae002a00ec97b0ee5006e4b98c2c801b227c410400b8e0e175c004cf370bb600c2003c007003600340048ba5001608d400e8d6a800f001c00d8b3f001a358c5d5401d8a0627ba00dc8d9175e00340048ba5000e002c57a8ac90a06141400d8bab13de07dc2a5401b8a0a1eac5b28b2b175a152c21480930fbd003600d800d03b22eaa006c007001a1eac295400d803607645d58bad00121eac5d7845708b2006c006805f05a210a411880931186248c23c8243178a064c06d8c24803700245d2800700360074141858f033a14ac3d58235192e23642298ac9121606940278068803b00745d64021987a025a00ecbaf0852001c5d282d100360674141800908a6116422b8c21003a2364564890b15ee163c04681a50986222c51882eb055e00fc19a8d83049a26ac02d802912722e8c03c85f913fa1d944e582a713321d7c572897504f20924515847908f6230c1de8393012a225c1518b3901b211344078593140d0076004845708b2114c5d78429003606741418ba50b1e0234051888b1462280c01f80790bf21d9400e87ad0f561ee430489b3034a01a200ecba500122ebc214845908ae114c00d808d140601e43b2888b007e17e41578a3106e6181c0ce8283000e23645548d0f13662ad402881e1004a0f7c0f488731a41006e5d6800717561eac295800717561eac7e38009174a002c72380210a063fbc01d8baf000e2e940048bab0042140c00e85db1e6e002c2d485b11fde10a41688f230e8e1eac3748e1b1dca3f1c6e182fd1c8e1704702807501aa12f465c82570bae1fe400d8fb311b22b246e9890b12ae383c66a870711d2104c40a81ef07d207543d08fe718c6336c79f8f2b0642316c325828b006e222c02b809308ca31ec129816e807723640358f371ba600ac7d98baf0bb63d8479187471dca370c17e8ba50b82381406a84bd1972095c2eb87f90c2220540f783e903aa1e847f38c6316fe23a43838cd51c1e255c3208795143e3b44217402b9a5a1dac015401b9842115c22c8baf06e6037c3d58b3d08fa120423f801b0d2a28bc4458a0318da35744ca81b50a41007621487ab0f0e027c5b3801d1116266431d82af0b39008601088d9175e002c0038009175601ac2ed8f3708522e941688f230e8e1eac7e38dc305fa391c22985c11fde2b247028af71ba6035425e8cb904ae175c3fc803b0562015c1bc809312f6248c1338c7b0fa62cac1f08fb316ae07ac033403b8016391c6e182fd01aa12f465c800908a63fbc2e0845711b23d842ed800717561eac7e38ba5111628c4157802b1f6618441138c6316fe23a43838cd51c1e0b5c0d489571a7a354c6a889790c821a6410885211622044463d402b967a34b43b28aa88043002c5d7800700122eac035837311b2176c79b8429174a0b4479187470f563f1c6e18e4708a617040518fef1592008403a890b15ee12f46e98cb904ae175c3fc802508fe36347d9856f17aa2d5c03340258012308422b845908a62ebc1b980df08522e94003888b140601c451882af132a01e43b28aa90ae2343c55a889914e20ea41a7402185fa) (q (ReplayFast.packedGroup 6 0x6fc0de8ba508ee00e422a805710822f2441f83ef1012200c00181c9035a09f42f880cb1771008e56e807f06c900860028ba680372ea45d780090f56025a004cbab000207e44588ba680032e84004802517522e9c011801b001226845d08ba5175625842988b3f175a046c0108bab033a16ec0f886090f0e165456482a70f5a11044858001073e04e45188a268047006c00489a1174a2eac4b08531167e2eb45d08ba30b7618243c385950f5a2e9c141819d0236084c564890b033a0f345e1853680372e840048025174a006a010c0eb087a326c014401b974e008c00d8009004e2e9c0118009175e2eb408d82d1004100a65cb801e804f2ebc03287ad1161008e5d4800900d5006656a801880372ea45d1801b00462e9c5d6811a80472e945d58ba7033a0a0c2c78ba1001216ec5d78bad05a22e5c01080650f5a1edc01a8c77192e18240578ac91462242c6c181a501b100865cb8bab174e06741418baf06e6105c0d08dcb00ee0ee41db83c303ee28c446c81371091006e004801a803b3b44043400980122e9c0028ba8801300245d4400d80ba0ab2005cee5004100265d38ba1003a1eb43d588b117462b8400e87ab1c3a1eb45d388b11aa234ec3e28dd301f601245d08ba30e2a247c712889303fa391c76885bd001a32e445d8bab1f8e2eb45d78f230bae008c7f780291f6617040ec80091da2391c5d38d3b0f8a03ec00e87ab001a32e45d58bad0f5a2ebc011802903b23b9462387b90f6e18242e08fb31fde176c79b889303fa16f445d8f230bae1fe470e88b11aa22e845d18715123e38942c78283033a084c0578c9700ea3f1c7b080bf06e62e5c7028a3100be0f1476c8ba50e5602440178ac911162fbc201890b132a02ec1ed40098012002c02086411545008e5d5858f174e0a0c0ce8213015e325c29681bd17a606e4034846b170e009c081849f004603a4278833c805300743d587ad0f721edc5c78ba5174e2eac141858f033a325c56a89b3137e01a40d2401d803a14aa00fc141175500765d28029006217047b080331dca3c8c5d68d3b0f8a374c07d889303fa391c76885bd1f8e2e8400e8fb300563fbc00f8bad005200c446c802b15922bdc577890b1fde00747d98ba110823d840198d3b0f8a374c07d889303fa391c76885bd0d32166c0f88c1d1622278c4f985710e5e14a40cf8dc30b5600ec2c78c0717561f7c4758036807717047728f231c8e3f1c0d28e051c1e243c65c88bb188e002c2eb80670111007e6a98dc30b5605f436d8cb91176311c00585d701123354079801f0102055c3498150806f21b43a8402b805200c400e8fb30b823d840198baf0bb63c8c5d3828b175a34ec3e28dd301f6224c0fe8e471da216f479b8fc7174214b40de8b9b08a6145402289430dd2370c2d5802b174e14b42298943037a2eb45d782d11742210434c81f1183a2c442b887850e5e14a40cf80851b0609dc4bf402b9aa605f436d8cb91176175c3fc8611102a381401b802b0b22301c6c480b50d7d00de7728c471b863ecc7918baf1c8e3cdc7e38bad1a760ad40ae814b00da30d404a8ed916fe3bb4631803711ca32cc582803a80572e9c22985f5037a14b414587e30eae06645a480a2803b2e8442088d9167a21bc0158ad50e7a0074595897d052601144f68645155101165d38bab013a22c2018cba5175e176c79b8f231a761f146e980fb112607f47238ed10b7a2eb4014803111b20b440158e05121e32e445d85d70ff2383c2e08fb31fde00cc7728fc715922bbc57b8dc30b5601141b98bad082e2e8434c804d1132301c4e08b35167213944cd808a809b381421e8373187e3b447e38bad174226c40f587bd15463b640438eed012a104c40a81ef07d207543d08fe718c601c47958cb307e60adc70e8e1b0cde01cc1f38a78808b354c02289790c8206ca022cd3b0b5638147728bad0f7a2a8c76c80871dda025401d808c80672e940148baf175a00cc2e08f611e4634ec3e280fb112607f47238ed10b7a026419d8cb91176175c5d58fc7008a2e844208ba711b201841458bad0d32166c0f88c1d1622278c4f985710f0a1cbc294819f179a2f145648c071b420974272404580b22e9c46c8b3d0056301c022804c80b33ecc02c8445174e01841458b9b08a60c1451480b316920d2a02ccfef0012021c66a8e051c1d01360de8173014900ce2228ba700c214ec174828b082e0dcc075830302661e9c61f83510b5216c4681819303b602f40f380790af20d52014cba1174600a45708bae805314ac5d28ba1174600a47b08d3b0f8a374c07d889303fa391c76885bd1aa2012438a891f0db632e445d8f230bae370c0268dc31c8e00a42e08bad05a22e844208ba30d323d842ed8f371a761f145d38dd301f6224c0fe8ed10b7a354438a891f0db632e445d8f230bae1fe47e3852d037a114c28a894300662e9c296845312862eb41688ba10d322cf456a886f0e7a0074603804512fa0a4c6c889ed0c2623d40cf8aa7091e03d460e8a19074a01dc3638acd196e1f8c09f81de80673ecc308881500b23b940f88c1d162215c43c2872f0a52067c26384d31c0a052c04280410ade025403b879316fe07ac087803318c6101c2df809f006e0c84095404d9fde01347d98083010e33540798e05029502165d3852d165618e432687e505f62eac019852080b3) (ReplayFast.packedGroup 6 0x5d48001000e2e9a000c005000600045d480090b6a010a004c005175a000c5d381bd17420024186802480132eb44478002800b003c5d68005174a2ea4005800300020b440068ba3174e282402880091756358c03d86630ade0abc28a86f917062632004c00317462e9c14581bd0b8614d4548806100a211145d680091a1a2994152804700221484080400d801e2eb400288d90016000c1828ba517522e840f880150d322eac5ef8ba7050600340078bad000a2e9c0018535037a0c142dc820b01e203bc60c400d962227f44bd857117ba0a4c294819f0da20d245564005975e003c5d4800300022e845d38005037a20645708bab070a00fc006400f801e2ea4000800b0006005c5d187ab17422e9447c86630d4618143b58ba705ea0a2c0de8063174e2eb40018515000214b422980130669005e0078ba51752002c00ac001174207c4331400f974e2eac0078ba51752002c0018bad17362f4c031801511b2000457a8ba1143207c40ad893117ba2a2454580c7133100565d18015003d004e25c86be801f2ea45d3800b175e2cfc4b3800f17460e1a006c967046a0032007cbaf00162ea459f8ba112ce00b459288db11aa2f72006c9e915c2008c5d1400b80062eb45d48ba7000a16d40de800d0516002c00782010599003e5d38ba9000a003400185b518d2066c5d08003037a16d403f88d917422b4c5d7400d80062e9c2da845d175a003410182010035003600185b503362e9c00185b5037a2e845d18a190d322e845d789e9000611745d6896713b2371a005c20301c6098a004c285009d000e5d28d6b000300040018467001621f2001cba700162e840018ba30e2a354469d8dd300922ea40068e1d00422eac0ce80010b0a1f141308893104207f47e38bad002615542ac8557003a3cdc002870b1c8e3b9400485b70506016c2d685a514322b847b08c1d175e3c8c2ed8d15001e2e840018ba30002004c34c85b7162225ec46c89fd00322e92007cfb30b8222e46cc84cd0c2220540f583df154618b400b800e803b00040098ba10b6e0092009cba100062e8c0058bab000207e45708baf0335002e000800b0b6a00a45d68ba7173607041fc400b8002160c5d3800b17522f140cf8012801f176c79b86991ec2136c7918ed1003a003a010c2610829004e5d080031746004c2c387ab0d3228645d281f10315003e492809519422dfc79f8c63164e009c48d800f1fc600841f44013974e004c5d6811a80272eb40148001001616dc0098ba680532ebc5d0800315c22e8a009c38300263112013cfe701ed00867f78ca2801f3fbc3d1400d84c20152005c003174600045d68ba117521eac0058b67004a16ec007837f082e00845d2884116ee1334262886d0dce00344bb8293162a18ec318851f07d900365d1867b14422e841f38699013622840064021975205d4005400f9742000c5d18ae1175d002e5d486e91a761f140018d5117422e8c38a82611126374c178891f0db62e9c7f78ee503fa00047e38bad000a160c7238cb90012002c7b08c1d0d322b8450c8b031da22ebc7918c470bae003c0018ba117462ea40058699162225ec2c380191749003e7d985c106a613340c083e703d6026c15b8cc5001e3cac6598eed1db230d470287bc80172e840018ba3174e00045d685b7071211545cb800b082e15a41fc81bb01e20c3c4ca8c0515c206840c081608017000c5d08ba315c22eba004c41f04ad000e0018001174e2eac0fc88b0800700045d680030012002c0108ba100960092010cba9001600240018001175a2014010802b0051002e5d0800b004a000c0008bad0012066c1018201005d002e5d68003001200045d480330336080c100802f1ec234ec6e182d70f8a06ac01082d31c8e15a45d083770ede0d1c3ec800b1dca30f47028e1b08aa17047d98ba51f8e2e9c6e9801b0b563fbc0138f23006100be075802e80672e845d48ba51082000c5d682d10002160c00487ab06ee236456a8ba7137e26cc1458299027a19a443680330a9a2aac1ce8427015100ce000800303360026000855700062eb45d080330b6e16942d68025001100ce5d08001006616dc0124033806600040018da50b6a15642a785550aae15145d68ba1174e0a540ce88b1011e16dc2d285ad11b222e45d280271a6e2b24485884904b62e9c0ce829501621b3c05384d100a6240c0af81ec806700045d080330b6e0092019cd3b0f8a2e9c6e980fb11260cec5d48bab1c363b9400085b51fde000c7e38ba1000a391c2db8cb9068e3d8412b80331f6617045d28dc30b5638140138e0f1e4633542eb8c3d006300c403e4033800216d45d68ba711b20a2c2d685a50b6e1eac2ab854500062e845d2802715aa210433489b3137e21b40548aaa806300f4037402f94062faa015c3770b0608041018ba705160e0c29d8061088a0ba42a88a311522178c604835080532e9c14583831462098c0508b488013160c5d3828b070614ec4028aaf146202a2001c009175e00045d08003174a16d42db802791b22ea4330896700ae2f2407280aa8037145424f82da80072e845d78ba90cc200240008bad12ce1eac59f801b13d223643a2823d000615742a6855b07de2e9425f88410e3220fc5f8899c8007006c0008009175200845d08baf12ce236411e8661167e27a43a285830f562e9c01181b70376))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4080804080090000000400000000000000000a0008000000810100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4080804080090000000400000000000000000a0008000000810100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4080804080090000000400000000000000000a0008000000810100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 59, 87, 101, 103, 174, 204, 207, 219, 226, 235, 243, 250] 0x4080804080090000000400000000000000000a0008000000810100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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

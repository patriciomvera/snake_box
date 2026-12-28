import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15e6b5568)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ba36c6685d)) (.fork (leaf 0x17a2744a81d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be33c6588f)) (.fork (leaf 0x19226444809) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f63d4798e3)) (.fork (leaf 0x17e2c45788f) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x15687c)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da39452865)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3646a855)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ea2d452895) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14f8ee)) (leaf 0x2023045e8a1)) (.fork (leaf 0xfa1b435865) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023846c8a1)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1c2344668c9)) (.fork (leaf 0x19e2bc4780f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe1dc33837) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x102145) (leaf 0x1f23a473869)) (.fork (leaf 0x1d22a452889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1c23646b899)) (.fork (leaf 0x1b62744d893) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd219431825) (leaf 0x4f01e)) (.fork (leaf 0x1f22e45b899) (leaf 0x14f69752c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 49 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1656c3298)) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a432829) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x17e2844f81f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x19a2744888d) (leaf 0x122814))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1e638c698b3)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x63e)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21d432835) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee3646b897)) (.fork (leaf 0x1422644b889) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xce19431843) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1528f4)) (leaf 0x1ca324628c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea394718a5)) (.fork (leaf 0x1c22844e891) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x13625c49883) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762dc59833) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021fc2f83f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1da2f4568ab) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63746d85b)) (.fork (leaf 0x1422744d895) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12222408809)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 51 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(finish h)⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x161ebc296)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd219c32849) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3746a89d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x19e31c4784f)) (.fork (leaf 0x1962ac45883) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f63dc79873)) (.fork (leaf 0x1de2fc578ab) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x18ff1862e)) (leaf 0x1b232463889)) (.fork (leaf 0xf21d439835) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1d239c71867)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1722dc4b837) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x173ee02a0)) (leaf 0x1c631461883)) (.fork (leaf 0xda1942682d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e639c718a3)) (.fork (leaf 0x1822844f899) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ae35469853)) (.fork (leaf 0x16228448889) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762d459893) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da3346284d)) (.fork (leaf 0x102a03) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15e2b45582b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1c23646a899)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x2402803004003004)) (.fork (leaf 0x1101b9) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 50 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 63 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 55 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1696cb29a)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13e25c4781f) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c66851)) (.fork (leaf 0x19e2444788b) (leaf 0x123816))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622bc56831) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a23346584d)) (.fork (leaf 0xf21dc39867) (leaf 0x11a804))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d239c728c9)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1b22e44c889) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x2023e460881)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1548f8)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021c437869) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1c629451883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e634c49853)) (.fork (leaf 0x16a2744a893) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x10d1b3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c6388f)) (.fork (leaf 0x18628c41803) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1de33c5786f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1b632c4d85b)) (.fork (leaf 0x17a2844e895) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13a2540e815)) (.fork (leaf 0x1762cc4d83b) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 52 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14b8e6)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c23746689d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19e32c4784f)) (.fork (leaf 0x19623445883) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1de2c45782f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x15787e)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1aa3144a855)) (.fork (leaf 0x16e2644b893) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x150870)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1b43584d) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ce394718a3)) (.fork (leaf 0x14227c4e891) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1a224447889) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16e2d4598a3) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da374688cd)) (.fork (leaf 0x1021e43b859) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23646b899)) (.fork (leaf 0x17627c4d893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x7506a)) (.fork (leaf 0x1722d454839) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 50 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14d8ea)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xde1b43582b) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1be27c4d897) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1a233c668c9)) (.fork (leaf 0x19a2744680d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xea15429815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1622bc568a9) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b6334658c3)) (.fork (leaf 0xea1942a835) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1722644a889) (leaf 0x129822))) (.fork (.fork (leaf 0xd619431823) (leaf 0x2023fc70881)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1538f6)) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ca38c52865)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e635c69893)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12681c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de344678cb)) (.fork (leaf 0x14622c41803) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1de39c678af)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be36c4d85b)) (.fork (leaf 0x13a26c4681d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1596ab292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x14c868)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d21e434867) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x17e2844f897) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de33c4784f)) (.fork (leaf 0x15a2744688b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x17e2bc4782f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2b9)) (leaf 0x1d232462889)) (.fork (leaf 0xea1cc32835) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee39c71867)) (.fork (leaf 0x1171a5) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x110a1f)) (.fork (leaf 0x17e2dc4b837) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x176ee65ca)) (leaf 0x1c632c61883)) (.fork (leaf 0xfe1bc35867) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1d239471865)) (.fork (leaf 0x1822844e899) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e6354698c3)) (.fork (leaf 0x12e25449883) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x10f1f5)) (.fork (leaf 0x1e62d459893) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3344684d)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1da3945686d)) (.fork (leaf 0x1762bc5588b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1b23544c859)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11620c05803)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 51 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(start h 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 56 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16bed029c)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x116a2b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c234467891)) (.fork (leaf 0x15e27c4788b) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822c457891) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da374668cb)) (.fork (leaf 0xfe1dc39837) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1722a453889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x17627c4e89b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x5)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1558fa)) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239452865)) (.fork (leaf 0x1c62ac51883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1aa2744c895) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16a2cc52895) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c4784f)) (.fork (leaf 0x13224444809) (leaf 0xc658523e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e2c4578a7) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ba2f45089d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x4207c0e81b)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x15d6b3564)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 53 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15eeb656a)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x398370680ce18823026) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ba2744681d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de33c6588f)) (.fork (leaf 0x11e23445883) (leaf 0x120810))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1de2c45788f) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1887092ac)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea39462865)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ea35462895)) (.fork (leaf 0x115195) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ea2d452835) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x16fed829e)) (leaf 0x2023045c8a1)) (.fork (leaf 0xda1ac3282d) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e639c728e3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c234466891)) (.fork (leaf 0x14224447889) (leaf 0x124818))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e22c456891) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a23346288d)) (.fork (leaf 0x106a0b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239c54869)) (.fork (leaf 0x1d22c454889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1b62744d88b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x6a054)) (.fork (leaf 0x1f22e45b839) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 49 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(inc h 61 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 54 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x165ec4298)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21a432849) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x19a2b44e88d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1e638c59873)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1d432835) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16e2bc538a3) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee35c63897)) (.fork (leaf 0x1b22644b889) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17aeee2a4)) (leaf 0x1ca334628c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1822844e821) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b635c69853)) (.fork (leaf 0x16626c49883) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e62dc59893) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x20220438841) (leaf 0x11e80c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17a2c4568a5) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c6585b)) (.fork (leaf 0x17a2744d895) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x15222414809)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 51 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 57 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1626bd296)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d21a433865) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14227c4d897) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de37c6784f)) (.fork (leaf 0x15a2444688b) (leaf 0x121892))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17e2bc5388f) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2b5)) (leaf 0x1a232462889)) (.fork (leaf 0xfa1d439835) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de39c71867)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16e2cc53897) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1518f2)) (leaf 0x1a631c61883)) (.fork (leaf 0xe21bc3584f) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1822844f891) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1a22c448889) (leaf 0x12589a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1e62d4598a3) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1da3746684d)) (.fork (leaf 0x1021f43683d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1762b45588b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1b235464859)) (.fork (leaf 0x1b627c4d81b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 50 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(start h 2 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14e86c)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1be27c4781f) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e2344678c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da334658c5)) (.fork (leaf 0xf21dc33837) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1d239c72869)) (.fork (leaf 0x15229c52889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13e2744d893) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x2023c460881)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x181efc2a8)) (leaf 0x1aa33462845)) (.fork (leaf 0xea1cc29833) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3a472865)) (.fork (leaf 0x16629c51883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1111b3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be3446788f)) (.fork (leaf 0x110a1f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023c4768e9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1422744a81d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762ac4d83b) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 59 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(conC h 7 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1616bb296)) (leaf 0x1822f45689d)) (.fork (leaf 0xe21a433865) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ba3546689d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be33c6384f)) (.fork (leaf 0x19623c45883) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63dc798d3)) (.fork (leaf 0x15e2ac5388f) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18bf102ae)) (leaf 0x19231c62889)) (.fork (leaf 0xf21d439865) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x16e27c4c897) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17e2e45b897) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x172ede2a0)) (leaf 0x19631461883)) (.fork (leaf 0xda1ac2682d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e6394718a3)) (.fork (leaf 0x1c22844f89d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x16224446889) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3446684d)) (.fork (leaf 0x1021e43a869) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1d239454869)) (.fork (leaf 0x1762bc568ab) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1b235c4c859)) (.fork (leaf 0x17627c4d88b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x2102202402803004)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x15269d28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 50 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 62 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 55 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x168eca29a)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be35c6789f)) (.fork (leaf 0x13e26c4781f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e2344678cd)) (.fork (leaf 0x13e2444788b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622bc56891) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ea1d432835) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16e2bc53827) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1722844c889) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe619431843) (leaf 0x2023f470881)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e6f52a6)) (leaf 0x1ca334648c5)) (.fork (leaf 0x10616f) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x14e29451883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e636c698c3)) (.fork (leaf 0x16a2644a893) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1a233c6584f)) (.fork (leaf 0x14624c41803) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1de39c5786f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ba2744d81d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762cc5583b) (leaf 0x159eac556)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 52 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 58 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x164ec2298)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d21c434865) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1be2844f88f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x19a2b44688b) (leaf 0xced96242))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1f63cc69873)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2bd)) (leaf 0x1d234464889)) (.fork (leaf 0xea1cc2a835) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e29c4b837) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1776e75cc)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde1ac3382f) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da394718c5)) (.fork (leaf 0x1422744c821) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e635469853)) (.fork (leaf 0x16625449883) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762dc59893) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021fc3b83f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1da3345686d)) (.fork (leaf 0x15e2ac4582b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba36c6985b)) (.fork (leaf 0x10d19b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14620c11803)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 51 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(start h 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 56 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16ced229c)) (leaf 0x118a2f)) (.fork (leaf 0xe21b43584d) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023846f8a1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e234467851)) (.fork (leaf 0x19e2bc4788b) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1622bc48831) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ee1dc39867) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1622a452889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b235c6a859)) (.fork (leaf 0x13e2744d81b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x7)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14ee9628c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1857032aa)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1e61cc31833) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3b472865)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b235462855)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12781e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1722d452835) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x19e32c6388f)) (.fork (leaf 0x19224444809) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1de2c4578a7) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13a2544681d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 53 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 60 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15eeb6294)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ba2744a81d) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be33c6584f)) (.fork (leaf 0x1922a444809) (leaf 0xc8589310))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f63d479873)) (.fork (leaf 0x1de2fc588af) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1568fc)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea394628a5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ea3746a855)) (.fork (leaf 0x10e195) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x2023e4748d9)) (.fork (leaf 0x16a2944a835) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x16f6d729e)) (leaf 0x2023045c8b1)) (.fork (leaf 0xda1ac3284d) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e2344668c9)) (.fork (leaf 0x12223c46889) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822c456891) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1da344668c5)) (.fork (leaf 0x1ee1dc33837) (leaf 0xb8569236))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1d239c64869)) (.fork (leaf 0x1722c454889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1c23646b859)) (.fork (leaf 0x1762744d88b) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xea19431845) (leaf 0x5b036)) (.fork (leaf 0x1722dc4c839) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 49 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 54 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1656c3584)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d21e434865) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1be2844f81f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x19a2b44888d) (leaf 0x122894))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1e638c69873)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x19e334658c3)) (.fork (leaf 0xfa1d432855) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be35c69897)) (.fork (leaf 0x1722644b889) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce19431823) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a6ed2a4)) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea39471865)) (.fork (leaf 0x14227448821) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b635c69893)) (.fork (leaf 0x16625c49883) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1da2b45588d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ba2844e89b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1322240c809)) (.fork (leaf 0x17e2ec5589b) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 51 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 57 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x161ebc576)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd219c32829) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3746689d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de37c6788f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x121812))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1de2bc5588f) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2b3)) (leaf 0x1d232463889)) (.fork (leaf 0xfa1d439865) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de39c718c7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x16e27c4b893) (leaf 0x128820))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2dc59897) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x151872)) (leaf 0x19631c61883)) (.fork (leaf 0xe21bc35867) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ce38c51863)) (.fork (leaf 0x1c22844f899) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b6354698c3)) (.fork (leaf 0x1a228448889) (leaf 0x12581a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x19a3144684d)) (.fork (leaf 0x1021f43a86d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1762b4558a3) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23646a8c9)) (.fork (leaf 0x17627c4d81b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xda19422825) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2f45d89b) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 50 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(start h 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1696cb594)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xda19426845))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c2344678c9)) (.fork (leaf 0x15e27c4888f) (leaf 0x123896))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822c4578a9) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba334658c5)) (.fork (leaf 0xf21dc39837) (leaf 0xb4561234))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c728a9)) (.fork (leaf 0x1101a7) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x2023c470881)) (.fork (leaf 0x1722dc5a899) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1816fb2a8)) (leaf 0x1ca354668c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15629c51883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1aa34c62855)) (.fork (leaf 0x1aa2744a893) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x10f1b3) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233c6384f)) (.fork (leaf 0x10ea1b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023c4778d1)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1ba2844e895) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xea1541a815)) (.fork (leaf 0x1f62ec5589b) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 52 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 59 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x160eba296)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be33c6388f)) (.fork (leaf 0x13623c45883) (leaf 0xca58d240))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e2bc558a7) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1578fe)) (leaf 0x1ae33c63847)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de3a4738e3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ae2644b893) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1722dc59897) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1508f0)) (leaf 0x18e31461883)) (.fork (leaf 0xfa1b43582d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e6394718c3)) (.fork (leaf 0x1822844f89d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ae354698c3)) (.fork (leaf 0x14224446889) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16e2d459893) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba3446684d)) (.fork (leaf 0x1021e43b839) (leaf 0xba56d236))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1d239464869)) (.fork (leaf 0x15e2b4558a3) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1f23646b859)) (.fork (leaf 0x1b627c4d893) (leaf 0x12b826))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x79072)) (.fork (leaf 0x1722d44c839) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 50 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1686c929a)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde1ac3182b) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13e26c4b81f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c2344678cd)) (.fork (leaf 0x19a2b44680d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822c4578ad) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b63346588b)) (.fork (leaf 0x1ea1d432855) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1b22644a889) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x2023fc60881)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17def42a6)) (leaf 0x1aa334648c5)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x10e1a1) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e635c69853)) (.fork (leaf 0x13a2644a893) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e62ec59893) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1a233c6588f)) (.fork (leaf 0x18622c41803) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1de39c6786f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1b634c6585b)) (.fork (leaf 0x17a2744d81d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 52 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 58 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14c8e8)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d21a433829) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14227c4b81f) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x19a2744688b) (leaf 0xce595242))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f63cc71873)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2bb)) (leaf 0x1b234464889)) (.fork (leaf 0x1ea1d439865) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ce38c63867)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be3646b897)) (.fork (leaf 0x1ae27c4b817) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1776e72a2)) (leaf 0x1c634c61883)) (.fork (leaf 0xde1ac3384f) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1c22844e899) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e635469893)) (.fork (leaf 0x13625449883) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1161f5)) (.fork (leaf 0x1762dc598a3) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021fc3b85f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1762bc5582b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be3746d85b)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x12c828))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12620c09803)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x155ea4290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(start h 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 56 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16c6d129c)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xe21b435865) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2023846f8d9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c234467851)) (.fork (leaf 0x19e27c4788b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1e22c457891) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba3346588d)) (.fork (leaf 0xee1cc33837) (leaf 0xb6565234))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23a473869)) (.fork (leaf 0x1d22a453889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1b235c6a899)) (.fork (leaf 0x1b627c4e89b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x85)) (.fork (leaf 0x1822e45b899) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x184f022aa)) (leaf 0x1ce324638c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1c62cc51883) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b235462895)) (.fork (leaf 0x1aa2d44c895) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de33c658c7)) (.fork (leaf 0x15224444809) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1622bc5388f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x17a2844e81d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 53 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 60 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14b866)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c23746a89d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1de33c6584f)) (.fork (leaf 0x13623445883) (leaf 0x120890))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1622bc4782f) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x188f0a2ac)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ca31452865)) (.fork (leaf 0x15a29451825) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea35462855)) (.fork (leaf 0x13e2644b893) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ea2d44a835) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1706d929e)) (leaf 0x202304588a1)) (.fork (leaf 0x1da1b435865) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ce394718c3)) (.fork (leaf 0x14227c4e899) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e234466891)) (.fork (leaf 0x16224447889) (leaf 0x124898))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a23346284d)) (.fork (leaf 0x1021e43b869) (leaf 0xb956b236))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1d22e454889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1b235c64859)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x73066)) (.fork (leaf 0x1822e45a8a9) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 50 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 61 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 54 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x165ec4586)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d21a432829) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1be36c6789f)) (.fork (leaf 0x17e27c4d897) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x15a2744680d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1e634c59873)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1d42a835) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1422644a889) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14b68f28a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x153876)) (leaf 0x19a31461845)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1c22844e821) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1a626c49883) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e62dc59833) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x12622c41803) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1da2c4568a5) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13a26c4a81d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x19222424809)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 51 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1626bd578)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d21c434867) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14227c4b88f) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be33c4784f)) (.fork (leaf 0x19a2444688b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x1f63cc718d3)) (.fork (leaf 0x15e29c4782f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2b7)) (leaf 0x1b232462889)) (.fork (leaf 0xea1cc32855) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee39c718a7)) (.fork (leaf 0x10f1a5) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16e2cc53837) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x176ee62a2)) (leaf 0x1a632c61883)) (.fork (leaf 0xe21bc3582f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1181e3)) (.fork (leaf 0x1c22844f891) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b635469893)) (.fork (leaf 0x340580a012223846010) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16a2cc51833) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3344684d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da394668ad)) (.fork (leaf 0x1762bc558a3) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23646a899)) (.fork (leaf 0x1b62ec4d893) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2ec5983b) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 50 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(start h 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 56 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14e8ec)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c64851)) (.fork (leaf 0x19e2bc4888f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622bc54831) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1dc39867) (leaf 0xb5563234))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1622a453889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13e2744d88b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x20238460881)) (.fork (leaf 0x1722dc5a839) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x15587a)) (leaf 0x19e324638c3)) (.fork (leaf 0x1e61d439853) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239462865)) (.fork (leaf 0x1c629c51883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ba3646a855)) (.fork (leaf 0x16a2744c895) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722d459835) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de3446784f)) (.fork (leaf 0x112a23) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023c4748d1)) (.fork (leaf 0x1622bc558a7) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1c23746d89d)) (.fork (leaf 0x1422744681d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f62ec5583b) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(conC h 8 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1616bb574)) (leaf 0x17a2d45689d)) (.fork (leaf 0xf21a433865) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba3546685d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de33c6384f)) (.fork (leaf 0x19626c45883) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63dc798b3)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x18c7112ae)) (leaf 0x1a232463889)) (.fork (leaf 0xf21d439855) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239c718a7)) (.fork (leaf 0x15a2a452825) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ae27c4c897) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1722dc53897) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1736df2a0)) (leaf 0x1a631461883)) (.fork (leaf 0xfa1b43284d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e639c718c3)) (.fork (leaf 0x14227c4e821) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ae35469893)) (.fork (leaf 0x1a224446889) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762d4598a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a23344684d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x101147) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15e2b45588b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x610a212422843084)) (.fork (leaf 0x3703e0600b916c2d04c038) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 50 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 62 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 55 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 92 [91, 90, 96, 76, 124, 28] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x168eca592)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1be35c6785f)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c66891)) (.fork (leaf 0x15e2444788b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ea1d42a835) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1b22844c889) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe619431823) (leaf 0x2023e470881)) (.fork (leaf 0x1822e45b8b5) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x154878)) (leaf 0x19a32462845)) (.fork (leaf 0x1021c43786d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da3a472865)) (.fork (leaf 0x16629451883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e636c69893)) (.fork (leaf 0x1aa2644a893) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3643c85d0b61682cc51032) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be344678c7)) (.fork (leaf 0x18624c41803) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f636c6585b)) (.fork (leaf 0x1422744a88d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x7a0d40e815)) (.fork (leaf 0x1f62ec5989b) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 52 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 121, 25] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x164ec2582)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xf21a432849) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14227c4781f) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x15a2744888d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1f63cc59873)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2bf)) (leaf 0x1d236464889)) (.fork (leaf 0xf21d432855) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b235c63897)) (.fork (leaf 0x13225c4a889) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x152874)) (leaf 0x19a324628c3)) (.fork (leaf 0x1de1bc35867) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da39471865)) (.fork (leaf 0x1822844e891) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1a625449883) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021fc3785f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2c4568ab) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba36c6585b)) (.fork (leaf 0x11219b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x18620c21803)) (.fork (leaf 0x17e2ec5989b) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 51 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(start h 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14f86e)) (leaf 0x2023045f8b9)) (.fork (leaf 0xe21b43582d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2023846c8d1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1a233c48851)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1822c4568a9) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1da3346584d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11b806))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1722a452889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1762744d893) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x87)) (.fork (leaf 0x1722dc54839) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x185703604)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da39462865)) (.fork (leaf 0x15a2a4528a3) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3646a895)) (.fork (leaf 0x1aa2744a815) (leaf 0x12789e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ea2e45a895) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de37c678cb)) (.fork (leaf 0x15226444809) (leaf 0xc758730c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ee3d479873)) (.fork (leaf 0x1622bc5382f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ba2f44e895) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 60 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cb43794315934e060c4d6431397862dbc3d043118e7e1d0c176430f84c2066c128430d831e0952185cb8b16822b6c5cf4301925e24a40dd42ff8a4624bc47042fb87620be625d848085ef12fc5bd8bc285db26dc17642f586e20d64178c319063606d2177c2d313220bb64dd81ba85d31c7c5e383b108be10da03fcbc3097601fc10342e7897612f43d342e581fa03fc0dc42df98561e2216ccb55168e121a16bc94b129e06da108cbc30422304c10642d5872626dc4d842d3978a26340c3899085a34244850422384463b5a166c2231da90b0e1118ed2857b088c76842bb84463b3a0eac1d51bcd0ae60ea8de4856b07546f142b383aa3782157c1d51bbd07b60f68dd8855b07b46ea42ab83da374a152c1ed1ba10a8e0f68dce83e707cc6da42a183e636ca14fc1f31b610a760f98dae853707cc6d642998016369214bc2131a9d0a361098d4c8503084c6a5427f8426352213cc1f51a8109d604e8d2a84e3027469441fb83f63462136c1fb1a2d07f60fe8d0a845307f468441ef99f608a40f78cec84d308a4674425b97761a52123cbbb0b01090e5de82cc847f2d1c2be8788847b1c9462e87228473116c5e342378e521a2c37842358caa195c5eb405180a206d207ac0f51781088e76580011d9900ae5e080f1005603da101c6f118a61bba0fccd211a4607de2bf8bc483e736a40e08daa83db372c6e6813d8d5a2f0c09e8bc683d736dc6068db883af37a43688dea83ab376c0e38ddc81bb36546c98c071ad102a66be80dd1afd002e0058d8f1afa35fc072800b03ea084c6c780a91a7e353c6b0800b042602746c780a91b2235d46bb8d691aba353411a8d3a81cb354c6028d54815335fc6be8d3117ee34ca005c2370152084c6a881f51a86080c69781fb1a3e03940eb81eb03da07cc0ea800b213e4274657400b801632f20eac1d5199507ce0fb8cd483db07cc67141eb83da33ca0ebc1d71a0503960fc8d108153084c0fa809d03f607f46b28d671aa635546a78d3f1a8234c46998d2b1a32342c07281ef03d633ac6768ce719b602a466c40e599f633d467b80e5044508de10981f5013a35e46bd8d69046635846a78d41046b34a46908bf11a4508ce6b48d5317fe3552114c22919ae06f466c422983d6336a111c6251781084e6a281c51a8d07d604e82031a590276109822303ea07bc0f58cfd19fe33dc6758ced19ce336c04e8cd8844707f4686421383f6346a101c20303fa07e4687420383f634720fecd050006341a0fdcd13037e34520fcc1d703ea34020ebc1ed03ae33c20f6c1f303da33820f9c1f703e6334a0fbc1f703f2427484d8cac83f3002c65d41f783aa33220fac1d703de33ba0ebc1ed03ae337a0f6c1f303da33420f9c1f303ea426c84c8caa83eb002c65c41f383aa331a0f7c1d703d633720ebc1ed03ae333a0f6c1ed03de426484b8ca883df002c65b41ed83aa33120f5c1d7199a07ac0f69095212632920f6c00b196507ae0ea8cc083af075c0f59097212a329a0f5c00b1969075e66181d5977a32fa005cbb9196100260048c510015074e0048c4f0015073e0048c4d001507360048c4b001507260048c3f0015001e0048c2f001500160028be7000d071e0028be5000d07160028be3000d000e0028be1000d00060008bdf000507060008bdd000506fe0008bdb000506f60008bd9000506ee5df8bbb17a506e65de8bb917a106de5dd8bbf179d06d65dc8bbd179906ce0058bab001106c65d2800a835b2e8c00541a99742002a0d2cb9d0015067e5cd800a83272e14005418b9482002a0c4c89b000d061e44b8006830b225400341839122001a0c0c88f000d05f6446800682f721440014179909e000a0bbc847001505d6421800a82df21040054169907e002a0b2c6c7000d057e362800682af1b0c00341518d82001a0a7c6bf000d053635e800682971ae400341498d6e001a0a3c6b5000d051633d8002828719dc00141418cea000a09fc673000504de3388002826b19bc00141318cda000a093c5b1000d047e2d78006823316b400341178b56001a089c5a9000d04462d380068217169400341078b46001a071c5a1000d03862cf800681bf159c00140d78aca000a06ac5630005034e2ae800281a3155400340cf8aa6001a066c551000d032e2a780068193152c00340c78a92001a058c545000d02b62a180068153141c001409d8a0a000a04cc0070a06001204bc0070a02001204ac00709fe0012049c00709fa0012048c00709f60012047c00709f20012046c00309e20002045c00309de0002044c00309da0002043c00309d60002042c00309d20002041c00309ce000203dc4e1001101e6269800880ef13340044075898e0022038c2d5000901be169800480d70b440024069854a0002032c2a300010186150800080bf0a7c000405d852e002202dc151000901660a7800480af052c002405582920012029c1450009014608c8000809f0264002404981260012023c05d0009011602d800480830164002403b80ae001201bc055000900ae0298004805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x15e407441f1965a321459940e98ae60cac43581b70cfe06ea040c02901022f241928bc68103009c0128029005e00d401d80e7065a0da423881f1178620d423e80290076009c012802f006a06f400180e708e20da419681f1178620d404080e9102a0e5c1268bcb033a0daa074c027004a00a40178035007600cc01880e7065a03a4040836908e207c45e18835000606f423a82ef004e0094014802f006a00ec019803101ce0cb41b4847103e22f0c41a8003037a11ca177c37706d218245e18357063a2f14237837f01ae1eac3d3869f16f62f1c177839f0936066c243447d9782166c29f8a2d07d90e561ca8bc888f702042cd8bc088f33d847bb446ba0be12b4830436b88d60daa1bbcbc3106a18242e0846f178907c65fa81f117820ddc12644779fae07247ec44759796009c0128029005e00d401d80330062039c1968bc117ea06f4001829108e5118e835846288e70da43048bc301022f14237837f01ae2dbc3d34471804e0094014802f006a00ec019803101ce0cb41b48003037a0f045e0808117ea2f141b488030c1216fc417846f17920c945e3446f97860d341bf832b036e1a9409a87aa88db1eac5e1446b97860c4c5b78a1f191a1e9c1ab814b12d626ac1768bc486d70dac233c96112d60d5a1fbc3f720e9118e1fb907288c32e445d34457873e0d02227c831105620ec1a38bc288971224612848088530fb421486fb0e1a1bb221fc24f1846092a219c17d0302236a215c3e507f620c441d8bc3031e092a214c5e50be218fa1fec39d08590536376814d0dd50e3e08b838e878b055c0a786e8871f0e3c0dd434397860f143b1831281cf039c075859b146600a40138343107614fc1f643fb946e14fc1f64343946603ac2cd83e5049e308c125415f8b6a15a20a8c15f02a21ba219aca1513fe0d6218fc34507820e5c1b640e7806200cc01a8029004e000c5e0808101ce0c7c19a8bc9065f2f2c1a2832f0336092a197cbcb072a200c366834d0dda05345178bcb074a0fe41a1832f10fa06ec2bc8bc4871f0d0c0c488da866b0c7c5e080e701022f2401a8033004e00bc5e58031068a00a41ca8003037a2f1c1d883fb145e200c36683350c12181c1a686ed0b7e05341a5832f10fa220c1c781b7026a0d045e188230f550fee0cd824a86832f2c25d833a865f2f2c4d789a9063a0bdc2408c2509110c7e0188029004e00d45e0808101ce00cc18f8bc907fa10a41258c23049d0c7e5e48bc10102039c0148027085628bc0188033005e00d4014800310061b341978bc7064a0d34376814d07fa182430387e906960d041ce842d07f60c7a215c24b1846093a214ca2f178e0c941fc800310061b341a686ed029a0d0c1a0887d037615e45e2433987ee3a6c74b8ead1d563aec75c8ec91d8e088c1668ee71dca3bd47798f031e023c3c7498f0d1e423aa478e8e8f1e6a3adc7988ea51e963b147a38eb505863d8c7618ee31eee0af47788f8b1dbe3bfc7d08eef1e163ed477e8f191f8e3c247968fd51e2a3d0c7f18f291ebe3fcc79f8f7320063d6c7c390151ede3e748128f831f6240c47cc8fc5207a3eb47e990471f863f848288fd11fe23f7c7ff8fef20223fec810900d205a407481d902b208a40e4827904320ba4134832905906710d0e08b834288471ca433f86f288431cac3978bd6883b073420e441fa032105480d441d88761034229847288372bc4216440b924a317449143fd941a2f121fdc8f111fa237a1fcc8dd1926236a1fbd06f039e41c21ecc71d0dbe1c6a1b5cbc316de0dac4d6831507b10fb61f68bc0878b2f0c1cc8b6f07890fd60a381490dd10fce352839887cb2f0429f83e487e31dac3b481b6873325a41cc43ef925a2b4446f43ed8c7231a431d43e5978220ac2dc863887b30f3c18987a702960f5e09381ba879f1d943b181b6867341b48318338878f40d456e9036878b1e844d387650ec60f0e44181b68783200c2dc8608877f17043044131826a04c43d543bd91060eee35281b68773287c4d74335945e200c304838d06690d1e0d3824a866b0cd409886cd0b7e0d1c376437982621baa196c36906f2200c196439992ce06da197ca2f006200d4014838d065e0c945e3432f837a003440186cd065e0cd43768131068f1bf437d8347036d0e5e40a819b04990e5656e83a5085d0e3e08c814f03750e0e38d8c790e390dfe303834d0232053c180837e870324ac4968bd686ff06ec43588da86fb228c43188dd15ba21741d5842e86f3093c07a8377902a0db63048c690c0d0dae44189a686d328544ff835a861b20541864363823e06ea1a8c34d0d061a2c0db81bb1152217c46e434d8dd631e4374433186622f0a1a5c11f060206ec0c388da86932d7c5b38bd6868f228c441891a864b2b741928c47085d0cee5e5819506750d165068bc48687061c0dd4341935e326c4d4421f9cea087c73b433f923a324c48d432790060c9a192cadd06490cf61778bc4867712642434339a0ea41ac83e9073210e41ec8479085211a0b4219bc96f0eca17042b443358dd61bdc37443338ebe2f2a040c0810b3a2f0a12ac28b04a90cc63af8312865f25a42df876b0ad10cb619380f506b616e450a86088657228c194c86311b90c9e4ff85c70c110c961ce8432864706ec180887d12450c861ed83e300ae10440dc431f88ba117c38d43178a46) (ReplayFast.packedGroup 6 0x106a069c02500822f1c0138029179200ec04080450a7e035c5e1883101a61ca434f871d08ba0fea069c02700822f1c014803300620c941b48035000606f406980e91789034e06b8bc3005200bc0138025000600d40198041007602040228bc7064a034c4018815049a1d9c1b48bc9037a003407d83fd0a7e20c422e83d90d4a06dc1958bc481f716d42c98569066e25c41ab40d386d2034c1b640f99c4a38ea06fce75043a39da06bc02f006a009c012803b01020104022803306d200a4018847106da000c0de8bc7064a03a45e240d590c6264a069c38f08ce16645b78a2d135901de43581ba808b03e45e04041810200c4019802f007600d40018029004a009c0de804117960e541a282ef069a011419883f5078a0534345868f0d9a10fc5e4849903360e94243848305ee01dc18f844f03ee076c0f38bc30b321e8a03bcbcb05ee066c1e283f5012a2f041bf8291178611bc3d180d5036e1db43b8877509e613dc2c185df00ee07dc195824680ef18241a985da808b0bcc0228bcb072a0d1418f838f089e28cc5e182ef069a16640a880d3178e01dc5e5831f01de0cbc5e4407788521eac3d0811316f606ec21989af09320e7c18e8488808b0bcc5e582ef068a2f0407d8bcb072a0d34022839501d22f12022cbcb072a2f0c30381870c1220d403d8045178e28bc19a811301c604c40db80d701be1eac17389af027a0e24445827b179201dc1d88441085d0cd65e5839507f206ec4358bc482a30e3c1fc8a2f10be054407081ba80ef2f2c5e483b106ee100c2298bd500ee066c243413182622f0a0c3c3f9008a28bc0c342f397960e541a2837f063e03a45e242d597920ec422d8376826b26545e240d381a604d40db4275874a0cea0c3c85f06d605420bcc9b118ce26ba0a8c88302f226ba022c38f0696181a020c18705e62f0c01880350052009c02088310b3209d2020c1bd05e62f0c0138029006a00c40c3803b004a02045e080fb106a09d42cb8bc7064a0cc40db8883037a0bcc5e181870d3e2dbc0138029006a00c4019803b004a02045e080fb106a09d45e3832502a22f24020807b0e52011400d83350ebe1d9c3c583cf049a1b2413d82630d1e1a3420e8389073a2f5420784a107ba219c1fc82d4866b06f41798bc3030e1a7c5b78027005200d40188033007600940408bc101f620d413a8597178e0c9439480110f52053c37786cb036e0e645e482d506fa2f12198c7290d9619fc37742d5941a2f120a8cbc302a2059440188150f521d9c126427597862dbc34f87a10f460cc43b3814f049a20541a68325178d061e1798187037a000c13a42798d4a1e8213aca33178620c42cc8342830f00a40c38325178d061e186847705e62f0c5b790691ef6397c0208e1f006237dc0148de90076364c14c81f3004e354c0128cf503de07f40fd827504f20a5c6b0802f1ad235d40fc8d271a7a0a346ae8d711b1a36841508dc903da07546fa8e07006a339c1348cf9045209b46928d39050235646b68d891b3a0a7c6e382ad057237cc7018e1d1c6202046988d3504fe355c6b58d851b320a746e182ab056a37c46ff8e191c5a39246bf8d811b2e0a6c6df82a5056637bc6fd8e151c52391472e8e71037a000c01984731c16383c7128e411cb239b47448bc101f620d4758807b211241dc1e38f11008a3ce400e8ef71e0a003c5e48a2f1f962f1c1a185910b2e06ec180887d1dd60e34792840b114a228c7d29029079e06dc1c48e370d961a9471d87a91caa39a47428379047a200c406880f102a204c3728e8b1d7e392c74f90830cfa09ec7279009076e29347328fe5083610b42178ff51d0241042298441083e11ac5ea82311cea39ec19a830d08ee3bac7e590691ef60d3c4b58fb913620b540c389c71ece3b6c2154335866a3eec1fc818710de21ac7c8833886f32f0c41a8a2f0686164418081bb10fa2f245e3838d0816228c2cb81b7071201ec1a686850d0e0e7420e842f088209ec5ea840f09420f7443783f90689044e08c81130c0d0ce676c8f6706710d0e5e1847507e60d0a09fc13f06f111d65e18b6f062a26b44d381bb1106049c1e787a688e72f0414580fa88df2f0c1fa83c50f510fee1fd8bc888573e3c19c43fb885a310c21843979792116c1fe4377885a2f22186d049039a412a179c027005200c42388081007600d4012830d00060dfc1798377064a2f1a1bbc6cd029a2f1c5e4846f15e20ff2179c2f3064a2f1a179cbc90a7e2f1c179872907ea0e7421f841b05060a2438e42f3978e2f2421582f315e20ff2179ca33178e2f2429f82f2861b00a40138377072e20541e0830c872f009c012803b01020dfc0188035000600a45e38bc908e60a14141828907f6163c1cb839d08350e5e1928a330a7e0e5c17944738052009c1bb843e88e3200c40a83c1061910ae51980e1085603bc21f446f8a7e28cc41585b905e6038408886448783309c12643978e520fd438e42f3873a06ec43e833f05e610b21bfcbc1050a03ea1bbc02f006a0ddc1e08a0d17890dde01d8027004a02045e0828501f50c961928bc886d7038c0dd432d81f62f02177c803072d039e0dd886b1329020604080310052009c01a80e70066000c0de82ef17920c945e342ef86d203a45e240f5906220d407a40e987f215e42b9832b10d603a40dd81b70e521b2c37740e987f2))) (q (ReplayFast.packedGroup 6 0xa9415584671ddd0aae2398efc854b3c14784422384460a9424e8eba854b001c764429d859a0a7424e8eb8853b001c763427f858609fc24e8eb684ff001c762426d857a09b424e8eb484db001c761426984d20ad40528dc1055509a60eb8df0845308a415982a5053a36f2114c1d71bdd07e613f844703f209b4114826908e914b681f845f208114ae52686890eaa13a2144c499095a0a22218c4bb178d014e0298bc280a32f24218843702e60142294c25f0256077a1c9c1bf0ade15a2031c1bf00ce018a123c5290726091a294c9db06b9046e0e083a30246046a215c72d08550f160df83c4878f06f41e342a780020ac41d082a6810316fc0404461837e057a19bc1bf066d0026004846085f70bec5e5442d885a2f22289c60b18c21842288c24d18320942287c83900122bbc51a8ba6890f121c5e5409b838a026a286c487179512062408bca891312245e543ff87fe2f1a285c7a9178514263d28bc28a0f1e9c5e145058f462f0a281c00110b907360e68afa8a03001445044d783a6135a27fc1c50b6513f64c98bc489f7263c5e244f980020a9a27bc991178913d6001855689e7072452144f18382046a1cdc1c9073513be0e386c889db06fc031402d837a00b2200c401178d10262048bc6880f101c5e34405880a2f1a0a9c1c702a510d621a8bc8885f10bc5e444eb88622f22274c1c10cf9082e1058bc2841b08345e1420984122f0a107c20f1785139e21b8bc889cb074c5cf44e3965a2f2a270cb311795137e0048ba689bb2ca45e544db96662f2a26ccb2f179513565958bca81e703cc5e040f181e22f02241c4831795134e31f8bc0899f06fc2b444cd8c862f02265c639178112be3208bc0853f18ec5e042818c7a2f020fec00909c503963978ad10ddd029614f80a51b3a03746c98d951b3e193c5e08d7f1b0635b40fe8d53017a3552052c4af050235fc6be80e5050235f425780a503fa35bc6ab827f088e07e4136822908ea09a46728be919cd03966b48d6d01ca07f2052cd53014a3552264c18f050a095a014cf8f00523e42263c0b9016a06d21bac37513f20d6a262ce1f0e6238821d4c3a9036903de07b8bc0897f06f4453853d0a2512f64e889d717ad12e621a8bc888eb11d467c42818502361a01ac03520c912ce01a9062895f0a046c441f983f23492223c4471a6912ae5e28873141e26320f0c1dd181e0782254c87313290bf679c82fd1e75129e73a87b71ced128e5e4844508be0e7421a44a19f1e26f47c8449f905614cc392449d9d6207d4757449b9d063a1473a8e771cd230b473044979e7224c479d448f8f422f0a242c35717fa0d7a22fc45f178d11fe09d840688fb0bc4245444b97920ed4214c45d0859100e491888b08090be6180842903750a664dc89b517ad0a464a68951051b0be45e54289965e25345e2427197860854107423382c2097c12942139786166418941f585120a445e18837178107ce2258bca83db058412641eb825a05420eac3a508860f6a06dc403178d02a60de8512813b255c4a981b6801707ac23e81d503da07ec6e481f3051a09c4005809d03ea084c6d28d931b4e354c11980a91aaa36542f08d22815334a46a080a91aaa354c6ca8d931a6234cc06d8615178102a66a78d3b1a9a358c6ba80a91b1509c61388d5d053203746b8428d853203741468d751b1a002c6d3447d83ae37d20f5ce091c0e11f40f58df688fb07ec6e282ad05720a860eb8df283f70a8423e82811b1a07ec1468d7688fb368c1408d871afa35fc6d08d951812364a140c1fb1ae635c411981fd83de35620fdc1ef04e2357a0f7c28108fa11fc0fd81fd08ea07ba23fc1f91a4d11f62238d3688eb33d42a08cf6800f3af40038ebe88e73bdc0028ef888e311c45e08fc907263f2a238cfc914663f2a237d035026240da01ac03520c2126c82f4035806a2f2a235d08103a6420a14bd0890012422a146c2711ac60a5c22381f51a7d09c6146846b03f209c2235c4471a75119e774888b1dd5081e1038bc2889f39d41188e76888f34c423d8d328867364c6ca86630cba06ea132ce9f04ca3a82215c51f0de510a643588e4882f237c472852302fa06ea1feca0b140a2f5a1fac49b15fe12221ecc93307b10fce2bb878887b324e40dd43c78b6e146428943c592b615cc2b443b78b6a16dc0db438fa032105c80d437f8e3e052406881ba86fb2f141b68c9913250de65e0810b023e18ea1b6c98b1789052638d81490e3d0dae41886a50e350d4e5e58b2919322cc21a7cbc908b610da1a5c48517950d0e5e0863d03b60cee32481ba867302ec1c6835a866b02ec1ad4331887a11245ea41a3834605c4142824a865f028c5e04325888a0e9c1ed431f8822104c0dc42f3814e02ac0da424794662f02110cbc51322322c4c941db978218f40718638831726345e24053840e08340298187843206e20bbc17703162f5a0a8c1db17de077a098c4471791044e2178bc881f70eac21740e98376001417240d79cea088473b40d38cca199c5eb40818ae61822020c7450e862f5a01dc8a9036d00d682f906116922f12019c7bd0f722f5a018c3010376217c471402f8e4631643904029939a271c0dd40278f822f5a012c031006600bc01d8035000600a40128027037a0204020804501a62f2c1ca831f06d203a45e240d380522f1c5e480d3073a) (q (ReplayFast.packedGroup 6 0x3c747988f471eba3dcc7c38f9d1f620b0c7f88fff0d6d1aae3398bc316de1ad43608bc316de41a472f8e0b17921acc24b8f111e4a3dec7f28e371f4a3d4474586ab0c621ae434f85971c96002c2858265033615640a787bf02ae414c2718db91cea08f4150855d1c5a088c5e28f651c8612843588e570ac639b42b58e8308f23a5c2b7829d0b060acc78e8f311e8e3d747b98f871f3a3ec41618ff10b0e1af429e86dd0d7d1b062428a2f0cea2f1235fc41b0e391af65e4852d205216cc7fa8fff0d6d1ad60c78bc90ce62f0c5b7816b015e1af435a8bc1051610fa35ecbc30d5a2f04145843e8d773d9c7b746b99c3e1cdc71046b7978e402420f858b2022408433446b5978616645168315135a0f5c28346b39f7216d47dd46b19db221d476d440f8b2226b40938506881b103c20646af8b6a189a33fc67f09d11aae35583128d5b2dbc2cc82130d57052c28346a983760be443586a798ae238a351c53f17811a861bc84f68d3b1ca4392871d0da2106a34cc16f034a2f5a34bc4e9036d1a560dd82ed10fa26ca348cf871f391a3e145868982d6092a343c5b5082d19f622d84e685970b2c27c467b819202b414f46758cea19e617689ac868f0a141a34677860206ec43e89248ceb319c2c8863a8ce72f2c0cd8499090519c656b82fe8cdf31bc376466da0224082335c38d090919a62cf847707ee153415684630aa510362068bd4818f031c067829e8ccf1ecc0dd4665850a2f0232bc6cb0d9e06da321ce531cd1177e2ef8bc8882f24bc0478091081614dc48f8af109ce2b7420b464191be321c470463f8aea133a31ecbc908ba18621b1cbc10b3226b418a836309a518e65e08a2d0c7118ee17681bb10fa26c231ccbc10b3214fc26546378ae2133a31ac24b182a094228bc517015118c65e1869f0f62142a314c4cd18ca0a02065c8dd01962392313cbc5067a0bb42bd80e68c4b1484324860e8c470bb40dd886b09f9187e5e4816102272f2422281128c3b2f144398b530315186e50685250afa203c3044619979205ac1bb4617887612345ea425d84ba09dc12846059006181230ac93d12762f5a255cbc516a612aa106c20b18220832308c7ff0c0b1b343fd460188be116c48d45b186021ef42d845ff8b1a191c32245fb8a3602a22fcc6d90dae06da2f9c15d036917c6571872f0e3d17be14182568bdb246c48f818106fd17a636a86d3036d179628e80a887430e8c1d081b48bc715e4323860c8bc3110c2efc42f1836139a1d4c3a7075117764128bc28bb700e40b6802c8b6b283c5e245b3949629340db45b187021ee418045af949616b644185028b573d947b745a9978a27e40c5430b88862f241ce834e83a727f40e9881106150af67f58fbf0579169e7ca8fa88b4b3dac7c245a39ed63dfa2d0cf3f1ea9001e0038f288aab3c5479444739e2a3cba15dc2bb08e5152e73d8e8e8a9339ec74a454788de39922a2ce4f1cc9119e7278e6a855f0abc71d42a59bf638520ebc1d71c1d09b66fd8e0e800f119c13682a5000e3b82233c4671e2d09b62a1826d0a963a9a2a1c5310a923a42298c4d10a8e39f2268c46f0a8a399a237c46f0a863942237c2af0a6238f2157c2a3055e389a151c1d7054638420ebc29b03ae37f20afc9690ae206fc3ac859502bd11ae40881d314162b6c5a88b9e861b20f434c42c189a20b020f7c1ef0aa908a60f78d83045211bc6cd429b83de0a6c2358d84806b0c3401a449d893a00d22a7c30d0a9d167e24e854e8b3b4054813459ba02e40922c5d0152049161e7f990048b0b3fcc80145839f6a0b322c0cf8b1f4515fe7c68fa08adf3e2c7d0456d9ec23de22b5cf351e9515a679b8f4a8acf3cd47a645659e6e3d322b1c2b51e41088e74d82228ac33a74111455f9ce63a1a2aece711d0d156e7398e888ab3391c72d426984d238ca2abc2691c61002e718800b1c3515566c1829a83df15540f78d5a8aab355c6b74297a0f20a5a2a9d077052d0ae683c907c855b41dc83e40a5814a3862150c0a51c2d09a6052800b1c3907ee1348dfe814b154c15082b9055a02940fd8dc68aa709a4702455184d2380214bd07b052d0fde83683f6806b417401a454fa0b600d2259d0590965153682b84b2861b40cc186449da0620c3223ad02f08e911de8168474888f40ac22342cd9f8e0b32161cfc5058511c67e1847708e23f4223bc4771fbd0ad677382b485673b9415942ab9dc60aaa239cedf0549119e003849d08e63b742338eec88e711cc77d449d9e0a3c1a111cead04450a76755829c84ff3aa413f42bb9d4a09b2003c54b0576001c751849d1d65001e0038ec08a973a342a4ce790a8f398c2a2ce4d0a8738e4298ce23055f3834151c1d71bf10a6e6cc822883af11bc0eb82af054636ec6cb829a83af075c6f6446f9b0211ae6ab8d6a83f3339c0fc42d199ca07e214bc2d1052e11ac8434297852e423a168c2d108de11ac842446f852e4232186c30d208e11bc81e430d861a414223ac475208a11bc81d4475861a413a223c447208611bc81c4447861a4132166c2cd08e23f52166c4771fc50b0e16184711fa50b0e23b8fe0857b0af42388fce857b11dc7ee42b5856a0af42338ef4857b11cc78142b59e0a3c3a159c2b3056a119c77942b588e63c02159cf051e190aae15582b308ce3bc2159c4731dfd0aae7828f0a854b) (ReplayFast.packedGroup 6 0x15e40dd45d9978e11741ff45d78bb2175c0db41818302102a2d4c1f70b511ed623d89a68f5f2dbc59a47ab8ae621a40db47a9904a123a107c8010afa182206acbc513f20352105cbc3041e2fd4105475784de0762383c1f50a150c9e29283268dab125c7a140cb91ca032c0c481ba8cd302bc353433b90421c1a140c647067501560ec805503b904be29f8280823b047409784f08b07126438645518b9a1b5429d85e48a632f145a3871689f72f1438984fa85a30b44334449d85a21272296c7570b050af629687570579111e168844688e31d5c23845278a4e154215dc6b105750aae35882aa83f3149c0fc85311d290ace35882b28ac71ac42b142a18a4e0a820fdc52703f5029629380a4800f07e429386b1000d151e29381f90a8d134629381f909a1075e0fc852703ad150e29381f90a851e9e0fc85270a623a3a157c52703f20aba151c52703f20a8a14dc52703f20a6a06ec52703f20372237c52703f211bc735455984d215622cfc2d10b3d00d616880348a9f0b442a7447585a211d223bc2d108ed161e29685868b0b14b42c242c38eae0b0a166c7571f6e0b323d2c52d1fdd1e8e2968ff08f4316fc2e181b68f3721d45e24295898211641c8829503f91e6609c84f08f2304ec107478b873a2f1a3c4cbc5036e1dfc431818a8f0f05c40b981b48f0b037c74147839782024c29983428ef310ac28f872d0ef11e0627d8c8709ed1dfe4ac895b036d03de5e080a301ed1dee379877998e21bb238ac9fb0e291dde5e5875f16de13723bac5911355144613085108c9f36543278d928ee7354c2de8d548ee305ac14182528edf203c3754737a0321cdc80d476d850a02841284767889a0584275c42f188e13aa3b0ca1f13e901ce039818a85fb0bf47968f111e311d461fb854d08c61d4239fc499033605422abc8a3114e06da134c5270aae1d84705818d0e7e09a23b0c2a104d106360c68df68a5b2f247f283ab1fcd149e6db812d1b710b462968bc883f307e429382d08d631ac45e247579f7628547dc4751a0fe0a5a39fc1fb0149188e3118bc48873058422d84388b9f173c29c85e48e7b116c1ff4737959a2b2c0dd471d8b96173c0db4181831206044d844d389a602c426546258c9214843128c5f0c151c66325864d17ad1c5e5e288750e2b15f40c5471398c204d2388c189030a13ea37fcbc1037614d41a144618b261182373c16b051610fa372cad70d260d32357c8df030a2372354c2c909f1194e5e0859907d9052e0a5871c891b123424546518ca619445eb46a18e021a82353c26702c2093a344cbc902c219ce222842e881b1ca434f872487a71ca411cc69f0479031e18086a8801702bc005835680f71a9c472406388be247a005c261015e01ec1ac8bc506e60e2c1c38bc90016031c12e8673049a09440b88173081a2d1c03184ad036a2f2411c84e708762f5410d81df07a613e41648bc6881b2f24057800b049a1b44128807b06b216d41c68bc106e60e2c1c380c702320974339840d17920934368825102320974344440d881a1abc19e807303c2079c373440d881a2f22343c92f029d103639685330e4a1c7c09e845f178e139c206843b0dca12d45ea407b815e002c063825d145e19cc1ac837106ce0dcc34385b504c22f145e48119145e093412886d100f60a145e0853f0be21a2419182ed0e221c04083858f167e26b427f86530dfd1c46191870106791c3625d848a83cb1ca4345823718ae1bca031c4ad00c6019c0f281dc8dff19441a44689978e10341428bc10a7e2f2437f868915e212d435584e68d131bfc34e8af10d111aae21d8bd48d1304f4203411985061a22063ca2f179202bc3398bc302320d641c6837117822f142cc86ab178e031c22d814f09cd0466339800b023202bc1ac8bc316de28bc05783710d0e2f1433a869f0e52098411e86d10499046605782610a21041e0838119053d1c2e39481ba8e0f1cac38f470596de16644d34703a042408c20f900720191c0608880e1053d08a6806901c83df39d43df8e7681bb07bc06e82288dff052429f8bc1050a2f0c5b786c88dfb0c0432046fb9e323cb237cc68b101e08fa37bd019159a406a0c6ce1f031a3882207c40f17851b9e5e385b506e60d9c19e807303c210340f186e5978e036c61b84068dc726ec2c789ac8dc33fec80646df8f8606ea15fcbc510ea2ee415f422580da08940f046ab945e0e343558bc08dbb0ab42a946db9c96394a364cbc30d3e142c0ab87228d8f04ac0ec46c58932122a361ce750f8639da360c12b07c11afe283814b091d045e09a811703151af643185028d7309ec147840c8017002c35c818f015e0d641b88bc517862f242428a2f071a2f042cc8bc7018e116c0a784e68d73002c5e28673090a28bc1c68bc1031e1aaa35bc90f15c61ace14c89b08d572f0c3568b6f0b3219e2005c0af00160dc41ac400b80161acc35546b5832e06640da409b80fa026a359c0af145e0d5a355c0af0d0e0d62132c91f191a24820a7c52315ba1902005c18f0d6a382c3398fe51ea22f0c5b786ab0d822f0c5b790691cbe2f2429690290d66125c7888f251ef638dc7d28e8b0c621ae434f8e4b0016142c132819b0ab2053c3df90531b7239d4150855d1c5a088c5e28f651c8612845a186b11cae3fd42b18e6d0ad63a0c23c8e970ade0a742c182b30b0a)))) (q (q (ReplayFast.packedGroup 6 0x1ee480848ad915a22bc0db4947850a02cc12845f382c617ca4a2c54b0575250e2e288af0f8925061d48787085d24fe14280bb0c6924f61d284990d8124ee1c680a306b51f360db87cd0a0524e618e83568ee702ec08c42a3817a2f046be864f05450a6e14d80bd9aa635543b980bd1781230e72a8e69118524d63d28f3086db2f14506857d06d91b0622286c085370a6c06e864f1afd24ce1d484e692632f141ad8357141e25ac09a492797920e9430f48ab978a27e409a45cf9156173a492c16b0bdd1eae5e284fb0f560882459c8b3116e18221c3c38706ce0d6a491c16302ba0bc248cc25f033607b2086c10d060e0e6a1b7c36506dd243e2a08044921b09fc73f8e9292171fbc7fd471592161372358c715178904e65e2857d1219046e09c811a84ff1ac413f42bb8d620aea14ec6b105391586358856084471ac411140078d62001a486cbc5168e062a485cc8109b51f0e2dd87c2920b16ec4ff89f480c7116c03148fd817616f431c48f3944e17b2295c6a50a5523be09885250d5d23b650685250c1123ae5e58b47129a138a232c46507f523962dc88010ff52386094841307c11b6e741849b094e1b6a383c24f07821c1a46dc003063d23665e5875f17262da426c42f986020be4291864087570eac5e4481f8a6e207a46ac77117f60462464c87d136e05e2463c53f10560522462cf39127e3cea461c0df1cfd18e631c88311781125624a84d69183005c00882f0917326ec07089ac91632f2433e8c1705a922860fa87ce8de31bcc62b86f0913f024c04b86228dc71b8c31d489d8ffa20145eb489b8a6e1cb438f437f91d60dfa3dbc7b71789226603680d88b0b161413648978fca181c2ea8896899716542654897902a09423dbc7b70679026e036809a90bf2f144db885e8e7b1cf45e3488d810a022436586850d4a22323f3c07d0fcd085610d821517a91d665e182170266082a3aac7550eb206da44ac68b0f621ca4277489383ea208c187437b870a0dea307c6650c69178e3078c530bc51ac675088151d3d029635880a51122384a052c0a51c59224670f8e21183e382a3ded0190f7a406a447c5c30bf522362d9869690f320c443c488984be02ec0b084c8910f03340dd47818f020dda442c191076a1e623e8c5990fa117760fa8257087e063c2ee42c5858a13e2440c8ab0a2d19f61d8867c84eb09d45e545c98b9217340db44cf8ae6133a43fc9a7192e26a243dca2f145a0d5c43cc0bb178121d60b5825690e302bc13383c08d4707d414286a30e3d0f061e0824e90df097c35a824c8bdf063c2f7486d8b721fea433c4a11f312186394868d0de1217e43884fa86df0dbc5ea485d84c202bc126460f8af2191c307485b87660ed43c14653978228b4329485981761b9a42bce75045639da2afc24d1802094a2adc55f0ab639d473b8e6d1cc230b472f460b93f225544fa41118c16044430447a384c2066c12b46179796135464184da8b0f2e5c1264585978235f43b980dc80f301e430b452d8a5a161a166c2cd0b0d0aae166858484ff09fc15542a1854238b2358c0a51c5d161e3d1858688e31e8c80042b588e23e547d742b385661ac415a8f22905f0acc78f47a585663c72238c4710f490b0e7d982c28f0702fc417478188be2f222dec0bd0b7a2f02261cb7b09862f0a2eac0bd0baa2f022e9c0bd0ba62f023b3c2610d6a0942389c261015e05ac2f743af929a0eba2e7c6cf0b9d1c4604887828d5b2f24578878b09cd17863b38bc88b5f1ab45e1453992ce16ba25fc5e1179110de22f843688ff2f1c25d847e878f14e41e344198a3a12fa1c7d01920360e3c20c41898f022f120c2c185178a0624389871086170c2c5e447ed833a1b443f6824a854b149c15243378ae6165c19b481b90362f0a079cbc1008a30040794855968e1362429cb6f09b121461d983b50369213e29088e2909b2d0c5e5484b8b66138a424c5c7108f208c3af8604908b0ec45e3484397922106221842e907f0ecc354483d9f620b0a41dc53f0e3520e6131825917a920de41185ec906b25345b789ac905f03040da4829929a2f2a40fc72d0e41206e1428210902f033405887248cff1a6c33f47af833607721d7cb47075d077613081dc875f1d343d743ad875a0ebc0da40b7871a0d82059c0b3016e06d2408c52d0b09202e2508bc4901322b4457875a8fe33e643f7c7a51f5a11c2106c02100322f0c0c3807d04191f9e010801917860a1402947e58c1a314c307470b8e5a1c2a3adc75d0eb606da04dc021003e00640c3809a821336546c981090c9e2f023f1cb4f09c91f8620f8bc68b4f3ce461c8f3a857b169c15e403b915600ea3e1ca2713f627d2284cbc30b221f0c283c50718e6142231bc74b0b2e18da3efc5c10ae21d2c3e3404983b201240ef47d79786397c2538e691cfd1dbe292876e8e2b2d1c38a47d58e2a2f1204dc2e50135061e10b818680df0ffc03784068e471ca434f87228fa72f2c25d8195090d1f465e184d30d7e0d8a3e7cbc30b2e1d9418947cd92be258c0db47c792c6165c267403982e6003401c87c68d571104355449b9d0a126c72f8e688f93094c5fd824a8f8f06d4179802c8f8b14f4367851901511f060f786c30375106620c8bd4897f1b3c25f43c78d9e0f1a1ebc6bf0a0e0f5c4d547bd882a2f1a1bdc37b17a91ee63d18ffe8f6f) (q (ReplayFast.packedGroup 6 0x21c251ac82f1e6128ce29b89208faf2f0c34f87b10fad19de18086770a6e099234bc5f90d2d11b6633846c92331a7c28545798af228ca069cd9501a6364a090c15d0241154e0b08919180228d2156c2ad0aa5291e2b9818a948b240438d47d788da319c31847358fae1d42399c7330e6a2f5a107ca0d0a36083a3bacc8d0ee9290e2bd859109fd29066248482947f03741364a3d9e6228ee7a3894094733dec2d1498d85e20a324c5cffd201a408c23b8035055a26342a941f9896207e21ecc3d9131523963a388e48ca72f0429f88310ca526364fe8447083e4072233cf11131909f67258e5308ce09f24c7cf891f3913ce1fe84f2931b11cc24b890e88c7407423147d3873e12643e941ab9c9613444a28975057501fe0d5807e9317198427944fd98c613f2183c4b10922121a181c215060e0c0a029c02100fa014a03fcbc3052601fa4b6c095011e1eda3aec5bf0eb9113e73a8e77089e25b22dbc5330e3d14ee45385b70a7522360cd885c8ac302343b1888c80730044007803885671584159422384460aca2b1c5610ac50fde111856285730fdc15c42ad87ee0ab22b6c98b0ad926064c58f749283262c7b942a18542263a052c0a5131d0a7674c829c922b38ac4c646b795de245435b42e982620ba2477c9411791174e2e98980845708ac5e245db8bb62f122d6c94b0b59227e04c889e8cfb19f45e446a3888623ba232c46517910a0e14186a28e27063c38949738756295230ec61d178919fe365867e8aa3229c2a842439116090a12dc12d04b512ce25989728a5f27e43b045178a5e145a3d4cbc30b321ea2508c49909051f8e7ce8f7b1f0d1e9e50887e285771e9c15d4425884a40623fdc8230e8e1fea461ce7f0a9112ce25988c2946f29fc53e84fa86070c0c0c347119ef63e0a13fcbc101261c4205ec0bd04fd28d612f819b04a513360c7893e86872f0414084cd06851b1e24c86c6946726ec27e4a3181f2119a36ec477088e1b72213ca6b084d28a60d3893e93233d144c844b3943239fa087cd95021e364a231c035088e0fdc25982b908c60a5a512c4ad0315287629b84f491c721ac49488e2899f133c0db4a19894e39822a5c54b0575265623890108a9728042a546099e723cec46289948193032430446d58daa264250bcf2d121d284e13d86b504ad09f64b980df1cfd09c65e1827d04e1282674b829c82b738a44c6411b82b6046a487cf431321162623d890e872716241c9430386060852104cc2104111096212901a940b03e472a4a03905620ea500c0f90a8927f6259846293ef3c6c79647ef8fde3c647cc8f2d1f0626a67a189911edd08ae5a189a8800b08ac00287c092e739544b944518f72415422849739cbe1f5c734897293d73e0c3f847519d2609fa336c0f91caa39a2228d011204211dc3a843ad893204ac22883ad07b5150e2a182ba85a3162c3dc866d05a1109e5368134884b109421381b893cb208c1e945db90e62d0c08b409f8e521a34377404d809a027c2ed449584e60e1424a44c98142098426448818a5e22023a5cb51169a2f5a1b9c37309ad07e6248850c830715540fc417d830605f409a47498e921d2c0db49df945e0dd24eec9bb03110176125805d0499276e09284f093b30a1405d824a8c2b3ce430a8f3a93af147c324851289d31a9427446e3945a1b8a4eac0bb0d1d274e394868b0de5271e14085128eeb26ec3ba475d8eba271a4e8c0bb068d26be396851f0dd9183670589ae8193032430649cf833a1d7c12f824c939b0e241b2835a939328544fd8358938f165c26749af83ae26ba110c2ed0af208824e2c537110926062dc85c7130127064a4867490d328544fd835a8b5b21a42d6461d8afa18724dfc0c10d6926ce0c787708dbb00d425986dc935f131407c46ff81261bfa230c57308c126a6439818a910b217c3db4121824222124d1c8690a7108ae73a822b1ced1c4614087110a66133663284cc82a7048427840b18162033438f41338266054a0a5c157029500b65068788804b00940164007800e07e24cfc0b10c0d21ee2e2851b0c1117ee50f887a8a7714ec2fd499b90d21f524cac9370375264e1b7895d87120d824abc27b17a91b761fb84630db915362a684628b43220c205449b895a2d0c1ed42d192ba0b420fcc49b0b4102f605e895703f115b624d856c88f3126c23c4007817a255c0034547817a255c2a344d1817a255c26841d7817a075a2a1c0bd12ae150a3d3c0bd12ae1e9a157c0bd12ae0aba06ec0bd01b903e64ab80f888df255c05e846e8ab3255c2ac426992ae09a47238e5c87ef25741fb446392ba118a4c8c49b1eb1263e4ab8e42931b255c71f498b89363d7230eca0d0c392626180826480871e8431b402d808600b24c3cbcb091230a424149838502184a4c0cbc1071a0d5a4bfc35918060d7a4bec38d01760d5a333c7b10ccd048e09184f092ef04ac24c83da898f131c1ab475192ba153c3a8497581be397a4b9ce811c9615124b8cb43178925be29f81db0bd925b61138bd48a93152413f496580b606e22c9c593115922ae43988aa92c72f2c4aa885492bf169c792495d978e419c261906889372f147a789511ea108be737849a845708bc11581b892b32f14435836c92af38d40ce8e368f0b2f0c7308e6d0f090f8e057837106b10f7e1f18c0f07bd011e02381b8915f) (ReplayFast.packedGroup 6 0x2bc061861a94871ad442e46e58c36203c2be8c69151513ce5e4844309e5135e29286e480b3199c1768a430375011e02c8046853f2f0429f8a2d1062166414f426b84d6135a3e6c1b711061f32531cbc30d4a208c333846c948321f443f4905944e2294482424f83ea208c12744358262117c21a4a1185da21f44a4830293b72f1c0b0839d088a10ba443c561036d1af65e5894d15110afe17885fa824706d41d481228413155c35e42078412081a121c3ab0c3d017e02f82bf04851dd62c889bb16de25343ba883486972f2c520834a900f17a437545138a26044444344e5941a2d3c569880709c9182e3cd8a70876b2f241da837687430e844ed4077978a04d454a80768a0b289c305441391c230cc20944c394222f2a093c4c3178d042e093810b0a091b0e06f86c31785294e24c819b0a510a2624c8289179519962a0853f0cca03c2150c2a11c3e02940fd8df7183a38824b9c371152522de45a886b116e25ca068c74301a128ce5298bca90eb02bc43a4a1980762a7a05eca190179284e5e28a0d14c505b60b68bc48b070964509446f832a160a157c2af08dd0c161578304844308845e248e9812228ca1bfc8e906fd26ce45283568f77200c4d941b383661eea15cc5b9057114be4a4852e911f29e45e546d98db2223a0fcc1f9179515e62bc8bc48af715ec5e2413982722f1252dca5b1791239641288e4860f0c1c5e5496d812e25b2455c8ab178913865e584e119361352283c507178507c60f88bca88db2f0c236850a8a9307d42a4480595b620123d3c8130f4d1f4e3e98bca8ebb253c3ae4247942a091a251c4a3178d2af65e48377182e139a1fac19d095a2c2c24142f785ee0fd255dc44309cd0b0e1618f991f3612847b385a291df2f2422188ee8fcb191c3f24ab9902e06ea433c86705852ade385823c956b1e1c1bb40e19782191c07084ae8d2f205440182508d031a6c340869688132f1c2048c13080926ce40a89b2956724bc27a4ab183ea19a2557c6830edd10e61ce843890eb098443a42719786065413847778eee2f2a556c8030d9a1de2555c6cd10c12aa65e58b9712c21dde4298ca10eed2a9e2d98bca95372d0c54d42a785920a9a552c131085d2a8e368842e89030bdc5b7848083df151c0f789448c4b27fc31242c585520b12184c1b9056e0c82182c46f0ea10c0e50f8178843311745e34217842e08641818305061206e2358cbc512aa1ac2192c12b0649182e452860a9543229417c46db9ca61e1473786da953f06dc38e85e489670c7c099c1b9030e04ca237c29b0a4e384c0ad8e5508de12cc05e4a9d979205642228a5a95372f2c5cb895509a92a6636681e48deb149456b86f4952f2f2c24c839f090516be5e188250b5d2a56070810b03112a4e50780ca8b5b155c2d6484f925e213a50cc4d114310aee73082ba95230eac1d284e28eaf019c3ab4a8f941a02024d6cbc9073a18f23ddc7bb0b6125d65e4839d08ba10d20c1cf1103051db651189ac8a9311ec31980f084fb11145e440f984c2063c3b640bd8536149c709815b04da03e413e8e4b09a202f44ba85488873111421c4a8d8a461dea33cc6bf0cf1237656b88dc951728342928606882704a420983dc95132f2c5a18a888a5f229429744418ae623b215cc82b0c0909ce220827305711d5e0958756951316cc26a44c785e2131a543c8250ebe21b2505c4790add27d650f88ad13e91e9e56a87a689a715cc3f2436389a60d8a402c80514151bde385872684431bdc110873692e71c2c376430d94ca13ea12dc973061a096a542c72d0ddd051e0a386ee94af2d1c313479193721e42186c30d14ad2a0e09884e6938f16e4401814d138d242e7cc890b0451271e40189c69503283429283f886e72f2c5a1837290db200c436485397961d7c4294115830e045410a4a7d89fa1bb2505ca0b14f921562e88a2310a91e464da82ed0a461e4242ac03b0c150b065e5875310a90afe16082be94f701c40358a7a94fb2e3459f84e494f72f1c09d840484532f1c804841f04510c9e2be832689fb04c4273416d8c4e0bb427e416782da059a3a0c741053129e61d881f88737040c1cd4a77a05211da28fc51f0a2603343bd479180821bb2167c4b709620cc20d0c1a109050b0616082ce892b2f0c25d87908893112424a48c58142231253ac88b134d24de56c84e6898f0e34263416782ce06d2462c16b05161e8a279c3a509cd03463a28041019a034414c84f28acf3c942b585671e723cec4628f31126e1e943e08a3d9cfe0a722e1c7a51479083e2e1820e809301240dc4a6d853629b243ac6b510e9117e22f8bc886db325c1b64a739e8e15b20d5c945094e06aa2a3c1ab0a8e129c4a24a7190e625da536c2a502b5237643988dc91cf21cc4734a6b81421a9a0c1cf25092e060a43cc37112fd0d761b3838906b918d60fa88790c6926b62cc89ac94c7298c3db473b85da1cec14c4a2194422dd441984de94c721ac27d4a5b874e10ba1b9c5b30c2d04e65068138857312941b9429785720a5a4d5c9ad191a26aa519c301146529565e188230e8e1f5a529c499130d28662a48a190179076e29f81da911f14f444749dd8be610ba2bdc57b13b9045e1bc87010311032e08b80cb0269294605186388297052c285427f812209fa527cf99058507be0f784329493028c05b487182c2))) (q (q (ReplayFast.packedGroup 6 0x39a45b0c0df12192d763568b0c96b725243134a8d896e12c45ea47cd95ae21843858a8d037515a65e3845b0ad105765e48013001e05743e64a5794ae2f125accb291c961b6a5abcf191535184e400861296271c2c0dd85231529058e222816309d5279649184ea835f1b344f2402d9146220c4b38bc70002022c0d78bc3178a0824589802d076214fc516860108de0c6c4c8402d978228340164a998ffe2a625aaca2d0e092d462c88506835f194c5b78bc7068a00b644189670002021c045808d178a218c10485f309d62c1c3c381af005a0c6c0fb85fb016906be0d78786969f28541ad48b993fe1d82239cf1b08e521960fa825088032f1c2008c49080914e604788b9067908ae248848a808f219429c4045941a08aa01bc047006e01125a6c45b09cd2aee2628a3f1401291e51d894113a7257c796495b978a256c52345cf8a4a173c194c03b065206da4c1cbc513f216ec29281390afa203c4e9886b130526fe1ce845b1575245656b86ea8a571b5c295489184a626fc21f429b873a0f7a0adc29b02b62454448826c967b166459e4b4b946224343a8826f81be2cca0aac1fb165a149c6fb8d7d1ad209bc0aa41d7978235f432781d6831b056c0c680dc96930ecc164873c968b2f1c22d840896832a84063886d103d1cee4dc87330e7512f625e870a967b28b443f44d7901e135a59dc26d14012c3650f8b0c966f0c643c389d09667397c50049dd93ba2f22598cbc31046123a4eec44d13b90f861f08c3307b92bfe5e18e6101be2bf67348a3c8b5b16b40db402d805a2f1206ec0dd02b624544488a3e94db2cb457a436d86da2f1230ecdf7098a29b21b6c87316a60db430e4af38ab22bca111c2a51422156c3c28222836716ec0d949419e9225024c0cf49130115b67a4856c905f3d1c4c04565905e159255ac82f1e651e963d2856495371e94799429d9d020a723a8ce810ea10a861508e5694c70a8472c4269854209a2052c0a51cad28460528e58854b0294134429b85360a92293c29b0a4d037606e82a490db04c422f84e690ab2e5c42a46d38da621b2474cafd17951d263a48ab48f9b2bfc5e4474f915a1f32104c08d04110e8600983a0855f1d3c53140bd855e02f2424cb97109117ce22185f282b305645e4450d8a1a2f2a3ccca9b179506460c8879891af0264508446f873e11ba38ac08f11d11a0638a8bca88c3256c23043ad80220eb205cca4d0d0101ae05c802480bf01ac02f46d9914e1b62469c52311ae234c0b64761914a1d8257bc5b91afd2bce2ad8af284cf099c57b42239412088a579caf304452cbe5e18e6101be1572596c0dd0a4d2cae5e18e6101be2b7a594cbc31cbe129c56f4569978e0e742b444d19256139a0d5c4d103551d164dd80e313551d0e3a187450531267e0988aae815b02b44cf4b2788be13f2591ca2f13d20aee1b8835a835706ac15d405b80b605422f9c1310a4a0fe2091c5f30245130603883da83fb13040fe4b2180420064130818700da063c0f045d1979625345b781f08a0b17445cb8504962f1bb4096813107b512e62cc8a23134d0566222815909712c36452867682231494088496b92d62f2a585c5d50b8e092a55ac1b70d0613a24c8cab51791122e1d8848a8aab243c4c8895f0aa9213e1b88a488f6b2f240b982d484272f0c41886a504250eb600a82b1075911863b2846089db283442740b5816a1ed42764a95952a1bba48fc8bd1196247a57fc3a9022521b63b4882b10d92bf65b783cf09b9207e44d8c73103d211e40a87ff04a11efe3d08846843b1efc10e8bc285832f2c4a682c095f70c744a6848294672f245e583a514651916222864495f30adc0dc45338a6613d22c9c53f0b2524ee0ac844501f521d6145887484ab0dc449d415582aa095244cc0fd11312bde0b083c095eb382c2628aec95e71b6c5044af182620d3a496ca1506b124ae229845917a919161d2860a8c1b37dc56545458c1a15122ffc5190ef515a65e382c708221022286c499073e14322b2c5650ad2257c798412f825e2f02136c29b04d90dae3ae8abe836714fc1b58a27036614fc41885ff0bd916c62cc8593945a19120d9c5930c89009e496892b0366009c2d84aed9c26056a269c9fb0b82134a340c085011202343b48680898f25f418c84c695d725ac4b0897c95d312ec5e349cf82c202ec4e7888917852b9e22f845d0d9a1c7a572c277050e2f52570c18f04c2094209acbc5129204d256fce6d1d052b76087800495b31a0c1a648958d3e225250bcf25092e285a569ca1f0ce92b3630d8bc48def1b3437b4acb9c96037c2a146ff811e1bfa309c57d0c251bfe04886fe8fcf1f9c5e14ac98e8219d2563cbc908b60dda562c59914460c52561cbc3104a166435f498d895a1d02374c5250dd11aee25086ba8deb26345e546298d1a1bd2124c629178102fe05f824901820ea45e44329941a0ca2560cad70d261dba3d4cbc30ebe1ea24e3c6d3155d09261248bc48dd714943754741824e2dbc286432b929a2544261431186221d02124c0af049202ec5e08bc9085e2a943448443100614945478a0d15020cac43585e9138d21064208bc88f3304943cc491b915a287c48d4abf836e155c36c4a9f8da20dda274c65709d12a5663d86e889472f240b084a295272f0429f837888cb2f240b5846494f304b4095834c94e3) (ReplayFast.packedGroup 6 0x9b45a58b8115e62ef423c8f7b0b022f142508691055624847b78f83149e1ee418488a513f6149447187750e160cdc4a19009071622bc0cd802d2042195c0db86dd0d4a08a411e8ffb03ea0ad434b85a30846060c21981aa86130c245e3844502c213aa184cbc7178a35a42938e4b014a2f7c36d8e8b14123d945798bbd08f240a47298e0b1bee09b42628b4b17023e94184890b0a7e28347b28bf9073a20c4230838317ee1a7c35284430aae2a8c1e3881f0efe06dc43b88630af206ea485c54b1e36285c7b78bf4861335fc5e0839d1eca35a42938e4b014a2f7c36d8e8b1412394c7058df704da13145a58b8120523e947fa8af3177a11e45e28f251216110c7bd84a10b021a44408883d17ea3dbc5c381ab0212043c184838a92173a2c7258bdf1ca6382c6fb826d098a2d2c4908f6f0a4e029436d8a0917023e945798bbd08f23fd4250857f131e204441e890a97f32fdc22186ac97ef2e047d28ff512423dbc250857f131e204441e890a97eb12847bd8691107a3fd42c0881112173fd420f87b9201222bc8108f7b1215284e1768a1297533fd47bd84a10ade1a447c18811107a1fc45d446658cca0e0a5f9c27b04a12fc6365832888eb3fd420f8474915b0cdc2b0847788ee22b44d14aab90e62b5c5404647959e2aaa2c9c58f0c8e164a5b4cb690a1d2fbe3f889950fca1e425f6c42104792b767b78be085030f4c140496f8fe2107c2cd41ef9c1635a46fb826d098a392c5008add012607bc6bf85bb10622e52374c4c51bee382c6b4800708661a343948ad70dd1103e2078bc6800f3c94003488792de2f0223bc943110d103e804847687af025c0478bc316de0e642c8840f191a0f5a070cbc10a7e16ec51380e0866b0e2419a47e5883e2f1a0f6c25f03d903865e080e10fc9051e39481470e412fae7b38be11ede125c4874be99546207a5f1c57f17c52f9e1ce868897cb226c21a89ae95bb251456e87c1158a35fa56ece4b128a2b740d54be38556293c1c54be19ef616047c18ba717652f7e2938af48b3720f41668471132a167c810859b05592f764a1874897b72f2c5b78bda91d72f2c5b788ea8f0b298c3c24bdb929a13625d8c10317810e2e8048bc71fea107c5d841fd871607f223acffb204208a42a784751733153415647c3947e1f0c6bf47078d3e1c1a4c5cb6f173111de2ce898a88c722bc81084770afe1fc44088ffb08e2403423144519fea15fc52782ab08a108d611a81ba92cb0dc41b044b9911612e223fcbc7027612ec23f806f12c92f665c086909217242c36e482f892e20ba5e9c49714e52f462d182b4806b3fd401a431186222b4414c44519fea2f1c804841f08a12f3e14c8834976f1a0c3784baf8afe263c1558bb6975b15fc4c78bb2806b3fec01a42d18ade1a4440882d08f2316745d743118f221a2c18886f097533fec2388ba90e06167c5d644518f7211425e6c54d055900d67fa8ba90e0611dc5a482ad006a16743dc841f200d2efe7fd8ba8977b3c9424b856a97770c540dd4bb991061c12511cf1114452ede2c5883d0b3e22bc14b90210b352ed63488bb3902220f45d8c58b115e2ebe2cf9021175b0ab42cdc4770a990ad67cc82b488e311c42cd4bab88e2404a3dcc7b90b352ea63dc9012974f3e247cf45819f0e16022aecf871f3d0a96152855c8ab315642ae455b854a156a134c2690ab5167e829859e8a9f414c2a7454da0a615325a6d0550b3d2d2682a854c8a732e5c5e54095812a14e239dc9b50e752ad606e8ab482c7058c5e4412f825e2f02022c045178913a65a68bc8811b022404684e88413022c10443a1801e0e82103c207178526fe5a48bc689d713ac5e443a3937e2f220c8c3a30321235e04988d685fb0bf45c04a7594ea101a5d2c8250b722e525d1c19b152d036e44580da8f3f1e7c3ce89aa974311e42bf49219e2224825cfc4671edd2e76516833e94eb049c53a840885832f2c5b782c0973722944bf4a239e32285c7b744cb9782288c265407f978604ec03f4b998b2e269a5cac5350c9216c257ecbc31cbe129c57e4b8f947a170a3e1c9550f852e26221813115412cbe1348b2e8b873c4479284970b852a864fc8aa093a72b440e649219e32285a43bc92910ee24824c0c82f13a62602331cd950cc6364a276ca0d09da0322184c499170a0c225c0cf25146a2e025c3cf1b1e5a1b525c2c49911c1001e24b8006970739dc10e8e74929f2f14176894e9703125c51d4b7f8b6617420accbc908ba0e740ac42d1907a41541684b7d8b6a25fa5b8c2ed16e1253e2ba894f031113b62768b7b90c61e825bcc2f108dd265e5a3894d132d15562aa8f6e831b384c0c64b7795a21bb24fece6113fa2f0a1f9c66707e52dce5028afe8deb2f2c1d886f48a93152443f4b7190fa14025b6cf6714750fce1f981ba96d7243c4c04b678ac615ac23c48b98b8e22e252bcbc5129a295a45ccb9711710bf651a82fc96c73c643394ab5898a2812485cf83121527f65028b6293432814518416982d213ba339cab5148d184e506861288532f241d88428888f2f241d2867281fb27f4814844680fb2f0403e80fd0659014e5e1801900a5011e4518046878b0f142b989a1132d22e64b088b889bf28ac26f412f905604ba5b2c31f053525064a68b34893f1cb424f454b9786398406f854a85fb28ec17e894096c7)) (q (ReplayFast.packedGroup 6 0x9b42628b4b17023c945558bc10c9e35f40d58b871ede39845e180df000e16945d38af3177a11e40dd8737178e4024250857f149e0b3407786d1088613aa077c9ef13461284346902912862e445c5895516863d941018acf0456293433f8b1f02d103065e28309129a03042b081a3106203bc5ca83b711062d52077c8310a7e253405d8b6f145a0884434867501de1034368843e83472f141848aab03462f1c05d8fa51eca35a42938e4b014a2f7c36d8e8b1412394c7058df704da13145a58b8115e62ef423c8f251afe12842bf82590a6e198c39681ab170e3dbc4c78f7b1f06092c0fa84d48497402421f86d10ef21a5c0cd824a84b32f1418480c1141a0882125d02912dd08865a18aab129a217c5b78bc712da221438582210da2110c27542218d1a1a7c1e982031066207456a8acf053226ac213878d09dd068e5e28309115a03020c2c24b0d2e1b4428f414182fa061420540c1978a0c24555894d01763d946b485271c9602945ef86db1d1628247298e0b1bee09b42628b4b17022d0c5798bbd08f23c945e1854b031e0a140d189d9170e030412886970da23dbc12c82630ef20a0418480bb00ba2f0c0c782850d2e27643688779178a25345a189fb17162e444f989ef128608842f1885f134622143858861159e08ac5268bc3031e2764368894d0cfe0504587823d104218cc14c89aa844340a45e289fb061202ec5e1818f050a1a5c4ec86d10ef2094413182591eca3c945558e4b1ad22f7c7298e0b1bee09b474584c51696152c5c38f6f0182068c06f8e61129a149c05286db14122e045a18af3177a11e46bf84a110be0884442857f131e1ba443085a5149e0b345e3847d201205a2140cfa5139a3dec25085811f061a443f88bc7052a0e3c8048a13031e02ec430902908fa166a115c9fb0f5606dc4dc871909a505a63c8899514720ad202ecbc902d22f141848b430ca601744e7855317b501760b48bc506122d0c4a6885f0ac201746bf853f106211845aa8883076e195c14085b080bb3d946b485271c9602945ef86db1d16282472984c51c1637dc1368b4b17022f14250830902d223f455588ad1ef61a445798bbd08f215fc7d2883d059a2d0c4a6885f0eea1c2c3d38f2500ba0eac525902920122104368822b098a37dc47e84a11686382c6b486d102e605c41788bdb17de06741e78f830bfe3dbc34b8b8703ea06ac1e98432845717ec4e4822b1686253442f87750e1615845b7819d0eca0d0a115cbdb033608ac29e85ff101a1a5c0fa82e90e3e17c41018aef05320c32115c5b3037e262c4ad878711161e6c27c405d978a0c245a1894d10be05a432988fd155622b43ba870b139a1e9c2b08b6f178e185c59a819b07621d9402e830902d22f145a1894d178e185c1d88aab063623043c3884080bb17ec4e4835707220d0c3688aa300ba0cc4167822a86870d0c0fa87930d2e21fc2ff83c286870f4c11e88850f2a14dc40f8779135617c4577880d053108ce0b883b482d32f240b48bc71786063c5e28309168622240b081ed04662f042de885b03ea14fc20d894d10be0d0c0a48445154505a65e48f651e4a2f145e180df1d16392c6b48bdf1ca63984734890d1c1637dc13684c50a962e1c7b78527014a2bcc36d8a09177a11e45c08bc702d212445e0864f1afa001c2d28fa509421fc45d3883d201226542bf82cd1ef6168c15e9029081d13561ce84430d5a2a8c38f40c182e6030421f44b182e20642248cfa51786063c05d81a313b205cc2508f7b0afe263c7c1900909422de4814896e82d32f141848bc712aa12444a189fb12aa1e9c5558bc3031e2d0c05d82850346276412886970da205cc12c82630ef2217c4b687b70e161a344308acf08fa27ec4aa8b4314be29bc53f8a3709b613544ad89b50e9e0d240a08169047912464828bc088fb0a541d882f10e1a24dc2488453132624aa184cbc9178e0e743448bc5061235a42938e4b014a2f7c7458af30db628245de8f6508f23c947298e0b1bee13141368b4b170211f425889fb0b76178c23088310b76255446b8b55172a06ec441895c89632f0c2a58f1b1e5a1b547b79029083e0e747fa8f7b094216043488f8320120aac5278a170b1622bc237902111821b741148ffb056a168c18d81830f0e210a23ec90b1eca382c6b48df704da3a2c2628e4b08fa152c5ef8e5316963c6c7928f2d0daa3dbc5e180df1cc240a46bf8bc10a4e029436d8a0917020e745e2830912aa2bcc5de84791ef612843488f8310ee001c33184b111c5285e7fa8be292bb195c1e9490b9eca382c6b48df704da3a2c2628e4b08fa152c5ef8e5316963c6c7928f2d0daa3dbc8148527014a1b6c5048b8115e62ef423c8bc5030616945d38877883e3fd47bd84a10b02168c52782ab056a1ee47fd8bab0e061b7411444b1838e104c2568a1288fb2f142508f651ad2149c72580a517be1b6c7458a091ca613147058df704da2d2c5c08f7b0d223fd45798bbd08f216041558b6f0612287c3ba8877088640a46bf8bc1073a255479284eb1546139c356817302e2207c22984590c76071c1e981f511c606ac5c38f6f1f06293c1c580bb073a12640cd82f108fa0944258825906de257441c48e3888604240878af916c921de8148d7f1782107c05d8ff51eca35a42938e4b014a2f7c36d8e8b1412394c2628e0b1bee) (ReplayFast.packedGroup 6 0x392c0528bdf0db6156c78885630ad640a47298e0b1fea0e7420f8f7b010237dc262826d201228c4077893514e615bc5d986910b863d92077ca3d04de0a72040c161088a10ba015c00700a62f144a68b6f010200ac36681af17920e9422186ad1082034e40f817302e20afc33a40b9903e06ea040c8230b722e942cc8a2d0b2606bc34a402b80a6194c5e28007129a392c6b48bdf1ca6149c05286db0ab6382c01585e1178d00ae6fb84c5035e212413680bb146200ac5a18aad0eea06ec42f402b835e1b342628b6f129a12845e4882320523fd422186ad178e207c275841f05da09047b28f7b0eea18ec4d58a2f08f603c40158541000a1c6c51e879d20120acc5de8e5f08f228042b788c301a501c65a18b7e80a72f140038f251c9635a45ef8e530a4e029436d855b1786398457f80df1cd20acc5de8053178235f432785b9105615144618a3517a6253403886d9141a141413f8a2d07ca165405c8b43008e020444240b9978e3d948148bf6810302e40db407180e22f140038053179225345e0882b0b7214fc22186ad0d9a052413f86e316222c5415c4071800e014c5e0882b0b7214fc5e286d9129a0924516864b0c9a0f942ca8071168605a454485b3171a138c1a489a515c62e72038c07100a62f048048bc7000e2f1425085051f4a3c947258d6917be394c29380a50db62bfc5e180df1cc239a43278d7d0a8a230c51a8921105e156c1598bbd17a640a45e48e0b1fea1f845d68f7103062f9c262860c80e33c947258d6917be394c29380a50db62bfc5e180df1cc239a40298bc10c9e35f42a288c3146a156c1598bbd17a6001c41585b90a7e2f1470584a1129a092413f8a2d0c9619341f28595178e01c42f08bc680e337dc26288030d9a17c45658b87105e01c45cb8b93171a1c641a48b3903e2402404085b30bfe1ca437140819f4a40a47fa841f0b562eb2038c94d09421b4c038808116861e9c1a480ef03e102067d290291fea107c7b28f6f175e4022029cbc5000e014c3b587690102253459281208103001c029808102d31da43b58047157d05066fb84c51675048655f80e191060822040cbc5000e3fd402987690ed632146b485271c9602945ef86db0ab6394c57f82b3177a39847348bc301be40a47928e0b094225340388bc7083e02044448bc8810337dc262826d1402230c51a8bd31ef640242b780d280e3171c4fd89f480a72f14003805300e22c1c4a68bc3179200b4506808111122f22040c8030d9a14940408abf084604dc2158a1280e3014c003807101c203be366880314d22452070c00711723c947258d6917be394c29380a50db62bfc5e180df1cc239a470580711bee09b42628a01118628d42ad82b3177a2f4c5e284a1178e40247bd856f083e3fd48148fa517661a445c08f6481a73e945d98f6517b101c65e188891791014e5e28007129a014c5a1807110061b3442f8a0d0bb61f32038cbc911122f0a029c053178a35a42938e4b014a2f7c36d855b1ca62bfc1598bbd1cc239a45e180df2052001c7928e0b1fea3dec25080711792014c5e183a510822f1c23788c106361e1a038cf11092e22e449a8a731f4a15bc4088bc7083e3d942e18691107a1ee40358df7098a09b450088c312423dbc7c187f11ff62eac38186dd045101ae2378bc9088a248c2754053978a01ac5558bc500d62d0c4a684e316be4024270800700a61e647d28bc700e22f244448bc280e33dec7928e4b1ad22f7c7298527014a1b6c57f8bc301be39847348e0b1bee09b42628a01118628d42ad82b3177a2f4c5e284a10ade001c4018bc9171a2e4c4a68b4320523d9442f8b8100e21a4441e82cd17de3e0c7b78b87159635fc3fc853f0b261c2c26a406b978a014c5e3806b1bee128400380c11f4a3c947258d6917be394c29380a50db62bfc5e180df1cc239a4705826d098a28044618a350ab60acc5de8bd3083e3fd481490091ef615bc5d9869117023d92060c5c7172e1812035cbc311122f22029c0070fd62f1400380531686253440c882d00d62502038c4330c8e034a035cb5f16861b64506887309ca0e0427d895b053226644ce85ad15c6247405c89c480a7001c3f5805280bb2e1c7b74053800e31f40fa8bc317922f145e3839d00ba00b423788c10636014c40187e90f0e210c5528a81141a14945478abf10d6108c28986ec80bb2f140038bc71ef620ac1a981271afe35a42938e4b014a2f7c36d855b1ca62bfc1598bbd1cc239a45e180df20522f245e280071e4a382c0c788890eb237dc262826d1402230c51a8bd300ba20bc4908b8711c6150a029c44500a50176250856f2012107c7fa8691176622e47d24053978604841ce8195127a25dc25d846f170a2de40388053124601ac0dc40079792001c0b08bc7088a13aa003c0c10ca62f146b485271c9602945ef86db1d1628245798bbd1eca11e47298e0b1bee09b42628b4b170203045e08bc30c9e35f473080df000e3c940d58b871ede16945d3805d1f4a20f4250857f0fe20b3480489952052103c15e8f7b0b4501765e1818f01822f0429f8bc506122aac02e89f313ce0384001864913ae1bfc257881503ea11ec129818502e20d543c18bc70422216c162818681c32f141848b4312aa27ec02e89ef13ce050406080e10e163d946b485271c9602945ef86db1d1628247298e0b1bee))))) (q (q (q (ReplayFast.packedGroup 6 0x12844938df7101e1494372815b178235fc5088b5913aa25f40878a091c160c741ca87a5098a09b444f834d08f22ad4345856f0e6a10cc4088f1916c6151c3488467107a3dbc7c187f1205200d21c9c2cf06d90e3e7fa900908c6202a1abc4550876139a1aac525101e2f0c3ef8a9f09fa08dc55789af00761abc3338b5103750d0e2b883be86731c445d3430d9ef61602184c0bf12490b8e10e86de85bb2f144a6804485a31ca431442cf82122aac5e241699ad205a415182c590b2382a15fc83917e5084632b88a104210af65098bc485732a6c523402b9fea1f84304802a816702cc37342b5897e0e745e4429d92f2140a140c125032e13c213fca2d12ce2ee2137c127040d098e5e18b6f07320f5c5dd4109821226b45e3425991ee237a129c6490a6a2aca125c3a5130d09265e181b70eb61a94236422b97462f2a099c96116de1db2011c0230e6204ca0c2c185178508a62218b648443192439685328427202c34842118d9a1b4421f4209962e1bc20f8c9810b022ecc5f086bb0d2104265e4800702122f2c1d28bc708b62e8c0ebc31b063226420d0c31b166d04265e28bc9000e2f1c1ce81a1061607c4104800717922f1c0eb810884132f0c23081850b9e04c427441f1800e2f245e38109073a116c0eb8bc30ca625f4460831b1321075e25887b516f106860d0800717922f1c084820910922f042a98bc504220cdc5b7894d073a116c27e81d703e10846003830b178d08261ce845b178611bc460831b132106860038bc9178e04245e0839d08b625f4460831b1321043e0b88173098d04265e48007178e116c1ce8a9f0212068408784fd178a25345b781f18a4a28343ba8a8110d61c2c376880d10261adc40f81bb028e050648488f911bd043e003830b178d04266b485271c9602945ef86db0ab6394c57f82b31cc239a45e180df178e13147b28bc51792001c7058f7b0942042421c8df7021e09b4461856508f20504292902907463c445b18f190d22285c7c18f6f08ce152c7458803151e2e5c369885482832f0c0038bc91ef62f142508f651c9635a45ef8e530a4e029436d8aff0ab60acc06f8e611cd22f1c21c810f1186159423c856f2012107c7fa8fa502823c445b1869120522eca0a0c00706162f1a084cbc51786001c5e484a11ef615a46b485271c9602945ef86db0ab6394c57f82b31cc239a406f8bc7073a116c2628f651c162f046bf8439031e02ec1428df7021e1a5c461856508f2050429284fd035629e41858f1103ae2d8c78c86ed0d221cc48148a171f063dbc23381090a8505065e1800717923dec5e284a11eca392c6b48bdf1ca6149c05286db15fe156c15980df1cc239a45e38439021e230c2b284790ade063c5e080bb050a1a5c4a69009073a107c22d8ff51f4a0ce429284fd14f207c474586cd029a26bc50984ad02823c445b1869120522eca0f8cf651c9635a45ef8e530a4e029436d8aff0ab60acc5e180df1cc239a408788c30aca11e45e3841f178a001c4a28f1b0ce640a41d18b9f175107be4018bc50af22dec08841d78a4a1b3c5f841ab8b8211020d1c42116ee2f5a0d0c39d08b62af20c3c457179506163b1821282830b7417183da821f382c0a041098212043c25941699ad209b40b484cd1bed05a66b481d6805728ec5da4007978a001c5e58bc900562f1c1d88aab03362a5c04e884082430c0427a40e197960bec4ec809d86360c643c3402b81c2194c5e284a11ad2149c72580a517be1b6c0158e8b14123c9404e8f11126a2bcc5de849714e6001c5e584991fea066c7298e0b179240a41d284830aa63dec195874106320c6c6fb8f650ade1e1c262826d0b8627645a586911cbe24841558f6f1f06293c01a87f1056a3e942d181ef030503860038bc30fa62f1a04ec007179612640cd8bc9074a120c18c831b0f0e2102015cbc500562aac5e280e10056027455681af05da1d7436688030db2283448a86850b5a0b5c53087aa81c304845e48bc7000e2f2c0708a968243001c0cd8bca81c311344f2409d97862f240038bcb14660c6418d83a508861e1c2174081813a0e4a015c6cd178a12840038bcb09323fd47928e4b1ad22f7c7298527014a1b6c2ad8e0b17920e940158f11092e158c2b5902901c23dec5e3841f0682397c7348121000e2f2c1d28499127a111404041219bee13140d7826d01de24d45398121000e066c5e5412186960cac3a0831906363d942e181211006208c3c38be4824319d450f8fa505a24022070c00717922f2c1d28bc306822f1a040cbcb09ce10bc1f389230911014e4a580e0805735a47258bdf178a001c5e48bcb00563dec5e38e53074a0d0472f8e69010213147058df704da28040d786530932104c471844309421ab440f80530242287c4a4819b159104867928e4b0a4e02945ef86db1ca62f2c1d283411cbe39a4705826d01de28d42ad82b3177a2f4c20f90291fea3e947b28b8105a2402205ec81f0ce902065e583a5088610bc24c83ad13ba248c0d040539c96230c05e87c11afe066c43e8741167900ae5e4800717862f2c1d28499130e110c18c831b0f0e10ba003cbc5000e014c01580810eba2dbc4a68a0d10462f2401685f9157e1a9411e81af0e5a1dd433a80c711fe2912040cbc5000e014c36c875d00e22f240038bc500562f1c45c8fa50942125c7928d690a4e) (q (ReplayFast.packedGroup 6 0x15f45a38a8b135e197c330818915b62b441a483110d0206c40d480b084a71b945e2423f9792057430f83a70f0607b2035cf671e322d8c035420f80622f2c5e1874d11d62f120d5c41f15b904665e39009083e162c23a411389ae2f242228161178e0e7421740cf901e1a4c16f40c98b7a16ec30740ad96c6401c5da408f90b60462035cf2d17d500c604782cf00622a6452a806b178d023e1678031100202b406480ad1792023c58e8031059e16fc3f98bc50272191406640c9978a0b742be8a0d019102b605687d3178d02b6167808f00622f245e2820f141a15f41d28801055e1fe40644059978a0a641ca4035978a15f4506889f006a199c02c833d01c60b9c16c4035978a0bb4506857d0c4606ec1c98afa80630b3c0188035179202b449f8253178102b640785250d160e940f2834d02622a8a01ac113059e00c40478035163a2c0c05682cf011e2f24067817102e60bc40d58bc4819f00c416789d117821b945e240ad819e1b4405640cf93a22f043728bc4815b14944078bc502720b742bd857d141a2a2c067865f015a26bc45b8189033e0d020d5c6e50c362f044f9897c82272f241d28161022500c60478035163e0b3c5e180310f62203c345823f178900c65e48bc3011e00d45888b1b163e2c7416781ab0062229c45189d5075e1d242cb827d0da205c40b982f10bf6262c18a88fb017109f601882cf011e2f241d28689178600d458888a31636229c3a48597163e141c292880f154a1df41a640319786023c01a8b1116362c7c167803104fa1f7c50f83af17ba0c042d0427d8062125c7458f11059e2f0c2538d690a4e397c15283f704fa37dc0ad8a11165228243d28f25126a29cc0d58bc913aa135c70584c504da281439a8bc720522f147b28bf680630b3c5e1827d1792023c01a8b11163e2c741c789ff07321b4456083af00621cb419340318fbe2c6c0184399872e2f1a018c9ff0a4a00c45ee438f877e2f12193c525101e0e942988499041109f60d58553179106ae3298bc2830f15f417683b4806b00d41678bc9074a2f143728bc10342130a01ac035059e023c5e289f30c3500d65e48e8b1e2235a429381871bee056c508855b07ee0b3c5948a090f4a2f140d586e514e20eb45e0868f1c1613141368a050e6a3d944908f6f0b863fd423c8bc51f4a12842bf898f102220f401a41ab95562f120c3cbc90aa60b3c5e086e5178900d61b68bc509423dec7c187f1205200d2047c2cf030e1494400808f151e2f12047c1ab030e1b3404782cf153203364008bc505ba15f4506820f168e2a2c3c480cd176d06ae5e48161074a09f42174043808e1b64295839900862afa0c3c187011e06ac1678327030e0b3c5148bc104a50c9e4078525178a15f4506894d168e1b945388a8b08d60624169818b17820d1c08f86d103ca22dc0dd83010a6e197c1a042538dca2f120c3cbc71792023c1678bc30e9a00b40c387b116de23f43eb850703ea18d42cb82510cae0f0a0c3c41f179206ac24b8f251d163c4472f8d690a4e0b3c5e184a7054a0fdc2b5825317be28445948a09126a29cc705808f030e0c9c6fb84c504da281439a8f19124226041c743c3902a07921d7cbc30b221ecc283438f898a1494167880f1bee06ac7058e8b011e35a45e28f6505ba15f4506894d168e1284372846b15163dbc331892f0a6e06246bf865f131e40a42a381830b4a293c1a088a51f4a0e3a1a0c3ef04ca2bbc14c432787620584222842e85bb2f145068a5684a72f245e189d50ca507be2908252830f2f142be82dc811f0b3c0f78bc9074a023c54c84471246130a047c2cf03de2f245e2820f030e228c0478327178d023e5e283a517860abc411875d011e024c29b85570d12271c352886d0ded0c9e5e28a0d0afa0e9440084bb0522121c51288b511661e840e089c702c61bd20c3cbc703de0b3c193818714a90c9e5e481ab075e07bc1678bc9178a083c506857d074a20045e18823064e0b3c5e483a503de2f140b583410d0e25d2193c2af0a4213b430386d7064d0ebe5e28a0d059e15f41d284bb05220b6444f87b7125e14dc0a786ad04c90c9e3528816855f2f14176832705ae2bec1578393895a25621a0cbc7152e0c741a08327978a15f4506889f17862954157875d02da218c55f41ef978e2f240f782cf178a29c43728bc10d1e06ac1b684a11e4a125c7458f111ad2149c6fb815b1422156c1fb856b1eca11e4705826d098a28141178a090b863dec34880e10e6a24847b78f83205211420f7cbc9059e154c5e286e5178106ae5e282cf035607bc16781ab17920e9408989230ba62b320f7c3270dca2f041c6861b0b7a2004506857d15161fd43f48bc908ca0e9408789390f022a9454c889f0162271c0f781ba83570b3c5e28393124e1b945e0880f141a15f44e88bc9074a043c0d5887b0652116c5e3439397860b3c1c98bc5141a15f4493880f075e0eac1df833710f62f1c5e4845b06510efe16786e517822f2408782d5178d0ed6435899687272f14167861b178e0b3c5e48393124e2f142e285c1074a116c194c525153e13f45578328872b1d2c27b439387262f0c5e28a0d059e15f45e483ad10021b343fd88e50ba62f0418e810f113e249c29283950dda271c0f7870a875b397c6b48527059e2f0c25382a51e223a2c1fb8f651f4a3fd4506857d1ef6) (ReplayFast.packedGroup 6 0x13147fa8a1116b2107c504893514e601ac0188bc3015901ae7d281a30e6a3c6449089811ef601aa0adcbc7179200ac804841f073a063c0898f671d1635a429381d31bee056c5088bc9035613140d1822f1412170c01884d71fea40a424b8f251e22156c1fb856b08f2203c2928bcb005606745e1873516de24841d78f6f17c23e944ff88a5143e057c4a183430da21b2c32b8883081624bc18083510fae10d4387891a83a72f240b0844509d62f1a0d5c02b031e194c5e141a382b62814162826c8227044c0cd802a822700ac0c7803103462f2c015819d17862f1447583ab16de0ebc5a3894d101e14942be8a0d05a61c2c0898bc6834700ac0c78bc3178a00c4015819d124e090c4754111875e188a066cbcb141a25345a188730d7a03242df83c4806300ac0cd80310212063c5e186d9030e2f12064cbcb01921372018c02b031e2f0c018802b03362f2c0c78bc316de04240ce8bc9019a02ec1c68aeb06d22f140228b4310e615cc5e384e30b66116c1d5851b15060fe2066c02b031e194c5e14031800e194c42c8bc880572f2401580cd006222e45e540298a4a3e3c7c880291386272c3968537125e13d432f81a281c70e7431e40cd819a11145e3839d02c210ba066c02b01c604243668031179606ac6b481d317be382c54c8bc7083e40247fa8fa5019a125c7928f111ad2149c508855b098a37dc1368a05045e158c2b58031179600ac29288010b7e25a431b8a8f16e63d9c2e18479205204420e9c9ad178d01ae2c0806b17661284348411f823e1a9455c41ab8056038c0848031178a06ac0d48bc6835720042928a8f0d9a2a645e580cc8353116c1ce8abc830f2f2c3ae807082d32f2c5a185d082bb3dec2c08bb30d22202a088cf7b0b022ecc10940e395562f12064cca109b100ae015810915562f12058cbc5168612a201dc20103fe26fa015c02b13fe03244078525068600ec45280b1178e0444058802b0b762f0414285c513fe03244078525068600ec45283ef00622f2c0e9896116161b440ae8577112e196c32c811f01c60d244d5411182222f241ce87c502ba1b4432b89d911062f04312853f06a210d45ce415d901e079450f88a506022c342058c5d11060c8c0db811b8d0610aa064c0b1178e046c5e48161088a296c3c181ec807700ac064815d101e27fc292834302222f245e3839d08b600ec22d839d0a4a27fc27381130d461c2a0aecbc90c3e0e9c0ae878303d9032601585c50b8203245e48bc708b60e741948bc4807722a401d84e70cae267a064c0b1019200aa0afc943101e287c45287df03ca0c0433b840b18ba220c19181b717ba04dc21540b180622f2c5e1802b016202b45e18b6f0e9a0ebc5e1863509461f5c58640b1978602c40188bcb00562f245b7874d178e0e7422d89ff06a902c65e48439178d02b64ff880f0a4a0d0c3a68bc50d6215f45a3886b10c621ec3c486570e9204dc0f2842b07e500ae5e280b1101e2f240af80311d163e948148df71ad2187426b8ff5098a05a4504802b015a276436881e513aa382c24b8f110a4e28442ad83f70f4a3c9449a8a73179612847bd856f1022061c78c892113021a4441e838a830f1b946bf8d6904da27f41828b6f0cc6061a056c4971e2235a42938a110ab60fdc3d28f25126a29cc2628bc1047e1b9478c8921178e40247b382b9035500ae7458f111ad2149c058861d1422156c1fb8bc9098a37dc0af816914121e9426b8ff50a4a203c814802b07563e940188bcb08ca382c0d489d915d61b447bd8bc51eca04e40f284a1168e1b9423c886b0ade15ec6bf870b08660c143de8113015906a65e0825282bf3a2c7888d690a4e02c430e8a110ab60fdc26b8ff5098a37dc5e490291f4a00c45e18b2914121e940af8f25092e194c49a89d514e6382c1368a050e6a3c64490898103e23c4474580b1098a35a430e8df717922f0c0af865313aa382c1368a050e6a3c642938a111652282479289351242260424b855b07ee1e94539803109ae40a425081a883e33d9c1868f6f10220ce441e838a83533e947fa857f10220e2c41e8f7b0d21057e058803117962f0c3a68b6f075e1494407802b0756057c5758bc5027221ac3858113178d057e3298bc282272f24563845b0da229f2058c02b07561a22015c1131f4a3a2c0188d6901622f2481481a91bee1874262820f02d2282401580b1092e3c947458f111ad2149c0d4861d1422156c1fb856b179237dc262820f02d2282449a8a732052044c7fa8fa500622f2c0af86e5178e40247b3841f0b862f847b78921047e27643b986d11c1614ec13689fd04fe1d22015cbc11afe27643b986d11c163dec6fb8d6904da203c0f284971e4a3c44293861d1422156c1fb856b126a29cc2628ff517962f1c804841f03e20c144fe8d951b26202c3a6865d0ade00ac4758f66830f203c2be8a0d129a2a2c0c38745037507c67888f25126a3c6449081f0847f35a432982a313f9083e05884971e4a3a2c7888d690a4e06a430e8a110ab60fdc2b584c51bee40a45e481131fea3e940188bcb17862ca43a68653141223ac4ea89351ece382c53985c304da0c3450288110e6a24847b78339107a0e2a0b4cd690a4e28441178169140906a65e48161088a13ac5e340b180622f2c107823f101e11941298bc113b202ec1c68aeb0da20da45e281e514ae))) (q (ReplayFast.packedGroup 6 0x33e5e28b5304da37dc0fd8af51786131470589fd121a28fc73a8e77170635f43e580a1050a15f442f880f019e06ec3f68778855339845e182a9055d05765318b2902ba03e42c2430d8a8214fc5d880f2860b148c47342e78a461cb433782d085bf28fc10642a39fea107c15142d78c62098443242d385a62f220edcbc1144e076a089cad705ae044a16ccad70b660b5e32b851d013d044e08981b685a7116c1bb42d18a462a12167c9f916b50b1e41883d2858b0a140d38347108e1b440f240fd81fa189a160c0f917810ae634f872907a600bc0fa82b8857f0a1410081ff178212e439e42b994d62f02157ca6d1c1637dc2628a3f0cd90aa607c8d7c854720440f841ed9f0615740f6426d935a2f1a125c24b177e401c20f826c84e3148c27a41ed949e09c2014c1ed00510a5e1d2884085230ec417d845b03ad097e12f81610abd09f63c383c084e30aac0f8c8af0f7207c2105cf25146a082a134c83d135209a211fcbbf047d09b623881f183da07c45cc423f84a608fc20f9006849726542ce81d304960a5a134cf830fe20b34129423f88e208fa129c9950b3a074c156824b8a9a090e0f687e4847f074c0f68bcc81031d6c04081b6846720f4117c8af03d9084e1508268841f298c1344129831a298a011c129003e006c18f8022841b26845b08b330ea107f63488339094207f2105c4970341081e79289f7040d07462398554832b12840ca40fd88620b6202ecf2500b9023e1cf82d88053074437082ad203a03f2003cbc9011e001c5e383b100522f0c420817102e62de2104c2ed0e721cea103c49716d507f67b389a8800f001c32941d5859a162c0ea81fd0559080e4d080ee83fb22bc0f68b488047006c00f802283e711a414381fc831b29b4596818c83e340842a741eda04229da0ead0291699074e814859e83a340a424e41cb94e616020d4c4790b010686539856e832b15b42bf415d940a08ba086c90f1ee104263bd820880e301c45e54095812a2f12070c1a9179102de1258bca806f08cc5e44019803a006401b409d85662ef2015caf31779001e0d08bc9011e066c0ae8bc7076200ac5e28029017604245e4802902ba06840478553178e0ec40158bc5013a06845e4808f0aa605740158bc5178e00a44fd894901c602dc003880f16a603843ea87df17ba195c52e815a813b0654003880f16a602744a687750346217c0dd877908862a8a04ecbc9178e0ec4420809d04550426084849908861ab4551810d06561d0406940b79792066c44780bb0762116c1a781d7087a07cc05b84b706ca0afc1b741a182ba2f1c0478bc9076200ac5e280290336126436681af06561d04069cbc9088613ac35680d2832b2f2408782d482bb2f245e38029011e0ec425f410d8e4622540fa841504a2072c1f040e1978a2d4c4a9899a80ff26d450d8a0707b100ae5e1808f00fe069c5e38bc901c201fc5e4808f178e0ec45e18bc5034e0a44014810d0bc212ec3f3875902122d0c015885f08b62bc416a810f04662a7c4fd896d0e16080c346888500061de40dc8815058e251c46082a909f104365e1808f00fe2f1c5e481a7050a12ec05d81a104a20744245407f811e2f1c5e184bb178a00a40ae807f02760a4c0ca820d04e2081c24a847b04362f241d8845d0bb210a4148847f1116059c2738065087a0a54198836f071204344bf89bd077106ae16b815f8f42133a0aec08f178606545e4802902ba2f1c04783b1178a001c4008bc309760a4416c815f02ba0db4003415f89e6057c5e3808f178612ec3a9827482bf28340148443178e023c1d88bc50afa2f0c25d871707be0fac10582df025a12640ea415d80520c2c5e3408f811e00a45e3815d178e0c2c014415d856a001a056cbc5155a200c36682d11425023e0148bc70bc22f2c047815d0fea02b45e2415d811e20045e2857d11d9023e5e3815d011e057c5e4802b800e05ac22e842d076600aa08dc6570235057e0af8bcb178e00a45e28bc908860e7455180ac83471d343d886f882bf2f1c2f08028811f2f045e2808f0dca0422047cbc702ba023c0d18006811f057c5e38bc9031e05ac22e808f0859068e01485e109ad057e3298bc282bb2f1c1d1802882b72f142be8237135e0cf2089c7550cfd038e2b0833708ed02b64078b47129a28340f28627015a26ba059cbcb168e1d345ed40ad8052234409c406b8e561cbc25e4043876618f2015c007179205ac22580b2805300a40c7802a80631c5406340298052066c0154029979201ac0898bc7178600c41ce84a71ad2149c72f82a5092e3c9478880290086276c3fc861d058202b2021c0311786129c6b485271cbe0a9408984971e4a3c44344861d0c3602b2014d00917862f2c089806b0062010c5e3841f1fea22e47d28d690a4e00a44ed90290ff237dc30e80e3058213145088b591c163d9c1368a0515fa170c0ae402997862f2c089806b0062010c5e3841f1fea208c52a88b91f4a2004015819d1ad2149c8148029178e0e7434440299bee187407186cd098a184430d8a1116b2382c5c98b8d1ece09b40148a0515fa170c1868bb31ef61a42056ca1116b23d9c5b3406b8056066c015818f0226125c7928e8b1e2200c45e184a71ad2149c72f82a507ee15ac5e590291792194c5e3900900d600c45e1802b033a056c47583ab0d1101ae6fb84d70c3a) (q (ReplayFast.packedGroup 6 0x14fc479870b037621b433d86ee82bb0cf4273415b9106195a09cc1e5050a0f4a060c72d05d20b9a047cbc10a7e076c4f186a080530164446802f0e9a01645e48bc7076209b4368817302e20bc45e2894d011e00a46bf82c716de20c451687050dc6033c005402984da00bc3688bc500b225345e48173015e05c404782f50182382c6fb84c5022607ec576820f1d1628241598bbd1eca3dec2508a0b0b861a447d2883d059a125c7889009178e3c94253811f0df626a47c187f1132a167426b8ff5083e00a2067c8fb103d03063ba8b6f17820a7c07e88310a7e166451682c716d21b8c32a846b0be22f3a047c26d005e01645b7874d015e023c06082c503360b5a060cbc5005e235c3ba805917921b445e383b1161a06ec43682e68167207c21a82e680b30304017826d019e06bc3ff86cd17962dbc5e28b470eea02cc2e8894d11b21fe45c683ab00b200bc13681af0d9a2f2405782bb145e19d440f8443086d016609c852505ba184c2be8a0d00fe22dc32f83ef00b104864a68775035e1b3413f8a2d06720eec24f40c1805e033c4118bcb0e9a030208fce8b121a0d04157411b93f222945a040cf97922f1c1ce826d1c1637dc262811303f62bb41078e8b14120acc5de8f7b178a3d9425080cf1f4a282c08d86d11082170c348883d15560caa08dcf7b178a12847b2826d1c1637dc262811303f62bb41078e8b14120acc5de8a0b019e3e940178bcb0e9a23ac3ba811b019e2f14136802f17961dd44a68bc9015e0aec2218a2f0d5a232440f81a30375046e2e18691107a0cac52c8a5f14ce2254173830116e206ea089c1fb15da057207ecbc1053e20c429f8599145a0b1c2f889ab0d2a0c544da89b90e5a19ec40f8aef046a1a640cf86ec819f2f140178bcb0e9a046c475408f978218e4047827f0d961c72047c96116de2f0414f863904fe20c409982c7158a047c38e402f819e2f240178161088d00be5e180cf178e12ec5e483b1034e00bc05786cd0ffe2f1404780fd08b60a4433e81d7026208dc173812081fb033c5e18bc70976069c5e48bc5011e00bc3ff86cd076203f417d895106360c643c38a9902250486167892d14ad044e2bd8bc5179202bc20d8aa505ce189c4a78375145e19dc2ab88bb15b103f65e38bc5005e2a640678bc91786253425d81a7011e1ffc36683b10af60c041a282bd02b604e429b886d116e099206bcb8916b9033e5e380d7019e10e45e440d7805e033c5e386cd17962f245e2894d168e116c1ce84fd15320b9c17686270c060622067cbc9178e0e740678161088a10ba067c02f0d9a2f2c5e48a9901ae09b47058df703f62bd43c2802f153213145e380cf083e3fd424b8f7b20122f142508f651e4a2f2c5978f110ac615ac5058113178a2f2c4a68b470af60c0429280fc822735fc51f8b730b861a4415581f1107a22e47d240fd84420af206bcbc5129a2d1c2bd80af08861ab458682bb145e19dc45f88bd05ce295a067cbcb178e2f144a68b47005e2f2406b84eb088a1ffc3668bc510e625345a3857b019e1f3206bc7ff0d9a2f14439857b02c21f34067c9b709f501e61ab8bc8805f00bc5e58079111902de14b8bc880f32f0c5e4802f179605cc0b882f1093202da017cbc3015e00bc13083c0805f2f24057834302e205cc0178bc509423d947bd826d0da23a2c7058bc304ce37dc0fd84c515da1e1450482a904462f1c03c80fd04aa3c443d28a0b17922f1c22d81f3015e0e1c067890d01ae087c1ce86ab09cd03f65e480af068600bc5e284a11eca3dec7458bc304ce37dc0fd826d1c16131457682230f0a28246be83110aca282c36880ce80f32f240f980af070e069c178867d0976122c12e8078819f2f145e384a11eca3e94067883d0d222d8c1858f10819f2f240578bc708b640247d282a3019e0d6c175839d09ce0f345a2402f978600bc07c8bc0819f16d45e2894d15ae011c43984ab05ce05b42ba8112805f2f245e38bc301fa0a5413686d1178a0e7474580af04ce37dc0fd8e0b098a2bb4111878514122ef47bd84a11eca282c4a684971e4a05c40b983431f4a033c5a3894d0af628b429f84430d5a0cfc48f888302fa1c2c38f802f0c6618bc31084190eaa18fc0db869b0376234c09040cf9e22170c348883d059a033c0d382f109761c34246825d06ba124c35584d0819f3d94804826d17922f0c057826705523a2c1958253019e1fba07ecbc51ef625345a38a2d0a7e0d0c5e48bc7073a15ec250817102e61b447d28bc3015e099c16c81a705e212ec386848d04ba0d6424985b506ce24ac27384fd08760b9c57280fd108e079216cce8b17862f2405782671bee07ec1368e0b098a2bb4111878514122ef47b28a0b1afa0c445c08691107a0b3480484971e4a094c3f88f8313521bec788844315c21ab4141833f123e05f4385411385b2044a1a1cbc301f22f0c1a18bc517862f240578267178225543688982869b0e745514349978214fc51386a111e50d1e5e4843d08a6139a1a1c0af04c20f0211ac65104690d0607c8e5e830321f40c040db81b61802195c32b178d0cf622f881e867316645b7869485b3292c16c411b978a25545a386b1101e250c4fd857d066e068c0bd833d023606da195d00905450ca66fb8aba864f287c4e043238e5a16da188ce6117860abc5b042cf859e2f12142c1f5108d) (ReplayFast.packedGroup 6 0x66c5e483a5098601ac5838b03161208845e1875f01762314449849904c2294c0f0873f03d62f140338125011a1b3404886cd17861d7c04681f716de19ac1c68a49018a01cc04082d1026219f45e34081978a27e444f8bc305da06ec06a837d0bae1e6c0408bc7037a20fc0da4091805a17ec11b80d310f225fc0e081790b6a033c20b40738d9a2f0c3af824480d700c4017819b17920e942618221178602ec462889309320984039825d04422f0c018802f03362f241d284c316de23143af850900e61b3405d88930d8a09cc24c8261178a2534402806b0cd62e5c524836701ce0244049852302220394291872d17861d7c36683a509321e6c431897b02121f6c3e3888104922f1c1138079151903962d481d9025a2c4c18b80e510da1ff451082988223000c0498091178a27e40c488ab026a07dc3cd81d9025a2c4c098823481cf2f144fc85091786088c09a886b05c624640dd406b874a130c5e2894d17862dbc3af85090d9a224c24c81af01ce2f0c0938bc5100a2dbc3af86cd074a26e44da89b7044601ac0d380030a6e148c09e8bc7063e17c45738405113a13cc02f810881cf06240fb81d900aa04b4115811101cd09760f081eb178a07dc4a68237031109162d786bf0b12103211bc9bb136e1c2c36681af05da2c4c29b82e8846b0c845e3422b874a000c29b881f0e5a0b440dc872508be04c456b8bc7082204f4279832100be1012039c031005e066c5e483a50986098422286c7178a182c4a68a0d00e5088e4db8bc305c624641764221806211bc5e3403186320c6c01887871791087e4d080ee828b051413c41cf8ff21062074c47b0b2203a407b41c190460f4c5b78674817b208c1e980bc82eb000c1e98ad282a7117c1bb412797262bbc05fcb7509bd00c65e38bc9076202fc4208bc509922f0c05d87a303ea0a2c44686cd05aa0f4c5e483b10836226c18e819b0062049c5b7850c80630bb433a89ab145e32342c88375006102fe05d87a3051613245e1828f04f607d44468bc5063a066c5e4849907f60e943a0845f0d9a10bc3918bc7017e226c33a8a1b14561aac48081cf060e1c7c4028420817f0d9c19a89ef13e2202430240b18272230a00bc02f1c962f0c2648d7d165a029459580df1cc209845048a3d1d16190c05f85ef14d9003e0b8819710ba2f1c00b8bcb178e003c5b784b11785003e5e58261001e05c405f85dd178a02c45e38171032e04f41d040b183821b342a8849f047a1dfc39486e2802f05c4225401397962d0c3bf884a801f2f145e5894d17962f145e38bc1002e05c4009800f10a213245e18b6f0ebe065c050826104ae07d45a188d909c603245c687f90fee1f745e1875f16de2f145a181970382087c0a9813d0f9e142c11e85570b6605d40ab85170e7602c210fcbc50eea2d0c3e681af012626dc058c1110161005e007801710e9080e42882d283f300bc00341f181ba382c26282de83df028444c41e593f20d7a0ebcb830d86001418085230e5a28720eacad7125e0c12077ce4b098a03ba0d3c8050d9a2fb20d1ce4b165a029453686db1c1637dc2628a3f0405067e152855b094e392c05240359e2215ac01a417d947e07bc6bf405b83ea208c128405780ae016a0b6c2fd12be28ea09cce0b0651044e491844682232f1417686030311043e29f88f281c32f0429f8a2d0bda163c1bc89aa81a727e44b085d70ec1023e1768655053100de5178a1f057500be0178bc9011e2f1c22d80e107f60e7436884fd0d161dba017cbc9011e2f1c22d8037005e034c0178113178d034e5e5867d05aa22c41d887b505e204c4368810f01a62f144a489f905ce0b3c1fa8c6305ee0442089c08f071a2f2422d80af01c20fec1ce86d109fa0b9c52b8375178900be5e4808f178e116c01b83fb02e6044c5e4808f178e116c1fd86d1073a038427e82e7178200bc5e2411397960bc4115402f805e166405782ed106a28bc1ba8a5681a72f2c0d386f4816728bc498408f80522f1c5e48161088a13aa02ccbc510e62b5c17f82ed09f500d637d84971416170c3488268805301640cd826d179200bc01486cd00b22f1c1d880d3016606bc4118747011e0c7401a408f978a00bc1368029035e2f243668059178e0ec406980b305da023c3a38481051a0d2c1d784ad12b206ea069c08f00b22f245e3802902e605c412282f1152d03063218b8e811f01645e48bc7076200a4017826d035e1b340478059179200a45e2802f04da05cc0b882f1129a2dbc0d786cd104617ec33a85370181023e05982dc805300a41368e0b179237dc262811303f62bb41078e8b14120acc5de80591ef62f147b284a11416034c02c808f0da22232069cfa501a60f8c18d83190f0e2232069c5c30d2220f45558138811f09b45e48059178e0ec401780af01a601645e4817302e20bc40148bc70762023c256819b0905034e059819b01a504e68048bc71fea107c0ea40d3978a04e4193898d059d023e0478bc900b22f1c1d8826d143e2f144fc88a5082e00bc05782cf033604e2047c02900b22f1c04786d11119023e02c888d179201641d8834706e200bc057826d02e605c41788361011e0e441c483b103360c3c0fc844912ad023e5e48bc511ae252450f83b1178218e44188599058e278c4f8808f05ee034a047c08f069206ec385816d10da19ec337416d9782)))) (q (q (ReplayFast.packedGroup 6 0x11845e5424b939e2f2a124c7a91795091e3ba8bca848b25345e5423b950e2f2a11bc49b179508d62ed8bca845b15845e5422b866e2f2a113c313179500260048bca844b0f3c5e5422196722f2a10ecb011795081e59f8bca83ef2c645e541ed8ec62f2a0f5c765179507765268bca838b2e345e541c397262f2a0cdcc85179506465c88bca83132e2c5e5417b945a0cbc01b41799352052a05fc827017d05b6003802f03321d5a0a5cf7b094227aa0a2cbc10fa22f0a087cad7021d04fe4c48bc30d3e052a02fcb6f00be19d2087c52307f1042610a81e0820f09443e4817105e503ee00f801b056208a2077c8030dd500a60778bc3005a2f2c01489ed13e227cc4f189e90b8a0f3c07d8bc3178a2dbc5828883027d03ee30b817b0bce062a079cf25146a05b407940ef8b7603ba079c05d02dd03be5e085c701f102de1f88bca805300a405b8bc316de00b45e540e184c209f205bc5c70b760b02025c029005a2f2c5b78bc30b762f042e380f880532f1401489ed13e6012c01684dd01c227cc0168963179627b426c8b3f1672137405b804b0052171c72583ab088627c44f989e91546139c22f8bc70616402407781351bee07ec57a8e0b14c61b6c7458a0901e60c2c7928a3508862a8c273845f103e2f2c4f889f30f86107c57985651fea13144f689e901f2397c7bd81810cea28042508a210f820f4c1058945103a081c4fb861502de26a47b240ef978214fc2878831021e17c454981070ca2163438084fe81c32f0c2e383ab088627b44f885d501f2139c5518ae108be07d45e3830b01c102de4f689f3005a0322025c02913da27cc0b580b7088603ec26e4029805226b45e34029805a04d40258f25092e3c446fb81fb15ea382c1078a6313e627c40148e4b0db6158c2b580f30df63d945e58bc50f8613144d080ef0b8624d40ca89a913e627b40648bc7083e40245e28ff502dd03d62d2886681e706442e38e8a809704d40178e4b0b8e3a2c0c88f11026a37dc0fd8af51c16298c0178e4b0db6171c7458a091eca2d8c5ab8bc5041e158c3d284c513e627b401680c91fea2f1c804841f021200b44f689f309ba0eac5e38ac702e6116c54f85c70baa03e45e1804b0c5618b42e5862f028a286400081790ecd012e2e380f91cbe2f0c01689ed13e613741d58bc7026a116c27e8a9f0192107c8048f111bee07ec57a8e0b14c600bc72586db1d1628247b28b6316ae2f1410785630f4a3fd44f485d51afe04e40c48bc3071a000c07f804b01e603d423d86788313062423981d1032a05ba084cbc11afa28fc0cd85c713e627b401684dd0756175408482bf15c1042601689ed13e613741d58bc7158e05cc2e38bcb0baa070c4f689f3005a13741d58bc708b62a7c56384d9095a2f2c08480670f0e00040c2871c821308ec4188135178e116c27e8261005e07740ec8081025a0b4408441c38ece00040c2871c8337152c23981d1032a05ba0c8cdf703e216ec6bf4189928a00142f589ae82f32f1c22d8a9f178a2f2c0fa807282df3dec25081ec82bb2f147b284a117a104fe14e89b0826b2f1c0b0844509d504ce3af8b6f166104be4228480824f111409584c10d81046e0f883c71afd044e2c38bca82233fd4125410985da04ca074c3890735039e4a686e281cb0bb45e08675135628bc07440d592c22f2a069c16f0531033e36886cd0499009e0138706818b0e9c34440b384c20c2446a400b80162f2202fc2ed016500b65e4800b8016001c05780cf00be034c18d83190f0e2f0444685b905de03141d286530a7e28b40978bc307da2ba42fb859504ea00b45e3819116f206f40a981b710762a94089813e81a7002c1d2819b0d8a194c5e184bb178d033e1d2863d178d03160fa882b061d002e005800681772e6c2da83f880d71dd437e405f8da21b34446403195460572005c031005e066c05d800b16422f0c5e488c5074a130c4498b6f00be03142218aa300d50316017800b16422f0c0cd826100da2f2446280bb1126017c01883a504e612643d7822d178a08940e28a0d012222944d9835d07221aac5ea8bc708a6139a048c0c701260be40dd813110da2fa202fc3d3035e1b44446400b80622f24005819b074a130c5e2884f0cd602ec02f888d0da208845e188c5112601ce1e987750235002e5e4805f111a1b4405d8221178600c40cd83a509862dbc4628893005a0f4c00587650ec60f3c29e806b0aae14745e28775060209944368640801708845e18bc9118a017c44686d10176224c1e9803103360e94261809108be31745e38bc5129a1dd4039830100061cb418f823d027a1a94200888b0016155c47f898a8017002c50f840281232f0c462888d0da202ec44983d30062207c5e2807396de25342fd867480d72f1422188790d5a207c193405f8062066c5e483a5098608845e1875f16de02ec462889300e61424366805f0cd6213c5e280810235017e5e4803103360e94261806b04422f0c5b788c50ebe01cc2848b0716062c2424c80bb005a06bc048802f179223140018221178600c40cd83a5098601cc03580bb1126126413086cd0e5a207c11e845f09462f1c09e84f3063e100402f81d900aa04b4115409183760244096808d0f7d0246366802f033609840ec8bc503ee0704123889e81032f0c34f821d0a15017e0e1897100be0f72039c031005e) (q (ReplayFast.packedGroup 6 0x70e01681c2833700b40cd4191805a06420c4c02d031107e60168c9d179507be016853883b700b426c41d3833a063c247414d926a3dec0a641cb8f4a2d5c0a34195978a3d945b1818682d305a45e241339ef6072a058c195026501fe6fb80dd1c962f0c73080df00fe190c05841cb892e07f2005c9950b3a090c00541b183b62a820d4caf514da07ec6be825f1bed0536725820d0df6125c0a641a59782172431c40758b3228b44648a41052e01d2061c0c314a106860c787711791067e5e1827906662b0c06b418789421f8a0c0cb631741051e7bd814680af2dac0ca404980ae01220bcc4a1174105a67b2817882bb0bb41048537125e09c20aac83d0a5a03d20a6cb6b03f9051e0d081cb09422db209bc44309cd03d67fa8bc72012107c07a41339ece3dec0d4412f95ee28fa094c8a50815047e46184c51401039640880e481eb162c07a40e58b16039207ac22f00150396119800a81af20a45168274801709fc00581d281a327e45a74097812e024c04c8a2f0c7503161018bc8817f03145e440b384c207ba03fc18f016501d6097827880d32f0c0998bca80cb00b41254061805e14a202fc02f1641012e0178e4b014a0a840aa8e0a8083392c10f40358082117c01a80690c31011637180e4808300d403484bf00c2011402f84ad006a2f24192831900ea2f140348001052e035c0208061008a017c256803517920c940348319178a01d42ef8131048e012a020c0bf00821d742f44041978a0ccc13c83530bbe04c4110820700fe148c0208065152901fe2ef8131178a091c4018525141a2a040a689850c4501060688a1b0081012e0e18221040e00043ae88030a4a2a042fc886b029a012c0dd807f0081035e030804500be12b401a8bc9064a01a45e280750bbe04c4000868701ae14943ae88030bf2053206bcbc50632091c003827905320a5c17c89df0ce902a6014852e80eb00d432988591791017e01a865300ea1b3414b8319008a00d454e80690bbe04c45e281f900020a6402f88030a4a053202fc13110a614e42e8805f05a204dc12d407590b22f22032c1370eba155a02fc247037621ac02f4035898a2f1418c80a9048e3c9470580070ca6128413c8f651ef601a40008299052e2f24032865715461b3463c85970886111474580f9135637dc017849703f608447258af514221a7c36d8af32012035c1768a091f4a05f4106803480cb2f1418c80a9048e01140038ff50ca609e40348299052e019422f881f00ea28bc50f8a2b143605ec1ad8a0f028e047c5e481af057203d208fc2ed018e05a44d54075978a091c22f881f0fc22f242628e0b000e3fd425082791eca3dec464863b03821f0415c82c71d1603e46fb8d7f005e397c0fd8129034628fc08f90091c96067c56f8a01013a01d2032cbc9178a0c640548247008a001c7fa865304f201a40008297157a139c098844301ea057451788c90c761c2c29b881f0d0e148c16888fb114e1bb4032826911d204dc2ab415d852e01a418c8bc5000e0a641ba8147048e09e40008091114e08940ae824704f214dc40f8523135e23fc47d83f900ca26c44bc84d882bb0bb433a89ab11fe28ac50d816881eb382c6fb81fb15ea083c24b8f11098a2f1479284a11eca3dec5c181af058e3a2c07c8d7f005e0fdc72f81a3147e047c725856b1402170c10586fb128a1a444d4818305563e0c07a815d047d05a648080770e42081c1108420828f091c13c869f0d4a02442ab859713560bb440f88ff11f609a20a0c091120619d2069c69f07a61ca43908541122e24442a4408381060fe2054c653071a2f1418c80690022005414c8869178e2f2430f83a30406149422d86d109ce13f412385f30107020c40f886b037605040a34083920e0962025c6ed0de604c40968236808b001c5e28319109a194c0348001052e01145e485df10b204c4123877702d223640e28bc71276012c22e817b153e23243ae81870a32200c2ff8807029a29940dd874309f5012e5558bc4808b2f1418c884d04f2000414b804b044a138c5538573008901d6505894501e5012e453804a80cb232438581a500ca20740d88c730e422b8c47d86b280cb0dfc20685f10e3e06ec57788fb09ea034c4d8404b8a7a01940348bc50ca61b3c5e4831900ea14f40328bc50ca61b3c5e4831904f20a6414b804b06e214f40348bc50ca61b3c18c827905320a5c554877704aa0a440c08247106e117c55e87cd0fb21792025c66904c209442f2819d00962c8c12a8181048e17ac3e64075810629ac55e882308be2f1c0a4845b00e9020e56b851d013e01aa032cbc50d9e0c6403288a70a7a07d42068ad70a3a01aa03ac265048e0c02032c083010a155c0fa8bc9178a0c64329827900ca01a414c829704f60a3c36780750a7a00a40fa840d015214541934075939a095415d8a2f048e232429e8ab70bda04f422f828d07fe101403a83308533001c05180c30c7107c66fb81f084ff09fc1564297863a25aa148ca2f13ce0d6a146c45f09cd0a163c3885c805f00bc003427f8016153202fc05f179501ae0358bca84fb25345e540e781ce2f2a0e0c1c1179509e65b78bca834f069c5e5427586722f2a090c1211795038e0718bca842308445e5426384c62f2a136c27f179506160c28bca84d3262c5e5425d91722f2a022c0451795011e0238bca849b) (ReplayFast.packedGroup 6 0xb60b88397178d0066003802d033a02841308bc3041e125c7458bc5019e016c0f581ed003237dc05482430aae0f4c7d28039005e392c70582131e220a840fd8af516b2158c50487a51e4a24d40a38f650b86061c0aa4039800e02845e1838d01a202443c5402d978a001400c802d0da200e403080070a3a3e945e1825d044e0eac6fb80a10486229c7b28069071a0344048808310da034a034c497005e392c70582131e220a840fd8af516b2158c0438085006e1e947928935028e170c0c3815480c3001c7d28bc304ba04cc0ed84ad044e00bc050826100d200d435a87871eca016c0df806703c207640408509025a1b440038bc709423dec5e1825d044e0eac0178e4b1c16084c78882a11bee07ec57a8b590ac6028409980610f4a282c13181870b860e3422d80d109fa0b440a04069800e12847bd8fa50da20eac0178e4b1c16084c78882a11bee07ec57a8b590ac6397c3218ff5014204cc5e1825d12fa159c121848506b217ec7b28097142a282c4088069000200f441188311d1635fc50481f1144606540a5883d022101a600386d1014204cc1308bc304ba1ad43c3805b037e019c05a83bd156d01860178e4b1c160a846fb81fb15ea2d645e18a0903463a2c024c1211afd00f65e18243026609741e98ab7012219d4352881f036e23ec1264039978a02a4003402d978a00b40548006805b001c5e1825d178a00bc7258e0b04263c4415080191bee07ec57a8b590ac6397c32182731fea02840998fa5007200d452d8f651ef625f41ae8485087612842b380970722090c505870b089e204451e85c3030e20f4088814b1446047c4868a3f02fa3a2c0168d7e8073001c0508bc304c2093c12e8bc5044e0eac09981db043e12b400c802f000a1ad42c18a4304ae033c1478039026200f400386b51786097409981db095a00bc130806703b204b4077403d836a0a04092813d02a201a4285847b04621aac0e48389061a069c577838280732f0c12e8227075610ba00cc007178a00140508133005e09845e1825d02c20194222812b049e076c11384ad075605b409386c114b61ad443780cf00c2048c024813d000600f4034850b05c605fc23d8097046e006201bc02f1c96382c15084c503f62bb45ac8bc314120dac74540279ef63d940ca8a0b02a900160b98005072e2f1a002c011001a2f0c11f8007178a04cc5e1825d000a26ac4db8243043205cc0508261049e2f1c35f81bb004e220c02988a30e2a0eac0a94027873a00240a98b0d1f4900260038173037a02845e18261049e2f1c12e86bf048604cc4d589b703760894352800909d618247928025836e04c47888bc3141a14840d58249088a0fe47458d7f10e609a2004c00702e600440de80a1026609845e1825d007200dc4d38883035606dc448822b01da0aea002c007178616646bf85971e4a08640b98011178a02841308025000a001c5e1800d002208fc05480071786097450f817304c2093c5e3839d02a60024121818904d601cc0ad8026800b3e9400281d7007202e415d80ed1121075e0b98bc7073a054c003817301422f0c130824f178e13ac09884971e220034008823f0b3235fc2cb825f0fee195c745804702c609a2002c00701422f0c0b98261049e0034008823f005e392c70582a114da2d6472f8643042606f4099825d047607f41d588410d123c446fb81a30ac628fc3d280b103e2047c7458e7703ae0014366878f102d004e0998bc304ba082c00981dd040509a60178e4b1c16084c1508a6d16b2158c2b584c51bee068c51f8935028e09a212fc00717862f1412180a102660974364881f0c7606ec517886b01a2097c311426b82e6210a013c007143e092c1308bc304ba229433b80270815097e2fe83f8843308645e3839d0c31031600a86d1018a2f1a108c09f0d3e084211fc007033a083c14241af9ef6125c7928e5f005e392c2ac8f1103f6029456f85630ad6282c57a8643147a170c3488154809b001c02688748267097c5e2412f825e3a2a058cf25146a3e9478884970df62dac058813302a902e63668bc3035e092c051c007088608fc051825d05761ab41218097017109a60a6815482af055c50d891311ea274c019425997862094107825d145a2b0c2cc8ba504b10996252826a83df2dac0f74263819205520f7c13302a90086010801d056e08a20cfc00703de03e2016c02d033d01ae016806a84bf00b413e40e7805a039a0e0c02d038104460168110801f00b40074073805a01cc5e54069805a01a2009c02d002503ce01680f282df00b40b7425d805a09e20d3c02d034d096e016832a81af00b406b4121805a0482129c02d04a5038e01680e2819300b40644119805a0462066c02d01990846016821084b300b41314255805a09b20c2c02d030901c60168070849b00b4134424b805a0972023c02d008d0926016824c848f00b44744245805a0922121c02d048d08fe0168244847700b41b94237805a08ea11ac02d046908b6016822c845700b41154113805a044a119c02d12d508be0168aa6844f00b41a94225805a089a004c02d001108860168224816f00b405b421f805a088210ec02d0439035601680d4840f00b410341f7805a07da0f6c02d03d9083e016833283d700b40f5420d805a20a20eec02d03b9082e016884c840700b427141fd805a13720e2c02d0389))) (q (q (ReplayFast.packedGroup 6 0x73c144400f800e2f2400d8bc7073a210456380a117860984127800500123e9442b801300022f1434482211eca12846fb800f035d004e0038bc900362f1c1ce8841092e2b1c7928e5f005e392c00288570ab2382c1508adf1e22158c2b580091ef63e945e1801f148606fc1078bc51eca12840098a0b024205546bf818714da0302006c005038e2f0c01a8bc5007a090c04840099792006c72f802f1c96001442b8559037a05cc0048bc709d626b40b183970886382c6fb8f251e220a840fd849715be2bd42b186430ad628f4058890d023e3a2c51f8d7f030a0962004cbc502662f0c0088bc90036003411f825d02e606f47d2820b0026080c5e3808b0b2e0eac31e8ac7001100e6439810e8037001c5e480a104c22f0c125801b007209440fa828b10ba1b445e28bc7073a01ca01cc01b007222945e1825d02660144256819d03b6080c1d58005038e27844f38417064e2f1201ccbc9032e04cc5e1825d00a212b40ce819904060eac5e382d302e6076c22d84fd000a071c5e2838d13de00e2027cbc51eca05e44d4816e803f214402781b480372f0c00d80e31789006e003824b1d1600bc00288571cbe392c5e4805302d6382c1508adf141205846fb81fb15ea2bcc321890d0aca05cc3688bc520122f1c02884ad003e006c050813304c22f0c7fa822901f6109422183a30f363d9435a805b00aa251409c8d7f13f6062c35685f5036501561d18b8102f203ca029cbc717920e744214051978e2f241ce8bc51786097400281c7064e27e445281d5125e104c0a788e0809f065c0b8811c806f001c0178261033200da026cbc908b601441d984e68073001c0998bc3036a00d435482a70f36032c4b981e4806f019c02a4005800a2f22018cbc3006a25f2016c007178600d41f14025947e08dc6bf4021800e0e141324019804a00c2002cbc7178a001400c802d0062092c01b844317860e7401086b5006a0ac427c829b07d2139a018c44300620d345e34037800e2f141058019006e233c46688cb014204cc5e1825d026a00e451780950602011c1084039800e04d4002801906e200dc46788cd11960284099826117860d8401a82350d6a033c04f8300806f00640168005178a110c01b8ad7178e0e74551803113f2149445288e6806f2f1c00c8443005a00145e2839d154600c41258007073a006400280a11786008435a80350562213c4b284f9145e222c0944031800e110c1b880a104c22f0c4bf80350d5a028c35a805b0e4500860038019005a110c1ce8aa3005e00841398371178a028409982611786097402d825102ea06e403680b303c20b6c170804f07be03a435c402d803200960038bc3009a216401a824b07c500660038005003221d40214019800e00145e280a1005e392c5e18e5f1c1600b400c81f5104620c43538e8b0ece35fc6fb81f1006a29b409c81a3147e00f41d38f25092e00bc7258e0b04263c441fb856b16ae1bec02b8bc3098a3dec121814d004a125c4528fa502d220f41668052804b02445c18945030604347c182c3059a149446e80f4803300dc01c802d092e3c945e28133178609745e3839d04860064044808b0b2e1afc4d582ed00622e247d2802480332f0c5e282430266006445185570cae1a9455b88c9120223fc1c14019800e2f0c5e28005007200dc00780190486028413080651786090c09986a50d9611b411e8ab707a61cb4397872b10d6232443e8929136e140406381ad03260ff2032c1b70002218c35a80cf07a60c04506807a8087010c5e3405384a6402201ec9f916f9003e0998bc304ba004c0df85970d7e26ac0038ad710e62f0c17686710a46003c05d8035036900de01c8bc5006e001c20c88a70d9e14740998bc304ba2b5c06487f900d6027c55883d2806f001c5e284a1005a10640148fa50072125c792802f1c96382c1098f1101422f0c7fa80190ff23a2c1fb856b006e07d441886a71afe068c0f88f65032a060437d82ab107a05a401e4037800e2f0c1218f25092e00bc7258e0b04263a2c1fb856b094210640148fa50a7a229c043808504ba04fc2518df7006e046c013403d977e046201cc007005a125c7928bc5005e392c70582a11e2202841308bc3033a083c0f681eb00ca016c0678e8b0352155c6fb83d300562d645048935028e00e45e2804700a607dc00c40398442147420c811b00d600a437d8ad71f4a07ba016c007178a02841308bc3005a06740f681eb00b6033c2ab83d3048600e2016c007178a02840178261178601a4256820b0032087401681bf0332019c02d80cf03b2090c1e9812d011a155c01c402d80d200141d4802d026213a45e3402d800e2f140028bc301420e34068820b003200b40da803512fa00a420c89e70752081c0038001014204cc5e1825d0486235c0628aa1007a034c40e86b680d32f14002813317860974548802d0c3e01a40038bc501420e34068813317860974098886d154600c412180d3028101a60348077178a00145e1825d02662a4430f802d00d21e6c4318081000e02841c680d1005e09845e1825d037e0664033865700b6078412180830a46088a040c1b5006a1aa45e340778f36218c0408007026602841c680d104c22f0c12e81bf0332195c02d82431356020c1e9852300ed02060da803505960c0c4be406995022f12030c00704c200bc1ea83d103b1) (ReplayFast.packedGroup 6 0xbc00e86cd0045004e00d800d00262f12011cdf703f6029457a86db1c16005651e80410c8600547304017800a001c3898bc8802702740094015801637dc012400f803e007400280071cc237dc06e864311861c4c09c4009978a003c5558008801f0004003800b0012082c00a83e3046602b2004c01f001a00740018e610ab23fd40048f65178e40240ac841f1c160a845958017013a003c2f085c2802f001c0b080168013006c004801d003e00340038005000637dc0fd80a516563fd47308559178e40243898af50c8628f404e8023001a007400f8001003600bc00380051cc215646fb81fb014a2cac3898af50c8628f404e80af031e107c1ce8273068e04dc15d84591eca003c17e807f1afe35f41c480eb042a206a011cf11092e24d40a38155030e170c7b2400380161b3400140219eca28ec00740038016001400380290042117c5e3839d004e083441181c3038a090c01189bd136e00ac04d83d302ba2adc1768105027a1e74001831f14ea101c5178201040a03da011c45f0016001c0028823041a1e7c11e8243178e09741e98ab70e5a008c180887d10d60114280820103fe1054203402b801600140038823038607144dd89b9136a26f404d802b000a16645168bc708be083409e869f14ea236c06b402b847a1ccc10440298016009c0108ae31046070c0e28bc1053e00a44dc81770472023a014cbc10b32083412e89aa804f00140108bc70e1205641ce87bb0a4a2c9c37640218042001c005800501860834411825d103e0f4c0e082ed145e26ac3cf847b0cc90086013800b000e001414980c31046090c5e3829508ba04ec0108099038e1a7c37b85410a7e14f403e802908f6165c196807101fe0b940808103073a01bc53d84b50d562d92014c00b0132208c121869f0dee1ca4106825d0336070c0e289ab0f5a26d40b2803302ae21fc4788ad10399008600580051046090c5e3829304ba008404985370dee1e74352802900160034106819b191a1c5445388a302bd00a643f888b056a002c0068093104614dc37b86a5178e117429186770aae06fc1ce83771506059c01a84f90f3602ea013c00b178228b429f820d1046090c12a88c9034a1a9437b40218016001c002882304862f1c061820d04ba039c02282ed0c7626ac3cf8a2f08f603c42a080230e4d00661ce8bc68017001c002801d1d16002c5e4871310e20062005c007000a063c00588d51791002e003802f00360024006801d000a40245e284a1041a3dec7b2818f015e012c13084c51d16382c5e4887101f2217412886d1035237dc5e08d7d03ea00ac51f81a314160bf40c3883d059a096c005814b00ba152c12e824300ea03f455b87970191007e06f8004803b00bc725401b801a3c9200cc0f91afa07c200ac5e1178d00365e48001000e00140578387178e07cc0c78261005e09cc22d839d00f2139c1fd8215001a019c3c382c908120f2c1e481de80270bf400740118db202dc066400f801205e40c380e4801b042400240099f4a0006003800504963a2c0178e4b04c2004c0d08e0b0542067c6be818d0db628245798bc9031e13147b28001020e00247888497015e1e9413380e11bee07c40338a3f16c607845e3900903d2107c2a58473001a01847fa804e801b001c002824b0012229413080130342067c5e0853f144e2f240c78001020e2f1405780e100ce07d408986d1001e000c5e3839d13f206240c881f90d5a139c19d814900c6031c1c0821f022d0026002800704960984009818f17920004083828704ee00bc0cf8bc10a7e289c22180210d5a003406780e10506019c39881e10436085c4528bc7001e107400e803f06f60022006c007000202ac05388ee8003001c0578007000a004c5e4824b031e0984128802f033e35f40d08e0b017e37dc51f8e4b1d1607c41d380151eca2f14150818d0db6282457984c5178e402420f80010b4e0e8c026803b05923c440e5854b168a2d8c0e883cd1fea05ba000c005000e004c5e4824b031e098412881f50342033c1d38011000200545e2819f178214fc513802913de221c22f886d001a06c434e869b09962862009c005000e035412580f9120a2f02007c007000a2f1c0c78261005e017c0f0831f073a078c0f380db080d00365e48443126500260038005031e098406c8251050e0452002c005178206140028bc1178620c412e8a2d0b3204cc00489ab062a0034007836304aa0eda007c69f178500360038005178202bc5e1883104ba074c085851110ba1b4455b4009800a2f045e18831026609741078245145a09540a287f90b9a17240a18246800b001c5e48009000a21d40214005978e00bc00288571cbe392c70582a115be002400d8fa5179215645e1800f02c237dc0fd8af50c8628f41598013178e2f241ce801b003200b4453800c8033397c0178e4b000a215c2ac8e0b05422b7c5e4800f02c237dc0fd8af50c8628f41598bc70012006c7d281c70266007c01b8bc5095a00642508f11114e10643d28059004e2434097811e8027004c7bd801b1f4a00140e3813317860974018802d006a2f147b28bbd0b8617ec01e84a11416061c33a803902a9004e00f81bf178a00642508f110f4a004c116822f0b59004e013890d023e3a2c0248a3e801f001c5e38bc9073a00140048bc304ba210400788a7001a007c5218037041e)) (q (ReplayFast.packedGroup 3 0x5842228019085d000600f801d003600047888df703f602947fa8bc7083e000c5958e61000a2bd43218a3d126a125c2ad85630ad640240074005800a001c3898bc88007001c00280030e262f22001c01d001a006c5e284971e2237dc0fd80a50ab640242628af51792000c36d8023013a24d4007cbc50041000600980070002002c5e280170d9a2f1c057820d17920e74221817b10821ab415d8241001e097405e40138016007c017801d002e1b346fb81fb014a2bd436d8e0b178e107c2ad9009098a3fd45e480091eca0054009400f80162f14366800f1afe35f441588c714060c8c07380eb027a09ba011c00b003e) (ReplayFast.packedGroup 0 0xbc900122f14000800b008e0042000c0011792))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4400080a0000000a0002000000004000020085004000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4400080a0000000a0002000000004000020085004000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4400080a0000000a0002000000004000020085004000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 74, 84, 86, 91, 101, 122, 157, 173, 175, 205, 207, 215, 230, 234] 0x4400080a0000000a0002000000004000020085004000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
